#!/usr/bin/env python3
"""Replay finite sets of proof terms without building a Lean project.

Examples
  python3 -IB check.py frames --inventory-only
  python3 -IB check.py frames --control
An inventory is a structural audit. Type checking requires an external binary.
This script uses standard-library Python and never runs software from an archive.
"""

import argparse
from collections import Counter
import hashlib
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TOOLS = ("con-ron", "con-leche", "nanoda_bin")
NAMES = {
    "main": ("Review.orderSpectrum", "Review.labelledSpectrum", "Frames.subsystemSpectrum"),
    "frames": ("UniformReview.setSpectrum", "Frames.completeSpectrum"),
    "optical": ("Shift.productShortest", "Shift.logarithmic", "Shift.upper", "Shift.Quarter.upper", "Shift.Quarter.limit", "Shift.Mosaic.finite", "Shift.Roster.boundary", "Shift.Construction.guarantees", "Shift.Display.max104", "Shift.Sixteen.powerResult", "Shift.Sixteen.fullCoverage", "Shift.Sixteen.variantExact", "Shift.Sixteen.leaveBound", "Shift.Sixteen.convergence", "Shift.Layer.finiteCriterion", "Shift.Sixteen.spectrum", "Shift.Sixteen.sixOmitted", "Shift.Sixteen.attain"),
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN = {"version": "4.37.0", "githash": "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"}
TAGS = {"def", "thm", "quot", "inductive", "opaque", "axiom"}


def need(ok, what):
    if not ok:
        raise ValueError(what)


def inventory(path, project):
    """Count export records and named entries. Locate one type for a negative control."""
    names = {0: ()}
    axioms, globals_seen = set(), {}
    counts = Counter()
    neg = None
    target = NAMES[project][0]
    false_name = false_term = None
    config = json.loads((ROOT / project / "nanoda.json").read_bytes())
    need(
        set(config["permitted_axioms"]) == AXIOMS
        and config["unpermitted_axiom_hard_error"] is True
        and config["use_stdin"] is True,
        "Unexpected Nanoda setup",
    )
    with path.open("rb") as src:
        head = json.loads(src.readline())["meta"]
        need(
            head["lean"] == LEAN and head["format"]["version"] == "3.1.0",
            "Unexpected proof format",
        )
        need(
            head["exporter"] == {"name": "lean4export", "version": "3.1.0"},
            "Unexpected exporter",
        )
        for line in src:
            # The compressed archives here use sorted top-level keys, one object per line.
            if line.startswith(b'{"in":'):
                node = json.loads(line)
                tag = node.get("str", node.get("num"))
                field = tag["str"] if "str" in tag else tag["i"]
                name = names[tag["pre"]] + (field,)
                names[node["in"]] = name
                if name == ("False",):
                    false_name = node["in"]
                continue
            if line.startswith(b'{"const":') and false_term is None:
                node = json.loads(line)
                if node["const"] == {"name": false_name, "us": []}:
                    false_term = node["ie"]
                continue
            if not line.startswith(
                (
                    b'{"def":',
                    b'{"thm":',
                    b'{"quot":',
                    b'{"inductive":',
                    b'{"opaque":',
                    b'{"axiom":',
                )
            ):
                continue
            record = json.loads(line)
            need(len(record) == 1, "Malformed declaration")
            kind, value = next(iter(record.items()))
            need(kind in TAGS, "Unknown declaration")
            counts[kind] += 1
            if kind == "inductive":
                entries = value["types"] + value["ctors"] + value["recs"]
                for sub in ("types", "ctors", "recs"):
                    counts[sub] += len(value[sub])
            else:
                entries = [value]
            for obj in entries:
                name = names[obj["name"]]
                need(not obj.get("isUnsafe", False), "Unsafe declaration " + repr(name))
                need(name not in globals_seen, "Duplicate declaration " + repr(name))
                globals_seen[name] = kind
                if kind == "axiom":
                    axioms.add(name)
                if name == tuple(target.split(".")):
                    need(
                        kind == "thm" and "value" in obj,
                        "Missing theorem body " + target,
                    )
                    need(
                        false_term is not None and false_term != obj["type"],
                        "No reference to False",
                    )
                    key = b'"type":'
                    old = str(obj["type"]).encode("ascii")
                    new = str(false_term).encode("ascii")
                    need(
                        line.count(key + old) == 1 and len(new) <= len(old),
                        "Unknown theorem record",
                    )
                    offset = src.tell() - len(line) + line.index(key + old) + len(key)
                    neg = offset, old, new.rjust(len(old))
    need(
        axioms == {tuple(x.split(".")) for x in AXIOMS},
        "Unexpected axioms " + repr(axioms),
    )
    roots = (ROOT / project / "roots.txt").read_text(encoding="ascii").splitlines()
    need(
        len(roots) == {"main": 28, "frames": 32, "optical": 238}[project]
        and len(roots) == len(set(roots)),
        "Unexpected root list",
    )
    for s in roots + config["pp_declars"]:
        need(tuple(s.split(".")) in globals_seen, "Missing declaration " + s)
    for s in NAMES[project]:
        need(
            s in roots
            and s in config["pp_declars"]
            and globals_seen[tuple(s.split("."))] == "thm",
            "Missing target " + s,
        )
    need(neg is not None, "No entry point")
    records = sum(counts[k] for k in TAGS)
    total = (
        records
        - counts["inductive"]
        + counts["types"]
        + counts["ctors"]
        + counts["recs"]
    )
    need(total == len(globals_seen), "Record counts disagree")
    print("  Roots", len(roots), "including", ", ".join(NAMES[project]), flush=True)
    print("  Axioms", ", ".join(sorted(AXIOMS)), flush=True)
    print(
        "  Records",
        records,
        "| inductive groups",
        counts["inductive"],
        "| types",
        counts["types"],
        "| constructors",
        counts["ctors"],
        "| recursors",
        counts["recs"],
        "| named entries",
        total,
        flush=True,
    )
    return records, total, neg


def replay(program, project, work, stats, control, report):
    tool = Path(program).name.removesuffix(".exe")
    src = work / "declarations.ndjson"
    records, total, _ = stats
    nanoda = tool == "nanoda_bin"
    cfg = ROOT / project / "nanoda.json"
    if nanoda:
        cmd = [program, str(cfg)]
    else:
        cmd = [program, "--verified", "--jobs=1", "--progress=5%", src.name]
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_HOME", "LD_LIBRARY_PATH"):
        env.pop(key, None)
    label = tool + ("-control-" if control else "-") + project
    print("  Running", label, flush=True)
    with src.open("rb") as f:
        p = subprocess.run(
            cmd,
            stdin=f if nanoda else subprocess.DEVNULL,
            cwd=work,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
    if report:
        (report / (label + ".txt")).write_bytes(p.stdout)
    log = p.stdout.decode("utf-8", errors="replace")
    target = NAMES[project][0]
    if control:
        if nanoda:
            ok = (
                p.returncode == 101
                and "Checked " not in log
                and "assertion failed: self.def_eq(u, v)" in log
            )
        else:
            ok = (
                p.returncode == 1
                and ("rejected:" in log or "invalid:" in log)
                and "mismatch" in log.lower()
                and target in log
            )
        need(
            ok,
            f"{tool} did not reject the changed statement as expected\n" + log[-1200:],
        )
        print(
            (
                "  PASS negative control, mismatched type triggered the equality assertion"
                if nanoda
                else "  PASS negative control, rejected the type of " + target
            ),
            flush=True,
        )
        return
    need(p.returncode == 0, f"{tool} returned {p.returncode}\n" + log[-1200:])
    if nanoda:
        cfg_data = json.loads(cfg.read_bytes())
        for s in cfg_data["pp_declars"]:
            need(
                re.search(
                    r"^(?:theorem|inductive|constructor|def|abbrev) "
                    + re.escape(s)
                    + r"(?:\.\{|\s|:)",
                    log,
                    flags=re.M,
                ),
                "Missing printed declaration " + s,
            )
        expected = f"Checked {total} declarations with no errors"
    else:
        expected = f"accepted {records} declarations (--verified)"
    need(expected in log, f"{tool} did not confirm the expected count\n" + log[-1200:])
    print("  PASS", tool, expected, flush=True)


def check(project, programs, args):
    print(project, flush=True)
    path = args.reexport or ROOT / project / "declarations.ndjson.xz"
    digest = hashlib.sha256()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        plain = work / "declarations.ndjson"
        with lzma.open(path, "rb") as src, plain.open("xb") as dest:
            while chunk := src.read(1024 * 1024):
                digest.update(chunk)
                dest.write(chunk)
        print(
            "  Uncompressed bytes",
            plain.stat().st_size,
            "SHA-256",
            digest.hexdigest(),
            flush=True,
        )
        expected = (ROOT / project / "raw.sha256").read_text(encoding="ascii").strip()
        if args.reexport:
            print(
                "  Using external proof terms, exact match to this release:",
                expected == digest.hexdigest(),
                flush=True,
            )
        else:
            need(
                expected == digest.hexdigest(),
                "Uncompressed bytes differ from recorded archive",
            )
        stats = inventory(plain, project)
        if args.inventory_only:
            print("  Inventory only. No proof checking performed.", flush=True)
            return
        for program in programs:
            replay(program, project, work, stats, False, args.reports)
        if args.control:
            offset, old, new = stats[2]
            print(
                "  Replacing the type of",
                NAMES[project][0],
                "with False in the temporary copy",
                flush=True,
            )
            with plain.open("r+b") as f:
                f.seek(offset)
                need(f.read(len(old)) == old, "Control position changed")
                f.seek(offset)
                f.write(new)
            for program in programs:
                replay(program, project, work, stats, True, args.reports)


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "project", choices=["frames"], default="frames", nargs="?"
    )
    parser.add_argument("--checker", choices=(*TOOLS, "all"), default="nanoda_bin")
    parser.add_argument(
        "--inventory-only",
        action="store_true",
        help="List names, axioms and counts without checking proof terms",
    )
    parser.add_argument(
        "--control",
        action="store_true",
        help="After each proof, require rejection after changing its statement to False",
    )
    parser.add_argument(
        "--reports",
        type=Path,
        help="Write the checker transcripts to this new directory",
    )
    parser.add_argument(
        "--reexport",
        type=Path,
        help="Audit and replay freshly exported terms in the same format",
    )
    args = parser.parse_args()
    need(not (args.control and args.inventory_only), "A control requires type checking")
    if args.reports:
        args.reports = args.reports.resolve()
        args.reports.mkdir(parents=True, exist_ok=False)
    projects = [args.project]
    programs = []
    if not args.inventory_only:
        for tool in TOOLS if args.checker == "all" else [args.checker]:
            binpath = shutil.which(tool)
            need(binpath, f"{tool} is missing from PATH. See README.md.")
            need(
                ROOT not in Path(binpath).resolve().parents,
                "Use your own checker installation",
            )
            programs.append(str(Path(binpath).absolute()))
    for project in projects:
        check(project, programs, args)
    print("PASS inventory" if args.inventory_only else "PASS proof replay", flush=True)


if __name__ == "__main__":
    main()
