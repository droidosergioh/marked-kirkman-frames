#!/usr/bin/env python3
"""Clean build with Lean and the dependencies in LEAN_PATH.

Use 'lake env python3 recheck.py --nanoda --fresh' from the formal folder.
A new private build directory is used and removed on exit.
"""

from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = "Frames"
VERSION = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def need(ok, what):
    if not ok:
        raise ValueError(what)


def proof_sources():
    out = {PROJECT: ROOT / "Frames.lean"}
    for f in (ROOT / PROJECT).glob("*.lean"):
        out[PROJECT + "." + f.stem] = f
    return out


def order(paths):
    active = set()
    seen = set()
    listing = []

    def visit(name):
        need(name not in active, "import cycle")
        if name in seen:
            return
        need(name in paths, f"missing module {name}")
        active.add(name)
        src = paths[name].read_text(encoding="utf-8")
        for dep in re.findall(r"^import\s+(\S+)", src, re.M):
            if dep == PROJECT or dep.startswith(PROJECT + "."):
                visit(dep)
            else:
                need(dep.startswith("Mathlib."), "unknown dependency " + dep)
        active.remove(name)
        seen.add(name)
        listing.append(name)

    visit(PROJECT)
    need(seen == set(paths), "unreachable proof source " + str(set(paths) - seen))
    return listing


def audit(env):
    names = re.findall(r"^#print axioms (\S+)", (ROOT / "Proofs.lean").read_text(), re.M)
    need(
        len(names) == len(set(names))
        and {
            "Frames.allSix",
            "Frames.completeSpectrum",
            "UniformReview.missingCount",
            "UniformReview.formulations",
            "UniformReview.setSpectrum",
            "Frames.noTwoFour",
            "Frames.uniformSpectrum",
            "Frames.allMultiples",
            "Frames.allTwelve",
        }
        <= set(names),
        "missing or duplicated declarations",
    )
    text = subprocess.check_output(
        ["lean", "-DautoImplicit=false", "Proofs.lean"], text=True, env=env, cwd=ROOT
    )
    print(text, end="", flush=True)
    records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
    need(sorted(n for n, _ in records) == sorted(names), "incomplete axiom report")
    for n, body in records:
        need(set(w.strip() for w in body.split(",")) <= STANDARD, "unexpected axiom in " + n)
    return names


def nanoda(env, names):
    print("Checking exported declarations with Nanoda", flush=True)
    print(
        subprocess.check_output(["nanoda_bin", "--help"], env=env, text=True)
        .strip()
        .splitlines()[0],
        flush=True,
    )
    with subprocess.Popen(
        ["leanexport", PROJECT, "--", *names], env=env, cwd=ROOT, stdout=subprocess.PIPE
    ) as producer:
        try:
            result = subprocess.run(
                ["nanoda_bin", "nanoda.json"],
                env=env,
                cwd=ROOT,
                stdin=producer.stdout,
                stdout=subprocess.PIPE,
                text=True,
            )
        finally:
            producer.stdout.close()
        producer.wait()
        print(result.stdout, flush=True)
        need(result.returncode == producer.returncode == 0, "external type check failed")
        need(
            re.search(r"Checked [1-9]\d* declarations with no errors", result.stdout),
            "no external success record",
        )
        need(
            all(
                "theorem " + n + " " in result.stdout
                for n in (
                    "Frames.completeSpectrum",
                    "UniformReview.missingCount",
                    "UniformReview.formulations",
                    "UniformReview.setSpectrum",
                    "Frames.noTwoFour",
                    "Frames.uniformSpectrum",
                    "Frames.allMultiples",
                    "Frames.allSix",
                    "Frames.allTwelve",
                )
            ),
            "missing central theorem in external report",
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nanoda", action="store_true", help="use independent type checker")
    parser.add_argument("--fresh", action="store_true", help="also replay imports from scratch")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    need("version " + VERSION + "," in version, "select the pinned Lean toolchain")
    paths = proof_sources()
    listing = order(paths)
    if args.nanoda:
        need(
            shutil.which("nanoda_bin") and shutil.which("leanexport"),
            "need both nanoda_bin and leanexport",
        )
    env = os.environ.copy()
    deps = []
    for name in env.get("LEAN_PATH", "").split(os.pathsep):
        if not name:
            continue
        path = Path(name).resolve()
        if path == (ROOT / ".lake/build/lib/lean").resolve() or (path / PROJECT).exists():
            continue
        deps.append(str(path))
    need(
        any((Path(p) / "Mathlib/Data/ZMod/Basic.olean").is_file() for p in deps),
        "prebuilt mathlib is missing from LEAN_PATH. See the README.",
    )
    with tempfile.TemporaryDirectory(prefix="frames-check-") as work:
        dest = Path(work)
        (dest / PROJECT).mkdir()
        env["LEAN_PATH"] = os.pathsep.join([str(dest), *deps])
        env.setdefault("LEAN_NUM_THREADS", "2")
        for i, name in enumerate(listing, 1):
            src = paths[name].relative_to(ROOT)
            target = dest / src.with_suffix(".olean")
            print(f"{i:02}/{len(listing)}  {name}", flush=True)
            subprocess.run(
                [
                    "lean",
                    "-s",
                    "262144",
                    "-DautoImplicit=false",
                    "-DwarningAsError=true",
                    "-o",
                    str(target),
                    str(src),
                ],
                env=env,
                cwd=ROOT,
                check=True,
            )
            need(target.is_file(), f"missing {name} artifact")
        names = audit(env)
        if args.nanoda:
            nanoda(env, names)
        if args.fresh:
            print("Replaying all imports in an empty Lean kernel environment", flush=True)
            subprocess.run(
                ["leanchecker", "--fresh", "-v", PROJECT], cwd=ROOT, env=env, check=True
            )
        print(f"PASS  {len(listing)} modules and {len(names)} axiom reports", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"FAIL {err}")
