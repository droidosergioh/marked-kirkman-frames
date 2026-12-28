#!/usr/bin/env python3
"""Regenerate the optional plain-text proof archives from a clean Lean build.

Run under 'lake --no-cache env' in the formal subdirectory of the relevant paper.
This uses the archive's recheck.py to build objects in private temporary storage.
The exporter sends all theorem dependencies to a single XZ stream. No proof
checking is claimed by this exporter. Check the resulting file separately.
"""

import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def need(ok, what):
    if not ok:
        raise ValueError(what)


def stream(module, names, env, cwd, out):
    with tempfile.TemporaryDirectory(dir=out.parent) as work:
        file = Path(work) / "data.xz"
        total = 0
        digest = hashlib.sha256()
        with lzma.open(file, "wb", preset=3) as dest, subprocess.Popen(
            ["leanexport", module, "--", *names],
            env=env,
            cwd=cwd,
            stdout=subprocess.PIPE,
        ) as p:
            line = p.stdout.readline()
            meta = json.loads(line)["meta"]
            print("Export information", meta, flush=True)
            need(meta["lean"]["version"] == "4.37.0", "Unexpected Lean toolchain")
            digest.update(line)
            dest.write(line)
            total += len(line)
            while True:
                block = p.stdout.read(1024 * 1024)
                if not block:
                    break
                total += len(block)
                digest.update(block)
                dest.write(block)
            need(p.wait() == 0, "Lean export failed")
        print("Uncompressed bytes", total, "digest", digest.hexdigest(), flush=True)
        print("Compressed bytes", file.stat().st_size, flush=True)
        file.replace(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=["main", "frames", "optical"])
    parser.add_argument("dest", type=Path)
    parser.add_argument(
        "--fresh",
        action="store_true",
        help="Replay the compiled top-level module and all imports in a fresh kernel",
    )
    args = parser.parse_args()
    root = Path.cwd()
    src = root / "recheck.py"
    need(
        src.is_file() and (root / "Proofs.lean").is_file(),
        "Run in the unzipped formal directory",
    )
    out = args.dest.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(root))
    import recheck

    need(recheck.ROOT == root, "Unexpected recheck module")
    need(
        shutil.which("leanexport") and shutil.which("lean"), "Need leanexport and lean"
    )
    def export(env, names):
        central = {
            "main": "Review.orderSpectrum",
            "frames": "UniformReview.setSpectrum",
            "optical": "Shift.productShortest",
        }[args.target]
        need(central in names, "Wrong proof project")
        top = "Shift" if args.target == "optical" else "Frames"
        location = root
        stream(top, names, env, location, out)
        if args.fresh:
            subprocess.run(
                ["leanchecker", "--fresh", "-v", top], cwd=location, env=env, check=True
            )
            print("Fresh replay passed", flush=True)

    # The "nanoda" hook receives the isolated environment and the declarations
    # audited by the supplied build script. Instead of piping this stream to
    # a checker, record it for the separate, offline Nanoda test.
    recheck.nanoda = export
    sys.argv = [str(src), "--nanoda"]
    recheck.main()
    need(out.is_file() and out.stat().st_size > 10000, "Missing output")
    print("PASS export", out.name)


if __name__ == "__main__":
    main()
