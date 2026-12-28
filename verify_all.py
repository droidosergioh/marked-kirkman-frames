#!/usr/bin/env python3
"""Regenerate all inputs to the proof and run two independent incidence tests.

Run with --exceptions to check the published lists of possible exceptions as
well. No packages beyond Python 3.10+ and a C++17 compiler are needed.
"""

import argparse
import csv
from copy import deepcopy
from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from build import build, parameters
from core import test_schedule, need, Invalid, output_file
from exception import check as no_two_four
from generate import all_sources
from lists_dl import EXCEPTIONS
from pack_bases import bases
from pack_one import bases as ones


def verify_sources():
    generated = dict(Basis=bases(), OneBasis=ones(), **all_sources())
    for name, source in generated.items():
        path = ROOT / "formal" / "Frames" / f"{name}.lean"
        need(path.read_bytes() == source.encode("utf-8"), "packed data mismatch: " + name)
    print("Rebuilt and matched", len(generated), "packed Lean sources byte for byte")
    build.cache_clear()


def basis():
    # Cover all finite bases, auxiliary constructions, truncation endpoints,
    # inflation by 4 and odd numbers, and repeated use of each growth rule.
    examples = {
        1: [*range(7, 134, 6), 139, 217, 403],
        2: [*range(7, 71, 3), 109, 202],
        3: [*range(5, 48, 2), 73, 135],
        4: [4, 7, 10, 13, 16, 22, 73],
        6: [*range(4, 25), 27, 35, 40, 67, 68, 86],
        12: [*range(4, 25), 26, 36, 67, 68],
        5: [7, 13],
        7: [7],
        8: [4, 7],
        9: [5, 9],
        10: [4, 7],
        14: [4],
        16: [4, 13],
        18: [4, 5, 7],
        20: [4, 10],
        22: [4],
        24: [4, 6],
        26: [4],
        30: [4, 7],
        32: [4],
        36: [6],
        40: [4],
        48: [4, 7],
        50: [4],
        64: [4],
        96: [4],
    }
    return [(g, n) for g in sorted(examples) for n in examples[g]]


def run_cpp(binary, g, n, path):
    with path.open("rb") as stream:
        return subprocess.run(
            [str(binary), str(g), str(n)], stdin=stream, text=True, capture_output=True
        )


def check_rows(binary, path, cases, published=False):
    totals = [0] * 3
    summary = StringIO()
    writer = csv.writer(summary, lineterminator="\n")
    writer.writerow(
        [
            "theorem",
            "g",
            "n",
            "points",
            "marked",
            "classes",
            "blocks",
            "pairs",
            "marked_pairs",
        ]
    )
    need(len(cases) == len(set(cases)), "duplicate parameters")
    for g, n in cases:
        H = build(g, n)  # includes the exhaustive Python checker
        output_file(path, H)
        result = run_cpp(binary, g, n, path)
        expected = 2 * g * g * n * (n - 1)
        counts = [sum(map(len, H)), expected, expected // 4]
        need(
            result.returncode == 0
            and result.stdout.split() == ["PASS", *map(str, [g, n, *counts])]
            and not result.stderr,
            f"C++ check {(g, n)}: " + result.stderr,
        )
        for i, value in enumerate(counts):
            totals[i] += value
        if published:
            writer.writerow([EXCEPTIONS[g][0], g, n, 2 * g * n, g * n, len(H), *counts])
        del H
        build.cache_clear()
    tag = "Published lists" if published else "Basis and regression tests"
    print(
        f"{tag}: {len(cases)} frames, {totals[0]} blocks, {totals[1]} pairs, "
        f"{totals[2]} marked pairs"
    )
    if published:
        need(len(cases) == 74, "length of the combined exception lists")
        need(
            (ROOT / "logs" / "exceptions.csv").read_bytes()
            == summary.getvalue().encode("ascii"),
            "exceptions report mismatch",
        )
        print("Matched logs/exceptions.csv byte for byte")


def negatives(binary, path):
    rejects = 0
    for g in range(0, 18):
        for n in range(0, 31):
            if g > 0 and n >= 4 and not g * (n - 1) % 6 and (g, n) != (2, 4):
                continue
            try:
                build(g, n)
            except Invalid:
                rejects += 1
            else:
                raise ValueError(f"accepted parameters {g},{n}")
    print("Inadmissible input parameters rejected:", rejects)
    g, n = 2, 7
    H = build(g, n)
    failures = 0

    def corrupt(B):
        nonlocal failures
        try:
            test_schedule(B, g, n)
        except Invalid:
            pass
        else:
            raise ValueError("Python accepted a damaged schedule")
        output_file(path, B)
        need(run_cpp(binary, g, n, path).returncode == 1, "C++ accepted a damaged schedule")
        failures += 1

    for j in range(len(H)):
        B = deepcopy(H)
        B[j].pop()
        corrupt(B)
        B = deepcopy(H)
        B[j][0] = B[j][1]
        corrupt(B)
        B = deepcopy(H)
        B[j][0] = (2 * g * n, *B[j][0][1:])
        corrupt(B)
        B = deepcopy(H)
        B[j][0] = (2 * g * (j // g), *B[j][0][1:])
        corrupt(B)
        B = deepcopy(H)
        B[j] = B[j ^ 1]
        corrupt(B)
    # A global transposition preserves all unmarked frame incidences but
    # exchanges membership in the distinguished subset in one group.
    for i in range(n):
        rename = list(range(2 * g * n))
        a = 2 * g * i
        rename[a], rename[a + g] = rename[a + g], rename[a]
        corrupt([[tuple(rename[x] for x in t) for t in row] for row in H])
    print("Damaged schedules rejected by both checkers:", failures)
    output_file(path, H)
    source = path.read_bytes()
    for data in (
        b"",
        b"class,x,y,z\n",
        source[:-3],
        source.replace(b",", b",,", 1),
        source + b"0,17,7,9\n",
        source + b"\n",
        source.replace(b"\n0,", b"\n-1,", 1),
        source.replace(b"\n0,", b"\n99999999999999999999999,", 1),
    ):
        path.write_bytes(data)
        need(run_cpp(binary, g, n, path).returncode == 1, "bad CSV accepted")
    print("Malformed or incomplete files rejected by C++: 8")
    build.cache_clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exceptions", action="store_true", help="include all 74 cases")
    parser.add_argument("--compiler", default="c++")
    args = parser.parse_args()
    verify_sources()
    no_two_four()
    for k in range(23, 100001):
        parameters(k)
    print("Checked truncation choices for 23 <= k <= 100000")
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "verify"
        path = Path(work) / "frame.csv"
        subprocess.run(
            [
                args.compiler,
                "-O3",
                "-std=c++17",
                "-Wall",
                "-Wextra",
                "-pedantic",
                str(ROOT / "verify.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        negatives(binary, path)
        check_rows(binary, path, basis())
        if args.exceptions:
            pairs = [(g, n) for g, (_, vals) in EXCEPTIONS.items() for n in vals]
            check_rows(binary, path, pairs, published=True)
    print("PASS  all requested tests")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"FAIL {err}")
