#!/usr/bin/env python3
"""Every possible exception in Dukes and Lamken, Theorems 3.6, 3.8, 3.9."""

import csv
import sys
import argparse
from pathlib import Path
from build import build
from core import output_file, need

EXCEPTIONS = {
    3: ("3.6", [83, 87, 107, 111, 139, 179]),
    12: ("3.8", [6, 10, 12, 14, 18, 26, 30]),
    6: (
        "3.9",
        [
            4,
            6,
            *range(10, 21),
            22,
            23,
            24,
            *range(26, 35),
            38,
            39,
            42,
            44,
            46,
            51,
            52,
            60,
            94,
            95,
            96,
            98,
            99,
            100,
            102,
            104,
            106,
            107,
            108,
            110,
            111,
            116,
            138,
            140,
            142,
            146,
            150,
            154,
            156,
            158,
            162,
            166,
            170,
            172,
            174,
            206,
        ],
    ),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--export", type=Path, help="directory for expanded class,x,y,z files"
    )
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(exist_ok=True, parents=True)
    writer = csv.writer(sys.stdout, lineterminator="\n")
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
    for g, (tag, values) in EXCEPTIONS.items():
        need(values == sorted(set(values)), "repeated or misordered case")
        for n in values:
            design = build(g, n)
            length = sum(map(len, design))
            need(3 * length == 2 * g * g * n * (n - 1), "block count")
            writer.writerow(
                [
                    tag,
                    g,
                    n,
                    2 * g * n,
                    g * n,
                    len(design),
                    length,
                    3 * length,
                    3 * length // 4,
                ]
            )
            sys.stdout.flush()
            if args.export:
                output_file(args.export / f"frame-{g}-{n}.csv", design)
            del design
            build.cache_clear()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(f"FAIL {exc}")
