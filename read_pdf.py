#!/usr/bin/env python3
"""Read the displayed tables back from the PDF and re-create the proof data.

Requires Poppler's pdftotext and a C++17 compiler. The certificate directory
is not read. A temporary copy of each required input is made from the PDF.
"""

from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import build
import core
import small
import verify_all

from core import need

HEADER = re.compile(r"(?:\d{2}/\d{3}|C[23]/[0-3]|P/[0-5])\Z")
HEX = re.compile(r"(?:[0-9A-F]{2}){1,8}\Z")


def fields(filename):
    text = subprocess.check_output(
        ["pdftotext", "-layout", str(filename), "-"], text=True
    )
    records = []
    lines = 0
    in_data = False
    for line in text.splitlines():
        words = line.split()
        if words and HEADER.fullmatch(words[0]):
            records.append(words)
            in_data = True
        elif in_data and words and all(HEX.fullmatch(w) for w in words):
            records[-1].extend(words)
        else:
            in_data = False
        lines += in_data
    print("Decoded", len(records), "table records on", lines, "printed lines")
    return records


def choices(filename, rows):
    """Check all printed realizations using only integer arithmetic."""
    from itertools import permutations

    text = subprocess.check_output(
        ["pdftotext", "-layout", str(filename), "-"], text=True
    )
    rep = r"\((\d+),(\d+),(\d+)\)"
    entries = re.findall(r"(?<!\d)([01]{6})\s+" + rep + r"\s+" + rep, text)
    words = {"".join(map(str, h)) for _, h, _ in rows}
    need(
        len(entries) == len(words) == 14 and {e[0] for e in entries} == words,
        "distinct words in the realization table",
    )
    for p, start in ((11, 1), (23, 4)):
        Q = {x * x % p for x in range(1, p)}
        first = {}
        for u, v, w in permutations(range(1, p), 3):
            h = "".join(str(int(x % p in Q)) for x in (u, v, w, v - u, w - u, w - v))
            first.setdefault(h, (u, v, w))
        for e in entries:
            triple = tuple(map(int, e[start : start + 3]))
            need(first.get(e[0]) == triple, "incorrect signed representative")
    print("All 28 displayed triples realize their prescribed signs")


def signed(rows):
    # The proof in Appendix D reduces the incidence tests to two
    # multiplicity statements about signs and positions.
    slots, pairs = Counter(), Counter()
    for r, h, positions in rows:
        need(len(h) == 6 and len(positions) == 3, "signed entry length")
        need(sum(x < 6 for x in positions) in {1, 3}, "signed entry marking")
        for x, bit in zip(positions, h):
            slots[r, x, bit] += 1
        for (x, y), bit in zip(combinations(positions, 2), h[3:]):
            pairs[x, y, bit] += 1
            pairs[y, x, 1 - bit] += 1
    need(
        all(slots[r, x, b] == 1 for r in range(6) for x in range(12) for b in range(2))
        and sum(slots.values()) == 144,
        "class sign",
    )
    need(
        all(pairs[x, y, b] == 1 for x in range(12) for y in range(12) for b in range(2))
        and sum(pairs.values()) == 288,
        "pair sign",
    )
    print("Signed table verified: 144 class entries and 288 ordered pair signs")


def parse(filename, dest):
    mask = defaultdict(list)
    signs = []
    tables = defaultdict(list)
    mixed = defaultdict(lambda: [[], []])
    starters = defaultdict(dict)

    for name, *words in fields(filename):
        if name.startswith("C"):
            b, h = int(name[1]), int(name[3])
            for w in words:
                need(re.fullmatch(r"[0-9]{2}\.[012]{4}", w), "color entry")
                mask[b].append((h, int(w[:2]), list(map(int, w[3:]))))
            continue
        if name.startswith("P"):
            for w in words:
                need(re.fullmatch(r"[01]{6}\.[0-9AB]{3}", w), "signed entry")
                signs.append(
                    [int(name[2]), list(map(int, w[:6])), [int(x, 16) for x in w[7:]]]
                )
            continue
        key = tuple(map(int, name.split("/")))
        if words[0] in ("X", "T"):
            while words:
                field = words.pop(0)
                data = []
                need(
                    field in "XT" and field not in starters[key], "cyclic field header"
                )
                while words and HEX.fullmatch(words[0]):
                    data.extend(bytes.fromhex(words.pop(0)))
                starters[key][field] = data
            continue
        lift = words[0] in ("A", "B")
        output = mixed[key][int(words.pop(0) == "B")] if lift else tables[key]
        row = int(words.pop(0))
        need(words, "empty row")
        for w in words:
            need(len(w) == 6, "triple length")
            output.append(
                (row, [int(w[i : i + 2], 16 if lift else 10) for i in [0, 2, 4]])
            )

    def put(name, seq):
        with (dest / name).open("w", encoding="ascii") as f:
            for t in seq:
                print(*t, file=f)

    def store(name, data):
        (dest / name).write_text(json.dumps(data), encoding="ascii")

    (dest / "frames").mkdir()
    need(set(mask) == {2, 3}, "need both colored tables")
    for b in (2, 3):
        store(f"color{b}.json", mask[b])
    signed(signs)
    choices(filename, signs)
    store("pattern.json", signs)
    for (g, n), data in mixed.items():
        store(f"{g}-{n}.json", data)
    for (g, n), data in tables.items():
        rows = [(r, *t) for r, t in data]
        if (g, n) == (2, 7):
            put(f"seed{n}.txt", rows)
        elif (g, n) in {(2, 10), (2, 22)}:
            put(f"2-{n}.txt", rows)
        elif (g, n) == (2, 19):
            store("2-19.json", [19, 7, data])
        elif (g, n) == (4, 4):
            encoded = [(r, [(x // 8, (x // 4) % 2, x % 4) for x in T]) for r, T in data]
            store("4-4.json", [4, "xor", encoded])
        elif (g, n) == (6, 5):
            need(all(r == 0 for r, _ in data), "unexpected class")
            put("frames/adder5.txt", [T for _, T in data])
        elif (g, n) == (6, 4):
            put("frames/six4-C3.txt", [(0, 1, 2, 1), *rows])
        elif (g, n) == (6, 6):
            put("frames/six6-oc.txt", rows)
        elif (g, n) == (3, 5):
            put("frames/small5.txt", rows)
        else:
            raise ValueError(f"unknown frame {(g,n)}")
    for (g, n), data in starters.items():
        N = g * n
        diffs = [d for d in range(1, N // 2 + 1) if d % n]
        X, T = data["X"], data["T"]
        need(len(X) == len(T) == len(diffs), "cyclic length")
        put(
            f"frames/cyc-{g}-{n}.txt",
            [
                (n,),
                *((x, (x + d) % N) for x, d in zip(X, diffs)),
                *(T[i : i + 3] for i in range(0, len(T), 3)),
            ],
        )
    print(
        "Direct, ternary, signed, cyclic frames:",
        len(tables),
        len(mixed),
        2,
        len(starters),
    )
    # Every generator and packer will now read only the decoded copies.
    core.DATA = small.DATA = build.DATA = dest
    build.build.cache_clear()
    for b in (2, 3):
        need(len(small.template(b)) == 8 * b, "color table")
    print("Checked 5 colors, 40 partial classes, 160 colored triples")
    return sorted([*tables, *mixed, (6, 11), (6, 23), *starters])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "pdf", nargs="?", type=Path, default=ROOT / "paper" / "main.pdf"
    )
    parser.add_argument("--compiler", default="c++")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        dest = Path(work)
        cases = parse(args.pdf, dest)
        need(len(cases) == 37 and len(set(cases)) == 37, "missing or extra parameters")
        verify_all.verify_sources()
        binary = dest / "verify"
        subprocess.run(
            [
                args.compiler,
                "-O3",
                "-std=c++17",
                str(ROOT / "verify.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        verify_all.check_rows(binary, dest / "data.csv", cases)
    print("PASS  all printed certificates")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"FAIL {err}")
