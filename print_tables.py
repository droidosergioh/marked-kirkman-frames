#!/usr/bin/env python3
"""Create the printable certificate tables from the small text files."""

from itertools import groupby
from pathlib import Path
import sys
import textwrap

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from core import read_starter, need, DATA
from generate import CYCLES
from small import read_json

OUT = ROOT / "paper"


def emit(title, words, width=92):
    lines = textwrap.wrap(
        " ".join(words),
        initial_indent=f"{title}  ",
        subsequent_indent=" " * (len(title) + 2),
        width=width,
        break_long_words=False,
    )
    need(lines and max(map(len, lines)) <= width, "overwide line")
    return "\n".join(lines) + "\n"


def group_rows(title, entries, hexadecimal=False):
    lines = ""
    for r, rows in groupby(sorted(entries, key=lambda a: a[0]), key=lambda a: a[0]):
        words = []
        for _, row in rows:
            need(len(row) == 3, "triple length")
            for x in row:
                need(0 <= x < (256 if hexadecimal else 100), "point encoding")
            words.append(
                "".join(format(x, "02X" if hexadecimal else "02d") for x in row)
            )
        lines += emit(f"{title} {r}", words)
    return lines


def direct(g, n):
    def plain(name):
        return [
            tuple(map(int, row.split()))
            for row in (DATA / name).read_text(encoding="ascii").splitlines()
        ]

    if (g, n) == (2, 7):
        rows = plain(f"seed{n}.txt")
    elif g == 2 and n in (10, 22):
        rows = plain(f"2-{n}.txt")
    elif (g, n) == (2, 19):
        return read_json("2-19.json")[-1]
    elif g == 4:
        return [
            (r, [8 * i + 4 * b + k for i, b, k in block])
            for r, block in read_json("4-4.json")[-1]
        ]
    elif (g, n) == (3, 5):
        rows = plain("frames/small5.txt")
    elif (g, n) == (6, 4):
        header, *rows = plain("frames/six4-C3.txt")
        need(header == (0, 1, 2, 1), "four-group rotation")
    elif (g, n) == (6, 5):
        rows = [(0, *t) for t in plain("frames/adder5.txt")]
    elif (g, n) == (6, 6):
        rows = plain("frames/six6-oc.txt")
    else:
        raise ValueError(f"unknown case {g},{n}")
    return [(r, t) for r, *t in rows]


def small(g, n):
    return group_rows(f"{g:02}/{n:03}", direct(g, n))


def mixed(g, n):
    ordinary, heavy = read_json(f"{g}-{n}.json")
    return group_rows(f"{g:02}/{n:03} A", ordinary, True) + group_rows(
        f"{g:02}/{n:03} B", heavy, True
    )


def cyclic(g, n):
    S, T = read_starter(g, n)
    X = [x for x, y in S]
    d = [v for v in range(1, g * n // 2 + 1) if v % n]
    need([(y - x) % (g * n) for x, y in S] == d, "differences out of order")
    out = ""
    for key, field in (("X", X), ("T", [v for t in T for v in t])):
        need(len(field) == g * (n - 1) // 2 and max(field) < 256, "cyclic fields")
        out += emit(
            f"{g:02}/{n:03} {key}",
            [
                "".join(f"{z:02X}" for z in field[i : i + 8])
                for i in range(0, len(field), 8)
            ],
            94,
        )
    if (g == 1 and n <= 37) or (g == 3 and n <= 13):
        first, second = out.splitlines()
        out = first + "  T  " + second.split(" T  ")[1] + "\n"
        need(len(out.rstrip()) <= 94, "joined line")
    return out


def colors():
    t = ""
    for b in (2, 3):
        data = read_json(f"color{b}.json")
        for h in range(4):
            t += emit(
                f"C{b}/{h}",
                [f"{m:02d}." + "".join(map(str, z)) for i, m, z in data if i == h],
            )
    return t


def pattern():
    result = ""
    for r in range(6):
        words = []
        for k, bits, labels in read_json("pattern.json"):
            if k == r:
                words.append(
                    "".join(map(str, bits)) + "." + "".join(f"{x:X}" for x in labels)
                )
        result += emit(f"P/{r}", words, 94)
    return result


def witnesses():
    """The first realization of each six-bit word used in the two signed frames."""
    from itertools import permutations

    bits = sorted({tuple(h) for _, h, _ in read_json("pattern.json")})
    need(len(bits) == 14, "number of distinct sign words")
    reps = {}
    for p in (11, 23):
        squares = {i * i % p for i in range(1, p)}
        for u, v, w in permutations(range(1, p), 3):
            key = tuple(int(i % p in squares) for i in (u, v, w, v - u, w - u, w - v))
            reps.setdefault((p, key), (u, v, w))

    def entry(h):
        return "  ".join(
            ["".join(map(str, h))]
            + ["(" + ",".join(map(str, reps[p, h])) + ")" for p in (11, 23)]
        )

    return "".join(f"{entry(x):<34} {entry(y)}\n" for x, y in zip(bits[:7], bits[7:]))


def tables():
    return {
        "color": colors(),
        "signed": pattern(),
        "choices": witnesses(),
        "direct": "".join(small(g, n) for g, n in [(3, 5), (6, 4), (6, 5), (6, 6)]),
        "small": "".join(small(g, n) for g, n in [(2, 7), (2, 10), (2, 19), (2, 22)]),
        "four": small(4, 4),
        "mixed1": mixed(6, 14),
        "mixed2": mixed(6, 15) + mixed(6, 18) + mixed(12, 6),
        "bundle": mixed(2, 34),
        "starters1": "".join(cyclic(1, n) for n in (7, 13, 19)),
        "starters3": "".join(cyclic(3, n) for n in (9, 11, 15, 23, 27)),
        "starters": "".join(cyclic(g, n) for g, n in sorted(CYCLES)),
    }


if __name__ == "__main__":
    for key, text in tables().items():
        (OUT / f"{key}.txt").write_bytes(text.encode("ascii"))
        print(key, len(text.splitlines()), max(map(len, text.splitlines())))
