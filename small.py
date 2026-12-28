#!/usr/bin/env python3
"""The small marked frames with g not divisible by three.

The public entry point and the independent final incidence check are in build.py.
"""

from itertools import product, combinations
from math import gcd
import json

from core import DATA, need, table


def read_json(name):
    return json.loads((DATA / name).read_text(encoding="ascii"))


def four_by_eight():
    """Develop over the additive group of order four and exponent two."""
    g, mode, entries = read_json("4-4.json")
    need((g, mode, len(entries)) == (4, "xor", 32), "order-four input")
    out = [[] for _ in range(16)]
    for h, row in entries:
        for j in range(4):
            out[4 * h + j].append(tuple(8 * i + 4 * b + (x ^ j) for i, b, x in row))
    return out


def coarse(h, mask):
    """Four blocks on four groups of size four, avoiding group h."""
    groups = [i for i in range(4) if i != h]
    for a, b in product(range(2), repeat=2):
        marks = (a, b, a ^ b)
        row = []
        for j, i in enumerate(groups):
            c = marks[j]
            bit = marks[(j + 1) % 3] ^ ((mask >> (2 * j + c)) & 1)
            row.append(4 * i + 2 * c + bit)
        yield tuple(row)


def template(b):
    """Validate both decompositions of the colored table before use."""
    rows = read_json(f"color{b}.json")
    need(len(rows) == 8 * b and b in (2, 3), "template size")
    pending = [
        {(x, y) for x, y in combinations(range(16), 2) if x // 4 != y // 4}
        for _ in range(b)
    ]
    classes = []
    for j, (h, mask, colors) in enumerate(rows):
        need(
            h == j // (2 * b) and 0 <= mask < 64 and len(colors) == 4,
            "row or color count",
        )
        R = list(zip(coarse(h, mask), colors))
        need(
            sorted(x for row, _ in R for x in row)
            == [i for i in range(16) if i // 4 != h],
            "template class",
        )
        for T, z in R:
            need(
                0 <= z < b and sum((x % 4) // 2 for x in T) in (0, 2),
                "color or marking",
            )
            for pair in combinations(T, 2):
                need(pair in pending[z], "template repeated pair")
                pending[z].remove(pair)
        classes.append((h, j % (2 * b), R))
    need(all(not s for s in pending), "template missing pair")
    return classes


def colored(t):
    """Use four slopes in the field of order four or in the ring modulo t."""
    need(t == 4 or (t >= 5 and gcd(t, 6) == 1), "color expansion parameter")

    def suffix(i, y, d):
        if t != 4:
            return (y + i * d) % t
        w = (0, 2, 3, 1)[d]
        return y ^ (0, d, w, d ^ w)[i]

    out = [[] for _ in range(8 * t)]
    offset = 0
    widths = [2, 2] if t == 4 else [3] + [2] * ((t - 3) // 2)
    tables = {b: template(b) for b in set(widths)}
    for b in widths:
        for h, j, C in tables[b]:
            for row, z in C:
                for y in range(t):
                    out[2 * t * h + 2 * offset + j].append(
                        tuple(t * x + suffix(x // 4, y, offset + z) for x in row)
                    )
        offset += b
    need(offset == t, "color count")
    return out


def nineteen():
    n, mult, entries = read_json("2-19.json")
    need((n, mult, len(entries)) == (19, 7, 16), "affine representatives")
    out = [[] for _ in range(38)]
    for r, T in entries:
        need(r in (2, 3), "bad affine class")
        for a, b in product((1, 7, 11), range(n)):
            out[2 * b + r - 2].append(
                tuple(4 * ((a * (x // 4) + b) % n) + x % 4 for x in T)
            )
    return out


def fixed(n):
    """One fixed group, translated groups of order 9 or 21, two short orbits."""
    need(n in (10, 22), "fixed-group parameter")
    q = n - 1
    base = table(f"2-{n}.txt", [4] * (8 * q // 3 + 2))
    out = [[] for _ in range(2 * n)]

    def plus(i, j):
        if q == 9:
            return 3 * ((i // 3 + j // 3) % 3) + (i + j) % 3
        return (i + j) % q

    def point(x, y):
        i, b = divmod(x, 4)
        need(i <= q, "point out of range")
        return x if i == q else 4 * plus(i, y) + b

    for r in range(2):
        step = 1 if (n == 10 and r) else q // 3
        reps = [0, 3, 6] if step == 1 else range(q // 3)
        out[2 * q + r].extend(
            tuple(4 * plus(x, j * step) + r for j in range(3)) for x in reps
        )
    for r, *T in base:
        need(0 <= r < 4, "fixed class")
        for a in range(q):
            out[2 * q + r if r < 2 else 2 * a + r - 2].append(
                tuple(point(x, a) for x in T)
            )
    return out


def thirty_four():
    """A translation on eleven bundles, each consisting of three groups."""
    ordinary, heavy = read_json("2-34.json")
    need((len(ordinary), len(heavy)) == (54, 12), "thirty-four counts")
    out = [[] for _ in range(68)]

    def point(x, a, u):
        i, b = divmod(x, 4)
        need(0 <= i <= 11, "bundle index")
        return 132 + b if i == 11 else 4 * (3 * ((i + a) % 11) + u % 3) + b

    for r in range(2):
        out[66 + r] = [tuple(4 * (3 * i + x) + r for x in range(3)) for i in range(11)]
    for a, j in product(range(11), range(3)):
        for r, T in ordinary:
            need(0 <= r < 4, "ordinary class")
            out[66 + r if r < 2 else 2 * (3 * a + j) + r - 2].append(
                tuple(point(x // 3, a, x + j) for x in T)
            )
        for r, T in heavy:
            need(2 <= r < 4 and len(T) == 3, "heavy class")
            for x in range(3):
                out[2 * (3 * a + j) + r - 2].append(
                    tuple(point(c, a, u) for c, u in zip(T, (x, x + j, 2 * x + j)))
                )
    return out
