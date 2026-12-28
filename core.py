#!/usr/bin/env python3
"""Incidence checks and the smaller common ingredients.

Point 2*g*i+j is in group i and is marked when 0 <= j < g.
The partial class g*i+a misses group i. Python 3.10+ suffices.
"""

from __future__ import annotations

import csv
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "certificates"


class Invalid(ValueError):
    """The input, expanded design, or a proposed intermediate step failed."""


def need(test, message):
    if not test:
        raise Invalid(message)


def table(filename, widths):
    """Parse only the expected number of rows of unsigned decimal integers."""
    rows = (DATA / filename).read_text(encoding="ascii").splitlines()
    need(len(rows) == len(widths), f"{filename} has the wrong number of rows")
    result = []
    for i, (row, width) in enumerate(zip(rows, widths), 1):
        words = row.split()
        need(
            len(words) == width and all(w.isdecimal() and len(w) <= 6 for w in words),
            f"{filename}, row {i} is malformed",
        )
        result.append(tuple(map(int, words)))
    return result


def read_starter(g, n):
    """Check all four multiset equalities, including multiplicity."""
    modulus = g * n
    m = g * (n - 1) // 2
    file = f"frames/cyc-{g}-{n}.txt"
    rows = table(file, [1] + [2] * m + [3] * (m // 3))
    need(rows[0] == (n,), f"wrong header in {file}")
    S, T = rows[1 : m + 1], rows[m + 1 :]
    D = [v for v in range(modulus) if v % n]
    need(sorted(v for row in S for v in row) == D, f"{file} endpoints")
    need(
        sorted([(x + y) % modulus for x, y in S] + [v for row in T for v in row]) == D,
        f"{file} sums and triples",
    )
    for name, blocks in (("pair", S), ("triple", T)):
        need(
            sorted((x - y) % modulus for row in blocks for x, y in permutations(row, 2))
            == D,
            f"{file} ordered {name} differences",
        )
    return S, T


def cyclic(g, n):
    modulus = g * n
    if (g, n) == (6, 5):
        # A general (not necessarily strong) starter on two copies of Z_30.
        base = table("frames/adder5.txt", [3] * 16)
        need(all(0 <= v < 60 for t in base for v in t), "out of range in adder5")
    else:
        S, T = read_starter(g, n)
        base = T + [((s + t) % modulus, s + modulus, t + modulus) for s, t in S]

    def move(x, a):
        layer, value = divmod(x, modulus)
        j, i = divmod((value + a) % modulus, n)
        return 2 * g * i + g * layer + j

    return [
        [tuple(move(x, i + j * n) for x in t) for t in base]
        for i in range(n)
        for j in range(g)
    ]


def four():
    """A frame of type (6;12)^4, with two commuting permutations of order 3."""
    header, *base = table("frames/six4-C3.txt", [4] + [4] * 48)
    shift = header
    need(all(0 <= x < 3 for x in shift), "bad rotation header")
    need([r for r, *_ in base] == [i // 12 for i in range(48)], "bad seed class")
    need(all(0 <= x < 48 for _, *t in base for x in t), "bad four-group label")

    def move(x, t, j):
        b, y = divmod(x, 12)
        c, z = divmod(y, 3)
        if b == 3:
            z += t * shift[c]
        else:
            b = (b + t) % 3
        return 12 * b + 3 * c + (z + j) % 3

    return [
        [
            tuple(move(x, hole % 3, j) for x in block)
            for r, *block in base
            if r == 2 * (hole != 3) + b
        ]
        for hole in range(4)
        for b in range(2)
        for j in range(3)
    ]


def test_schedule(rounds, g, n):
    """Direct incidence test. Visit every unordered pair including forbidden pairs."""
    v = 2 * g * n
    label = f"frame ({g};{2*g})^{n}"
    need(len(rounds) == g * n, f"{label} round count")
    inside = [x < 2 * g * n and x % (2 * g) < g for x in range(v)]
    pairs = bytearray(v * v)
    inside_pairs = 0
    count = 0
    for c, blocks in enumerate(rounds):
        hole = c // g
        expected = v - 2 * g
        need(len(blocks) * 3 == expected, f"{label} class {c} length")
        used = bytearray(v)
        for block in blocks:
            need(len(block) == 3, f"{label} nontriple")
            for x in block:
                if type(x) is not int or x < 0 or x >= v or used[x]:
                    raise Invalid(f"{label} repeated or invalid point, class {c}, {block}")
                used[x] = 1
            if sum(inside[x] for x in block) == 2:
                raise Invalid(f"{label} subsystem not closed, class {c}, {block}")
            for x, y in combinations(sorted(block), 2):
                if pairs[x * v + y]:
                    raise Invalid(f"{label} repeated pair {(x,y)} in class {c}")
                pairs[x * v + y] = 1
                inside_pairs += inside[x] and inside[y]
                count += 1
        for x in range(v):
            if used[x] != (x // (2 * g) != hole):
                raise Invalid(f"{label} wrong coverage of {x} in class {c}")
    for x, y in combinations(range(v), 2):
        if pairs[x * v + y] != (x // (2 * g) != y // (2 * g)):
            raise Invalid(f"{label} wrong multiplicity for pair {(x,y)}")
    expected = n * (n - 1) * g * g // 2
    need(inside_pairs == expected, f"{label} subsystem pair count")
    return dict(
        design=label,
        points=v,
        inner=g * n,
        rounds=len(rounds),
        blocks=count // 3,
        pairs=count,
        inner_pairs=inside_pairs,
    )


def output_file(path, rounds):
    with path.open("w", encoding="ascii", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["class", "x", "y", "z"])
        for c, blocks in enumerate(rounds):
            writer.writerows((c, *row) for row in blocks)


def five_small():
    base = table("frames/small5.txt", [4] * 24)
    need([r for r, *_ in base] == [i // 8 for i in range(24)], "bad seed class")
    need(all(0 <= x < 30 for _, *t in base for x in t), "bad seed label")
    return [
        [tuple((x + 6 * a) % 30 for x in row) for b, *row in base if r == b]
        for a in range(5)
        for r in range(3)
    ]


def six():
    base = table("frames/six6-oc.txt", [4] * 48)
    need([r for r, *_ in base] == [0] * 4 + [1] * 4 + [2] * 20 + [3] * 20, "bad seed order")
    need(all(0 <= x < 72 for _, *t in base for x in t), "bad six-group label")

    def move(x, a, j):
        b, y = divmod(x, 12)
        return 12 * (5 if b == 5 else (b + a) % 5) + 3 * (y // 3) + (x + j) % 3

    return [
        [
            tuple(move(x, a, j) for x in row)
            for b, *row in base
            if b == (r if hole == 5 else r + 2)
            for a in (range(5) if hole == 5 else [hole])
        ]
        for hole in range(6)
        for r in range(2)
        for j in range(3)
    ]


def td(q, r, s):
    """Rows are x,y,x+y,x+2y,x+3y,x+4y over the indicated ring.
    At q=9 the slopes are 1,2,w,1+w, with w^2=-1 over the field of order 3.
    """

    def coords(x, y):
        if q != 9:
            return [x, y] + [(x + i * y) % q for i in range(1, 5)]
        u, v, w, z = x % 3, x // 3, y % 3, y // 3
        return [x, y] + [
            (u + a * w - b * z) % 3 + 3 * ((v + a * z + b * w) % 3)
            for a, b in ((1, 0), (2, 0), (0, 1), (1, 1))
        ]

    buckets = [list(range(i * q, i * q + q)) for i in range(4)]
    buckets += [list(range(4 * q, 4 * q + r)), list(range(4 * q + r, 4 * q + r + s))]
    expected = {(x, y) for a, b in combinations(buckets, 2) for x in a for y in b}
    blocks = []
    for x, y in product(range(q), repeat=2):
        row = tuple(v[z] for v, z in zip(buckets, coords(x, y)) if z < len(v))
        for pair in combinations(row, 2):
            need(pair in expected, "invalid or repeated transversal pair")
            expected.remove(pair)
        blocks.append(row)
    need(not expected, "missing transversal pair")
    return buckets, blocks
