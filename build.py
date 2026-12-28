#!/usr/bin/env python3
"""Build a half-marked Kirkman frame with n groups of size 2g.

Covers the full spectrum for n >= 2. Use --export for expanded class,x,y,z files.
Verification is exhaustive and storage is quadratic in the order.
"""

from functools import lru_cache
from itertools import product, combinations
from pathlib import Path
import argparse, csv, json, sys

import small
from core import (
    DATA,
    need,
    test_schedule,
    cyclic,
    four,
    five_small,
    six,
    table,
    td,
    output_file,
)


def action(g, n):
    """Expand a list of representatives with either one or three seed copies."""
    q = n - (n % 2 == 0)
    F = 2 * g // 3
    C = 1 if g == 6 else 4
    L = g // (3 * C)
    normal, macro = json.loads((DATA / f"{g}-{n}.json").read_text())
    need(g in (6, 12) and n >= 4 and F == 2 * L * C, "action parameters")
    for s, limit in ((normal, 2 * g), (macro, F)):
        for r, t in s:
            need(
                type(r) is int
                and (0 if q < n else L) <= r < 2 * L
                and len(t) == 3
                and all(type(x) is int and 0 <= x < limit * n for x in t),
                "representative",
            )

    def shift(x, a, b, z):
        i, y = divmod(x, F)
        return (
            3 * ((q if i == q else (i + a) % q) * F + y // C * C + (y + b) % C) + z % 3
        )

    schedule = []
    for hole, r, b, j in product(range(n), range(L), range(C), range(3)):
        typ = r + (L if hole < q else 0)
        row = []
        for d, T in normal:
            if d != typ:
                continue
            for a in range(q) if hole == q else [hole]:
                row.append(tuple(shift(x // 3, a, b, x + j) for x in T))
        for d, T in macro:
            if d != typ:
                continue
            for a in range(q) if hole == q else [hole]:
                for z in range(3):
                    row.append(
                        tuple(
                            shift(x, a, b, t) for x, t in zip(T, (z, z + j, 2 * z + j))
                        )
                    )
        schedule.append(row)
    return schedule


def two_by_seven():
    """Two partial classes developed by translations of the seven groups."""
    seeds = table("seed7.txt", [4] * 16)
    need(
        all(0 <= r < 2 and all(0 <= x < 28 for x in T) for r, *T in seeds),
        "seed range",
    )

    def point(x, i):
        return 4 * ((x + i) % 7) + 2 * (x // 14) + (x % 14) // 7

    return [
        [tuple(point(x, i) for x in T) for b, *T in seeds if r == b]
        for i, r in product(range(7), range(2))
    ]


def tournament(n):
    """Use one signed pattern common to orders 11 and 23."""
    need(n in (11, 23), "prime order")
    S = sorted({x * x % n for x in range(1, n)})
    signs = {}
    for t in product(range(1, n), repeat=3):
        if len(set(t)) < 3:
            continue
        key = tuple(int(x in S) for x in t) + tuple(
            int((y - x) % n in S) for x, y in combinations(t, 2)
        )
        if key not in signs:
            signs[key] = t
    reps = json.loads((DATA / "pattern.json").read_text())
    need(len(reps) == 48, "pattern count")
    need(all(tuple(h) in signs for _, h, _ in reps), "missing sign pattern")
    return [
        [
            tuple(12 * ((a + x * s) % n) + t for x, t in zip(signs[tuple(h)], T))
            for b, h, T in reps
            if b == r
            for s in S
        ]
        for a, r in product(range(n), range(6))
    ]


def triple(x, y, m):
    """Column coordinates of a transversal in class y, starting at x."""
    if m == 4:
        return x, x ^ y, x ^ (0, 2, 3, 1)[y]
    need(m > 0 and m % 2 == 1, "odd factor or four required")
    return x, (x + y) % m, (x + 2 * y) % m


def inflate(sub, m):
    """Each point becomes m consecutive points. Its marking is unchanged."""
    return [
        [
            tuple(m * a + t for a, t in zip(B, triple(x, y, m)))
            for B in row
            for x in range(m)
        ]
        for row in sub
        for y in range(m)
    ]


def assemble(g, width, groups, rows, common=True, inflation=False):
    """Replace each master point by width groups and fill each master group."""
    total = sum(map(len, groups))
    n = width * total + int(common)
    out = [[] for _ in range(g * n)]
    G = width * g
    for row in rows:

        def point(x):
            i, y = divmod(x, 2 * G)
            b, z = divmod(y, G)
            return 2 * g * (width * row[i] + z // g) + g * b + z % g

        H = inflate(build(g, len(row)), width) if inflation else build(G, len(row))
        for c, C in enumerate(H):
            out[G * row[c // G] + c % G].extend(tuple(map(point, T)) for T in C)
    for group in groups:
        if group:
            ids = [width * i + b for i in group for b in range(width)]
            if common:
                ids.append(n - 1)
            for c, C in enumerate(build(g, len(ids))):
                out[g * ids[c // g] + c % g].extend(
                    tuple(2 * g * ids[x // (2 * g)] + x % (2 * g) for x in T) for T in C
                )
    return out


def single(g, width, t, inflate_first=False):
    return assemble(
        g, width, [[i] for i in range(t)], [list(range(t))], inflation=inflate_first
    )


def four_columns(g, m, common):
    need(m in (4, 5), "four-column parameter")
    groups = [list(range(m * i, m * (i + 1))) for i in range(4)]
    rows = []
    for x, y in product(range(m), repeat=2):
        v = triple(x, y, m) + (y,)
        rows.append([m * i + b for i, b in enumerate(v)])
    return assemble(g, 1, groups, rows, common)


def nineteen_master(g, width):
    """TD(5,4) with one point removed in its last group."""
    groups = [list(range(4 * i, min(4 * i + 4, 19))) for i in range(5)]
    rows = []
    for x, y in product(range(4), repeat=2):
        v = triple(x, y, 4) + (x ^ y ^ (0, 2, 3, 1)[y], y)
        rows.append([4 * i + b for i, b in enumerate(v) if 4 * i + b < 19])
    return assemble(g, width, groups, rows)


def parameters(k):
    need(k >= 23, "induction begins at 23")
    if k <= 66:
        q = next(m for m in (5, 7, 9, 11) if 4 * m + 3 <= k <= 6 * m)
    else:
        v = (k - 3) // 4
        q = next(m for m in range(v, v - 4, -1) if m % 6 in (1, 5))
    d = k - 4 * q
    if d <= q:
        r, s = d, 0
    else:
        r, s = min(q, d - 3), max(3, d - q)
    need(
        q >= 5 and 3 <= r <= q and (s == 0 or 3 <= s <= q) and 4 * q + r + s == k,
        "split",
    )
    return q, r, s


def recursive(g, n, width):
    k = (n - 1) // width
    need(k * width + 1 == n, "master divisibility")
    par = (5, 2, 0) if k == 22 and width > 1 else parameters(k)
    groups, rows = td(*par)
    return assemble(g, width, groups, rows)


def two(n):
    if n == 7:
        return two_by_seven()
    if n in (10, 22):
        return small.fixed(n)
    if n == 19:
        return small.nineteen()
    if n == 34:
        return small.thirty_four()
    if n == 58:
        return nineteen_master(2, 3)
    if n in (13, 16, 28, 40, 52):
        return cyclic(2, n)
    if n >= 67:
        return recursive(2, n, 3)
    if n % 6 == 1:
        return single(2, 6, (n - 1) // 6)
    return single(2, 9, (n - 1) // 9)


def larger(g, n):
    if g % 3 == 0:
        if g % 24 == 0:
            return inflate(build(g // 4, n), 4)
        a = 3 if g % 2 else (6 if g % 4 else 12)
    elif g % 2:
        a = 1
    elif g % 4 == 2:
        if n == 4:
            return small.colored(g // 2)
        a = 2
    elif g % 8:
        a = 4
    elif (g, n) == (8, 4):
        return small.colored(4)
    else:
        return inflate(build(g // 4, n), 4)
    need(g % a == 0 and g // a % 2 == 1, "odd inflation factor")
    return inflate(build(a, n), g // a)


@lru_cache(maxsize=None)
def build(g, n):
    need(
        type(g) is int
        and type(n) is int
        and g > 0
        and n >= 4
        and g * (n - 1) % 6 == 0
        and (g, n) != (2, 4),
        "need positive g, n >= 4, 6 dividing g(n-1), and (g,n) different from (2,4)",
    )
    if g == 1:
        S = cyclic(1, n) if n <= 19 else single(1, 6, (n - 1) // 6)
    elif g == 2:
        S = two(n)
    elif g == 3:
        if n == 5:
            S = five_small()
        elif n % 6 == 1:
            S = inflate(build(1, n), 3)
        elif n in (9, 11, 15, 23, 27):
            S = cyclic(3, n)
        elif n in (17, 21, 29, 33, 41):
            S = single(3, 4, (n - 1) // 4)
        elif n == 35:
            groups, rows = td(7, 7, 0)
            S = assemble(3, 1, groups[:5], rows, common=False)
        elif n == 39:
            S = nineteen_master(3, 2)
        else:
            S = recursive(3, n, 2)
    elif g == 4:
        if n == 4:
            S = small.four_by_eight()
        elif n == 7:
            S = inflate(build(1, 7), 4)
        elif n == 10:
            S = cyclic(4, 10)
        else:
            S = single(4, 3, (n - 1) // 3)
    elif g not in (6, 12):
        S = larger(g, n)
    elif n >= 24:
        S = recursive(g, n, 1)
    elif g == 12 and n % 2 == 1:
        S = inflate(build(3, n), 4)
    elif g == 6 and n in (4, 5, 6):
        S = {4: four, 5: lambda: cyclic(6, 5), 6: six}[n]()
    elif (g, n) in ((6, 7), (6, 10), (12, 4), (12, 10)):
        S = inflate(build(g // 3, n), 3)
    elif g == 6 and n in (11, 23):
        S = tournament(n)
    elif (g, n) in ((6, 14), (6, 15), (6, 18), (12, 6)):
        S = action(g, n)
    elif n in (16, 20):
        S = four_columns(g, n // 4, False)
    elif n in (13, 19, 22):
        S = single(g, 3, (n - 1) // 3, True)
    elif n in (17, 21):
        S = four_columns(g, (n - 1) // 4, True)
    else:
        S = cyclic(g, n)
    test_schedule(S, g, n)
    return S


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("g", type=int)
    parser.add_argument("n", type=int, nargs="+")
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(exist_ok=True, parents=True)
    writer = None
    for n in args.n:
        H = build(args.g, n)
        row = test_schedule(H, args.g, n)
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        if args.export:
            output_file(args.export / f"frame-{args.g}-{n}.csv", H)
        build.cache_clear()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(f"FAIL {exc}")
