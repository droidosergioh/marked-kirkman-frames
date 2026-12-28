#!/usr/bin/env python3
"""Lift the projected input of Appendix G using python-sat's CaDiCaL 1.9.5."""

from pathlib import Path
from collections import defaultdict
from itertools import product, combinations
import argparse
import json
import sys
import tempfile

from pysat.solvers import Solver

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import small
from core import test_schedule, need


def read_projection(filename):
    rows = [list(map(int, t.split())) for t in filename.read_text().splitlines()]
    normal, heavy = [], []
    for r, k, *T in rows:
        need(
            len(T) == 3 and k in (1, 3) and 0 <= r < 4 and all(0 <= v < 48 for v in T),
            "projection syntax",
        )
        (normal if k == 1 else heavy).append((r, T))
    need(len(normal) == 54 and len(heavy) == 12, "projection size")
    return normal, heavy


def cnf(normal):
    clauses, suffixes, variables = [], [], []
    flags = defaultdict(list)

    def trit():
        w = [3 * len(variables) + i for i in [1, 2, 3]]
        variables.append(w)
        clauses.append(w)
        clauses.extend([[-p, -q] for p, q in combinations(w, 2)])
        return w

    def difference(x, y):
        d = trit()
        for u, v in product(range(3), repeat=2):
            a, b, c = x[u], y[v], d[(u - v) % 3]
            clauses.extend([[-a, -b, c], [-a, -c, b], [-b, -c, a]])
        return d

    for r, T in normal:
        selected = [trit() for _ in T]
        suffixes.append(selected)
        if r < 2:
            clauses.append([selected[0][0]])
        for x, t in zip(T, selected):
            if x >= 44:
                clauses.append([t[0]])
            elif r >= 2:
                flags["point", r, x].append(t)
        for (x, a), (y, b) in combinations(zip(T, selected), 2):
            if max(x, y) >= 44:
                continue
            d = (y // 4 - x // 4) % 11
            if d:
                if d > 5:
                    x, y, a, b, d = y, x, b, a, 11 - d
                flags["pair", d, x % 4, y % 4].append(difference(a, b))
            else:
                if x % 4 > y % 4:
                    x, y, a, b = y, x, b, a
                z = difference(a, b)
                clauses.append([-z[0]])
                if x != y:
                    flags["same", x % 4, y % 4].append(z)
    # In a bundle, two distinct groups must have different trits.
    # Otherwise all three residues are required.
    for flag, group in flags.items():
        if len(group) == 2:
            for t in group:
                clauses.append([-t[0]])
        else:
            need(len(group) == 3, "unexpected projected multiplicity")
        for i in range(3):
            for x, y in combinations(group, 2):
                clauses.append([-x[i], -y[i]])
            if len(group) == 3 or i:
                clauses.append([x[i] for x in group])
    clauses.append([-suffixes[0][1][2]])
    return clauses, suffixes


def lift(normal, limit):
    clauses, positions = cnf(normal)
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        solver.conf_budget(limit)
        if solver.solve_limited() is not True:
            raise RuntimeError("no lift found with these settings")
        model = set(solver.get_model())
    return [
        (r, [3 * x + next(i for i in range(3) if v[i] in model) for x, v in zip(T, row)])
        for (r, T), row in zip(normal, positions)
    ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("projection", type=Path)
    parser.add_argument("--limit", type=int, default=2000000)
    args = parser.parse_args()
    normal, heavy = read_projection(args.projection)
    result = json.dumps([lift(normal, args.limit), heavy])
    with tempfile.TemporaryDirectory() as work:
        small.DATA = Path(work)
        (small.DATA / "2-34.json").write_text(result)
        test_schedule(small.thirty_four(), 2, 34)
    print(result, end="")
