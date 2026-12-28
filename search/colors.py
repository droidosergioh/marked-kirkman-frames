#!/usr/bin/env python3
"""Find a two- or three-color table. Needs the optional OR-Tools package."""

from collections import defaultdict
from itertools import product, combinations
import argparse
import json
from pathlib import Path
import sys
import tempfile

from ortools.sat.python import cp_model

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import small
from core import need


def triples():
    for h in range(4):
        groups = [i for i in range(4) if i != h]
        for x, y in product(range(2), repeat=2):
            for labels in product(range(2), repeat=3):
                yield h, tuple(
                    i * 4 + 2 * a + b for i, a, b in zip(groups, (x, y, x ^ y), labels)
                )


def search(t, seed, limit):
    m = cp_model.CpModel()
    classes = []
    assignments = []
    counts = defaultdict(list)
    by_pair = defaultdict(list)
    by_triple = defaultdict(list)

    for h in range(4):
        here = []
        for mask in range(64):
            count = m.new_int_var(0, 2 * t, "")
            classes.append((h, mask, count))
            here.append(count)
            for T in small.coarse(h, mask):
                counts[h, T].append(count)
        m.add(sum(here) == 2 * t)
    # Anchor one class by a choice of labels.
    m.add(classes[0][2] > 0)

    for d in range(t):
        values = []
        for h, T in triples():
            present = m.new_bool_var("")
            by_triple[h, T].append(present)
            values.append(present)
            assignments.append((d, h, T, present))
            for e in combinations(T, 2):
                by_pair[d, e].append(present)
        if d == 0:
            m.add(values[0] == 1)
    for values in by_pair.values():
        m.add(sum(values) == 1)
    need(len(by_pair) == 96 * t and set(by_triple) == set(counts), "bad model")
    for e, entries in counts.items():
        m.add(sum(entries) == sum(by_triple[e]))

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = seed
    solver.parameters.max_time_in_seconds = limit
    solver.parameters.randomize_search = True
    status = solver.solve(m)
    if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        raise RuntimeError("no table found in this run")
    remaining = defaultdict(list)
    for d, h, T, present in assignments:
        if solver.value(present):
            remaining[h, T].append(d)
    result = [
        [h, mask, [remaining[h, T].pop() for T in small.coarse(h, mask)]]
        for h, mask, count in classes
        for _ in range(solver.value(count))
    ]
    need(not any(remaining.values()), "unassigned color")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("colors", choices=[2, 3], type=int)
    parser.add_argument("--seed", type=int, default=632)
    parser.add_argument("--seconds", type=float, default=30)
    args = parser.parse_args()
    data = json.dumps(search(args.colors, args.seed, args.seconds))
    with tempfile.TemporaryDirectory() as work:
        small.DATA = Path(work)
        (small.DATA / f"color{args.colors}.json").write_text(data)
        small.template(args.colors)
    print(data, end="")
