#!/usr/bin/env python3
"""Regenerate the short induction basis certificates for Lean from the schedules."""

from pathlib import Path
import core as check
from build import build

ROOT = Path(__file__).resolve().parent


def pack(col):
    check.need(all(0 <= v < 1024 for v in col), "invalid index")
    return hex(sum(v << (10 * i) for i, v in enumerate(col)))


def explicit(g, n, rounds):
    def relabel(v):
        i, x = divmod(v, 2 * g)
        return 2 * (g * i + x % g) + x // g

    def byte(col):
        check.need(all(0 <= v < 256 for v in col), "invalid index")
        return hex(sum(v << (8 * i) for i, v in enumerate(col)))

    check.test_schedule(rounds, g, n)
    flat = [(c, *map(relabel, t)) for c, blocks in enumerate(rounds) for t in blocks]
    fields = [byte(column) for column in zip(*flat)]
    label = f"{g}_{n}"
    L = "J" if g == 3 else "D6"
    return [
        f"def table{label} : Table.Data :=",
        "  ⟨" + ",\n   ".join(fields) + "⟩",
        "",
        f"theorem tab{label} : Table.good {n} {g} {len(flat)} table{label} := by decide +kernel",
        "",
        f"theorem frame{label} : F{g} {n} := by",
        f"  let d := Table.toPlan tab{label} (by decide)",
        f"  exact ⟨d.reindex (Equiv.refl _) (Fintype.equivOfCardEq (β := {L})",
        "    (by simp [" + ("D6," if g == 6 else "") + "J,ZMod.card]))⟩",
        "",
    ]


def bases():
    lines = [
        "import Frames.Multiples",
        "import Frames.Tabulation",
        "",
        "/-! Small frames for the induction. The companion data reproduce each packed column. -/",
        "namespace Frames.Basis",
        "open Cyclic",
        "",
        "set_option maxRecDepth 18000",
        "set_option maxHeartbeats 6000000",
        "",
    ]
    lines += explicit(3, 5, build(3, 5))
    for n in (4, 5, 6):
        lines += explicit(6, n, build(6, n))
    for n in (9, 11, 15, 23, 27):
        pairs, triples = check.read_starter(3, n)
        fields = [pack(t) for t in [*zip(*pairs), *zip(*triples)]]
        lines += [
            f"def data{n} : Columns :=",
            "  ⟨" + ",\n   ".join(fields) + "⟩",
            "",
            f"theorem good{n} : good {(n-1)//2} data{n} := by decide +kernel",
            "",
            f"theorem frame3_{n} : F3 {n} := certifyFrame good{n}",
            "",
        ]
    lines += [
        "theorem largerGroups (m : ℕ) (lo : 4 ≤ m) (hi : m ≤ 6) : F6 m := by",
        "  interval_cases m",
        "  · exact frame6_4",
        "  · exact frame6_5",
        "  · exact frame6_6",
        "",
        "end Frames.Basis",
        "",
    ]
    return "\n".join(lines)


if __name__ == "__main__":
    print(bases(), end="")
