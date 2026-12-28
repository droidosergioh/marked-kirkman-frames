#!/usr/bin/env python3
"""Build a facilitator sheet and printable table cards from each checked CSV."""

from pathlib import Path
import csv
import json
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = {27: "KTS-27-7.csv", 48: "Four-teams-of-twelve.csv"}
PREAMBLE = r"""
\documentclass[10pt]{article}
\usepackage[landscape,a4paper,margin=10mm]{geometry}
\usepackage[T1]{fontenc}
\usepackage{helvet,xcolor,eso-pic}
\renewcommand{\familydefault}{\sfdefault}
\definecolor{ink}{HTML}{12344B}
\definecolor{text}{HTML}{142C3B}
\definecolor{mute}{HTML}{405965}
\definecolor{accent}{HTML}{02685F}
\definecolor{pale}{HTML}{E4F3EF}
\definecolor{stripe}{HTML}{F0F5F7}
\definecolor{rule}{HTML}{B5C6CC}
\definecolor{cut}{HTML}{768C95}
\pagestyle{empty}
\setlength{\parindent}{0pt}
\pdfinfoomitdate=1
\pdftrailerid{}
\begin{document}
"""


def team(i):
    return "ABCD"[(i - 1) // 12]


def starred(v, p):
    return p <= 7 if v == 27 else (p - 1) % 12 < 6


def read(v):
    plan = [[] for _ in range(13 if v == 27 else 24)]
    with (ROOT / SOURCES[v]).open(encoding="ascii", newline="") as f:
        rows = csv.reader(f)
        expected = "round" if v == 27 else "class"
        if next(rows) != [expected, "x", "y", "z"]:
            raise ValueError("CSV header")
        for r, a, b, c in rows:
            plan[int(r)].append((int(a) + 1, int(b) + 1, int(c) + 1))
    perm = json.loads((ROOT / f"plan-{v}.json").read_text(encoding="ascii"))
    order = perm["order"]
    arrange = perm["tables"]
    if sorted(order) != list(range(len(plan))) or len(arrange) != len(plan):
        raise ValueError("round assignment")
    tables = list(range(9 if v == 27 else 12))
    if any(sorted(row) != tables for row in arrange):
        raise ValueError("table assignment")
    return [[plan[r][j] for j in indices] for r, indices in zip(order, arrange)]


def page(items):
    return (
        r"\AddToShipoutPictureFG*{\AtPageUpperLeft{\setlength{\unitlength}{1mm}"
        + "\n"
        + "\n".join(items)
        + "\n"
        + r"}}\null\clearpage"
        + "\n"
    )


def label(x, y, text, points=10, col="text", bold=False, side="l"):
    fmt = rf"\color{{{col}}}\fontsize{{{points}}}{{{points}}}\selectfont"
    if bold:
        fmt += r"\bfseries"
    return rf"\put({x:.4f},{-y:.4f}){{\makebox(0,0)[{side}]{{{fmt} {text}}}}}"


def rect(x, y, w, h, col):
    return (
        rf"\put({x:.4f},{-y-h:.4f})"
        rf"{{\color{{{col}}}\rule{{{w:.4f}mm}}{{{h:.4f}mm}}}}"
    )


def master(v, plan):
    four = v == 48
    pages = 5 if four else 4
    n = 12 if four else 9
    info = (
        "24 rounds / 12 tables / 864 pairs"
        if four
        else "13 rounds / 9 tables / 351 pairs"
    )
    intro = (
        r"Use four teams of twelve. Number team A 01--12, B 13--24, C 25--36 and D 37--48. Designate the first six people on each team."
        if four
        else r"Number participants 01--27. Give numbers 01--07 to the designated group. Set out nine tables with three seats each."
    )
    rule = (
        r"Teams rest in rotation. Each person meets all 36 people on the other teams once. Bold triples contain three designated people."
        if four
        else r"Every pair meets once. Whenever two designated participants meet, the third is also designated. These triples appear in bold."
    )
    a = [
        rect(9, 8, 1.3, 9, "accent"),
        label(13.5, 12.7, f"Table plan for {v} participants", 20, "ink", True),
        label(288, 12.8, info, 11, "accent", True, "r"),
        label(9, 24.3, intro, 10.8),
        label(9, 30.4, rule, 10.8),
    ]
    left = 42 if four else 28
    width = (288 - left) / n
    step = 5.75 if four else 10.4
    start = 45
    a.append(rect(9, 37, 279, 8, "ink"))
    a.append(label(17.5, 41, "Round", 9.1, "white", True, "c"))
    if four:
        a.append(label(33.8, 41, "Rest", 9.1, "white", True, "c"))
    for j in range(n):
        a.append(
            label(
                left + (j + 0.5) * width,
                41,
                f"Table {j+1:02d}",
                9.2 if four else 10,
                "white",
                True,
                "c",
            )
        )
    for i, blocks in enumerate(plan):
        y = start + step * i
        if i % 2:
            a.append(rect(9, y, 279, step, "stripe"))
        a.append(rect(9, y, left - 9, step, "pale"))
        if i > 0 and i % (4 if four else 13) == 0:
            a.append(rect(9, y, 279, 0.3, "cut"))
        mid = y + step / 2
        a.append(label(17.5, mid, f"{i+1:02d}", 9.8 if four else 11, "ink", True, "c"))
        if four:
            a.append(label(33.8, mid, "ABCD"[i % 4], 9.6, "accent", True, "c"))
        for j, block in enumerate(blocks):
            inside = all(starred(v, p) for p in block)
            for k, p in enumerate(block):
                x = left + (j + 0.5) * width + (k - 1) * (5.65 if four else 7.3)
                a.append(
                    label(
                        x,
                        mid,
                        f"{p:02d}",
                        9.65 if four else 11.6,
                        "accent" if inside else "text",
                        inside,
                        "c",
                    )
                )
    bottom = start + len(plan) * step
    for j in range(n):
        a.append(rect(left + j * width, start, 0.14, bottom - start, "rule"))
    if four:
        a.append(rect(25.7, start, 0.12, bottom - start, "rule"))
    a.append(rect(9, bottom, 279, 0.25, "ink"))
    a.append(
        label(
            9,
            190.4,
            (
                "Team A keeps the same tables. Each other participant visits every table once or twice."
                if four
                else "Participant 01 stays at Table 01. Each other participant visits every table once or twice."
            ),
            10,
            "ink",
            True,
        )
    )
    a.append(
        label(
            9,
            196.6,
            rf"Label the tables 01--{n:02d}. Give each person their numbered card from pages 2--{pages}. Announce the rounds in order.",
            9.9,
        )
    )
    a.append(label(288, 196.6, f"Facilitator / 1 of {pages}", 9.4, "mute", False, "r"))
    return page(a)


def card(x, y, v, p, locations):
    a = []
    four = v == 48
    tint = "accent" if four else "ink"
    a.append(rect(x + 4, y + 3.4, 1, 6.6, tint))
    a.append(label(x + 7.5, y + 6.9, f"Participant {p:02d}", 13.3, "ink", True))
    detail = rf"Team {team(p)} / R = rest" if four else "13 rounds / 9 tables"
    a.append(label(x + 89, y + 6.9, detail, 8.5, "mute", False, "r"))
    for block in (range(2) if four else range(1)):
        n = 12 if four else 13
        top = y + 13.2 + 14.2 * block if four else y + 18.0
        h = 5.6 if four else 8.0
        a.append(rect(x + 4, top + h, 85, h, "pale" if four else "stripe"))
        a.append(label(x + 4.8, top + h * 0.5, "Round", 8, "mute", False))
        a.append(label(x + 4.8, top + h * 1.5, "Table", 8.6, tint, True))
        for j in range(n):
            pos = n * block + j
            u = x + 16.5 + (j + 0.5) * 72 / n
            a.append(label(u, top + h * 0.5, f"{pos+1:02d}", 8.2, "mute", False, "c"))
            a.append(label(u, top + h * 1.5, locations[pos], 9.4, tint, True, "c"))
    if not four:
        a.append(
            label(x + 4.8, y + 42, "Read down from the round to find your table.", 9.3)
        )
        a.append(label(x + 4.8, y + 50.5, "Name", 8.2, "mute", False))
        a.append(rect(x + 16.5, y + 52.1, 72, 0.14, "cut"))
    return a


def cards(v, plan):
    four = v == 48
    nr = 4 if four else 3
    capacity = 3 * nr
    height = 180 / nr
    lookup = [
        {p: f"{j:02d}" for j, row in enumerate(blocks, 1) for p in row}
        for blocks in plan
    ]
    sheets = []
    for base in range(0, v, capacity):
        elements = [
            label(
                9, 11.8, f"Cards {base+1:02d}--{base+capacity:02d}", 12.5, "ink", True
            ),
            label(
                45,
                11.8,
                "Print one-sided. Cut along the lines. Read down from the round to find the table.",
                9.4,
                "mute",
            ),
            label(
                288,
                11.8,
                f"{v} participants / {base//capacity+2} of {v//capacity+1}",
                9.4,
                "ink",
                True,
                "r",
            ),
        ]
        for i in range(4):
            elements.append(rect(9 + 93 * i, 20, 0.17, 180, "cut"))
        for i in range(nr + 1):
            elements.append(rect(9, 20 + i * height, 279, 0.17, "cut"))
        for j in range(capacity):
            p = base + j + 1
            rounds = [row.get(p, "R") for row in lookup]
            elements += card(9 + (j % 3) * 93, 20 + (j // 3) * height, v, p, rounds)
        sheets.append(page(elements))
    return "".join(sheets)


def make(v, destination):
    target = destination / f"Schedule-{v}.pdf"
    plan = read(v)
    src = PREAMBLE + rf"\pdfinfo{{/Title (Table plan for {v} participants)}}" + "\n"
    src += master(v, plan) + cards(v, plan) + r"\end{document}" + "\n"
    with tempfile.TemporaryDirectory() as w:
        tmp = Path(w)
        (tmp / "plan.tex").write_text(src, encoding="ascii")
        q = subprocess.run(
            [
                "pdflatex",
                "-halt-on-error",
                "-no-shell-escape",
                "-interaction=nonstopmode",
                "plan.tex",
            ],
            cwd=tmp,
            env=dict(os.environ, SOURCE_DATE_EPOCH="1798377600"),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        log = q.stdout.decode("utf8", errors="replace")
        if q.returncode or any(
            w in log for w in ("Overfull", "Underfull", "Warning:", "Missing character")
        ):
            raise RuntimeError(log[-2200:])
        contents = (tmp / "plan.pdf").read_bytes()
    target.write_bytes(contents)
    print("Built", target.name, len(contents), "bytes")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new output directory")
    args = parser.parse_args()
    args.destination.mkdir(parents=True, exist_ok=False)
    for value in (48,):
        make(value, args.destination)
