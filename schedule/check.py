#!/usr/bin/env python3
"""Read the printed master tables and card text back from both PDFs.

Requires pdftotext -bbox (Poppler). The verification uses neither the
renderer nor the two table permutations.
"""

import argparse
from collections import Counter
import csv
from itertools import combinations
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent


def need(claim, reason):
    if not claim:
        raise ValueError(reason)


def read_pdf(path):
    xml = subprocess.check_output(["pdftotext", "-bbox", path, "-"])
    content = []
    for page in ET.fromstring(xml).findall(".//{*}page"):
        width, height = (float(page.get(k)) for k in ("width", "height"))
        need(abs(width - 841.89) < 0.1 and abs(height - 595.28) < 0.1, "page shape")
        words = []
        for item in page.findall(".//{*}word"):
            x0, y0, x1, y1 = [
                float(item.get(k)) * 25.4 / 72 for k in ("xMin", "yMin", "xMax", "yMax")
            ]
            need(
                8.7 < x0 < x1 < 288.3 and 8.0 < y0 < y1 < 201, "outside printable area"
            )
            words.append(((x0 + x1) / 2, (y0 + y1) / 2, item.text, x0, x1))
        content.append(words)
    return content


def line(page, y, left=0, right=297, tolerance=1):
    row = sorted(w for w in page if left <= w[0] < right and abs(w[1] - y) < tolerance)
    need(all(a[4] <= b[3] + 0.025 for a, b in zip(row, row[1:])), "overlapping words")
    return [w[2] for w in row]


def original(v):
    fname = "KTS-27-7.csv" if v == 27 else "Four-teams-of-twelve.csv"
    rounds = {}
    with (ROOT / fname).open(newline="", encoding="ascii") as stream:
        read = csv.reader(stream)
        next(read)
        for t, a, b, c in read:
            rounds.setdefault(int(t), []).append(
                tuple(sorted(int(z) + 1 for z in (a, b, c)))
            )
    return Counter(tuple(sorted(row)) for row in rounds.values())


def master(page, v):
    framed = v == 48
    participants = set(range(1, v + 1))
    marked = {x for x in participants if ((x - 1) % 12 < 6 if framed else x <= 7)}
    groups = {p: (p - 1) // 12 for p in participants}
    tables = 12 if framed else 9
    rounds = 24 if framed else 13
    header = ["Round"] + (["Rest"] if framed else [])
    for t in range(1, tables + 1):
        header += ["Table", f"{t:02d}"]
    need(line(page, 41) == header, "master column labels")
    expected = {p: [] for p in participants}
    hits = Counter()
    schedule = []
    inside = 0
    for r in range(rounds):
        top = 45 + (r + 0.5) * (5.75 if framed else 10.4)
        tokens = line(page, top)
        need(tokens.pop(0) == f"{r+1:02d}", "round number")
        if framed:
            need(tokens.pop(0) == "ABCD"[r % 4], "resting team")
        need(
            len(tokens) == tables * 3
            and all(len(w) == 2 and w.isdigit() for w in tokens),
            "master row length",
        )
        people = list(map(int, tokens))
        need(len(set(people)) == len(people), "duplicate person in a round")
        absent = {p for p in participants if framed and groups[p] == r % 4}
        need(set(people) == participants - absent, "coverage in a round")
        for p in absent:
            expected[p].append("R")
        blocks = []
        count = 0
        for t in range(tables):
            block = tuple(sorted(people[3 * t : 3 * t + 3]))
            if framed:
                need(len({groups[p] for p in block}) == 3, "two people on a team")
            marks = len(marked.intersection(block))
            need(marks in ((1, 3) if framed else (0, 1, 3)), "designated pair rule")
            count += int(marks == 3)
            hits.update(combinations(block, 2))
            blocks.append(block)
            for p in block:
                expected[p].append(f"{t+1:02d}")
        if framed:
            need(count == 3, "fully designated tables per round")
        inside += count
        schedule.append(tuple(sorted(blocks)))
    need(
        Counter(schedule) == original(v),
        "schedule differs from the original CSV after relabelling",
    )
    all_pairs = {
        (x, y)
        for x, y in combinations(range(1, v + 1), 2)
        if not framed or groups[x] != groups[y]
    }
    need(hits == Counter(all_pairs), "missing, unexpected or repeated pair")
    need(inside == (72 if framed else 7), "fully designated triples")
    print(
        f"Schedule {v} | {rounds} rounds | {tables*rounds} triples | {len(all_pairs)} pairs | {inside} all-designated triples"
    )
    return expected


def cards(sheets, v):
    framed = v == 48
    across, down = 3, 4 if framed else 3
    target = {}
    for sheet in sheets:
        for i in range(down):
            y = 20 + 180 * i / down
            for j in range(across):
                x = 9 + 93 * j
                title = line(sheet, y + 6.9, x, x + 93)
                p = int(title[1])
                need(
                    title[:2] == ["Participant", f"{p:02d}"] and p not in target,
                    "card identity",
                )
                if framed:
                    need(title[2:4] == ["Team", "ABCD"[(p - 1) // 12]], "card team")
                rows = []
                for b in range(2 if framed else 1):
                    head = y + 16 + 14.2 * b if framed else y + 22
                    upper = line(sheet, head, x, x + 93)
                    lower = line(sheet, head + (5.6 if framed else 8), x, x + 93)
                    labels = [f"{t+12*b:02d}" for t in range(1, 13 if framed else 14)]
                    need(upper == ["Round"] + labels, "card rounds")
                    need(
                        lower[0] == "Table" and len(lower) == len(upper),
                        "card table count",
                    )
                    rows.extend(lower[1:])
                target[p] = rows
    return target


def check(v, folder):
    pages = read_pdf(folder / f"Schedule-{v}.pdf")
    need(len(pages) == (5 if v == 48 else 4), "page count")
    wanted = master(pages[0], v)
    assignments = cards(pages[1:], v)
    need(assignments == wanted, "printed card vs master table")
    fixed = set(range(1, 13 if v == 48 else 2))
    changes = rests = 0
    for p, row in assignments.items():
        active = [int(s) for s in row if s != "R"]
        need(len(active) == (18 if v == 48 else 13), "number of meetings")
        rests += row.count("R")
        if p in fixed:
            need(set(active) == {p}, "fixed table")
        else:
            visits = Counter(active)
            need(
                set(visits) == set(range(1, 13 if v == 48 else 10)),
                "coverage of tables",
            )
            need(set(visits.values()) == {1, 2}, "balanced visits")
            need(
                all(a != b for a, b in zip(active, active[1:] + active[:1])),
                "repeated table on successive visits",
            )
            changes += 1
    print(
        f"  PASS {v} cards | {sum(map(len,assignments.values()))} entries | {rests} rest entries"
    )
    print(
        f"  PASS {len(fixed)} stationary | {changes} visiting all tables once or twice with no consecutive repeat"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", nargs="?", type=Path, default=ROOT)
    args = parser.parse_args()
    for v in (48,):
        check(v, args.folder)
