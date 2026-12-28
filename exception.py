#!/usr/bin/env python3
"""Exhaust (g,n)=(2,4), independently of the binary proof and the templates.

Each active group has two marked and two unmarked points. An unmarked
point sees six marked partners in six classes, at most one per block.
Thus the four blocks of a class have status patterns 000, 011, 101, 110
where zero means marked. In each active group and status the two available
points can be assigned in two orders, independently. Generate all 2^6
choices for each hole. Use a bit per unordered pair to test compatibility.
"""

from itertools import combinations, product


def possibilities(hole):
    groups = [i for i in range(4) if i != hole]
    patterns = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    choices = []
    for order in product((0, 1), repeat=6):
        label = list(order)
        cover = 0
        for pattern in patterns:
            triple = []
            for j, b in enumerate(pattern):
                k = 2 * j + b
                triple.append(4 * groups[j] + 2 * b + label[k])
                label[k] ^= 1
            for x, y in combinations(triple, 2):
                cover |= 1 << (x * 16 + y)
        if cover.bit_count() != 12:
            raise ValueError("malformed partial class")
        choices.append(cover)
    if len(set(choices)) != 64:
        raise ValueError("wrong number of partial classes")
    return choices


def check():
    # For each hole form all unordered pairs of compatible classes.
    # Swapping the two labels of each status in each active group lets
    # us fix one of the classes for hole 0 to the first possibility.
    options = []
    for h in range(4):
        rows = possibilities(h)
        pairs = [(rows[0], b) for b in rows[1:]] if h == 0 else combinations(rows, 2)
        options.append([a | b for a, b in pairs if not a & b])
    counts = [0] * 5

    def visit(h, used):
        counts[h] += 1
        if h < 4:
            for a in options[h]:
                if not a & used:
                    visit(h + 1, a | used)

    visit(0, 0)
    if counts[4] != 0:
        raise ValueError("found completion")
    print("Compatible pairs of classes by hole, first class fixed:", *map(len, options))
    print("Partial schedules after 0,1,2,3,4 holes:", *counts)
    print("PASS  no (2;4)^4 frame")


if __name__ == "__main__":
    check()
