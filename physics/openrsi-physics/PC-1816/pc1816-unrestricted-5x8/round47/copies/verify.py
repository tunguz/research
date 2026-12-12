#!/usr/bin/env python3
"""Check the 4-input one-repeated-direction theorem. Python 3.9+ and C++17."""
from collections import Counter
from functools import reduce
from itertools import product
from operator import or_
import os
from pathlib import Path
import subprocess
import tempfile


def must(claim, reason):
    if not claim:
        raise ValueError(reason)


def positions(mask):
    return {i for i in range(mask.bit_length()) if mask >> i & 1}


def check(line, r):
    components, colors, shared, *groups = line.split()
    parts = list(map(int, components[:-1].split(",")))
    shared = int(shared)
    bob = [positions(int(g)) for g in groups]
    must(1 <= len(bob) <= 11 and all(len(g) == 3 for g in bob), "Bob sizes")
    must(parts[0] >= 5 and parts[0] % 3 == 2, "marked cycle")
    must(sum(l > 0 and l % 3 == 2 for l in parts) >= (2 if r else 1), "cycle count")
    must(len(colors) == sum(map(abs, parts)) == 12 - bool(r), "Alice size")
    must(colors.count("x") == bool(r), "Alice copy count")
    must(len(positions(shared)) == (0 if r else 1), "Bob copy bit")
    adj = []
    h = 0
    for length in parts:
        n = abs(length)
        must(length < 0 or n >= 3, "path or cycle")
        for j in range(n):
            adj.append({h + j, h + (j+1 if length < 0 else (j+1) % n)})
        h += n + (length < 0)

    alice = [[z for c, z in zip(colors, adj) if c == str(i) or (i < r and c == "x")]
             for i in range(4)]
    must(all(len(g) == 3 for g in alice), "Alice triples")
    used = Counter(q for g in bob for q in g)
    must(all(0 <= q < h and (c == 1 or q in positions(shared))
             for q, c in used.items()), "forbidden repetition")
    for word in product(*alice):
        blocked = reduce(or_, word)
        must(any(g <= blocked for g in bob), "uncovered word")

    if r:
        # A copied Alice direction. An actual Bob slot sees two private rays.
        private = [a for c, a in zip(colors, adj) if c in "01"]
        must(len(private) == 4, "Alice private count")
        must(any(sum(q in a for a in private) >= 2 for q in used),
             "could not exclude Alice-copy leaf")
        return 2
    common = positions(shared)
    repeated = [g for g in bob if common <= g]
    must(len(repeated) >= 2, "leaf without both copies")
    private = set().union(*repeated) - common
    must(any(len(a & private) >= 2 for a in adj), "could not exclude Bob-copy leaf")
    return len(repeated)


def replay():
    root = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/"classify"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        root/"enumerate.cpp", "-o", exe], check=True)
        for r, expected in ((2, {2: 12}), (0, {2: 84, 3: 900, 4: 542, 5: 48})):
            out = subprocess.run([exe, str(r)], text=True, capture_output=True, check=True)
            counts = Counter(check(line, r) for line in out.stdout.splitlines())
            must(dict(counts) == expected, "unexpected multiplicity counts "+str(counts))
            print("PASS", out.stderr.strip(), dict(sorted(counts.items())))


if __name__ == "__main__":
    replay()
