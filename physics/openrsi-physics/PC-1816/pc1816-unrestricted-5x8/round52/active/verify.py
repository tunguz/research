#!/usr/bin/env python3
"""Replay the active-list exclusions with Python 3.9+ and a C++17 compiler."""
from itertools import combinations, permutations
import os
from pathlib import Path
import subprocess
import tempfile

# Number of residual inputs with at least two slots, rows, columns.
CASES = ((1, 1, 5), (2, 2, 5), (3, 2, 8), (3, 3, 5), (4, 3, 7), (4, 4, 5))


def key(m, n, triples):
    """Canonical incidence matrix up to triple, row and column permutations."""
    def ordered(sequence):
        items = [sum(1 << i for i, triple in enumerate(sequence) if j in triple)
                 for j in range(m+n)]
        return tuple(sorted(items[:m]) + sorted(items[m:]))
    return min(ordered(ordered_triples) for ordered_triples in permutations(triples))


def patterns(width, m, n):
    choices = list(combinations(range(m+n), 3))
    graphs = [()]
    yield graphs
    for _ in range(width):
        seen = {}
        for graph in graphs:
            for t in choices:
                if any(len(set(t).intersection(s)) > 1 for s in graph):
                    continue
                extended = graph + (t,)
                seen.setdefault(key(m, n, extended), extended)
        graphs = list(seen.values())
        yield graphs


def run(exe, case, only_binary=False):
    lines = []
    counts = []
    for k, graphs in enumerate(patterns(*case)):
        counts.append(len(graphs))
        for triples in graphs:
            lines.append(" ".join(map(str, (*case, k, *sum(triples, ())))))
        if only_binary:
            break
    answer = subprocess.check_output([exe], input="\n".join(lines)+"\n", text=True)
    status, cases, nodes = answer.split()
    expected = "feasible" if only_binary else "excluded"
    if status != expected or int(cases) != len(lines) or int(nodes) <= 0:
        raise ValueError((case, counts, answer))
    print(case, counts, answer.strip())


def main():
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"active")
        src = str(Path(__file__).resolve().with_name("search.cpp"))
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", src, "-o", exe],
                       check=True)
        # All four items on each side must hit the same slot at width one.
        # This catches accidental prohibitions of repeated singleton codes.
        run(exe, (1, 4, 4), only_binary=True)
        for case in CASES:
            run(exe, case)


if __name__ == "__main__":
    main()
