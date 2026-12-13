"""Extend a fixed two-input square to a single table covering both word sets."""

from itertools import combinations, product
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import sys

GROUPS = [tuple(range(k, k + 4)) for k in range(0, 16, 4)]


class Formula:
    def __init__(self):
        self.n = 0
        self.cl = []

    def var(self):
        self.n += 1
        return self.n

    def add(self, *v):
        self.cl.append(v)

    def lex(self, a, b):
        same = self.var()
        self.add(same)
        for i, j in zip(a, b):
            self.add(-same, -i, j)
            old, same = same, self.var()
            self.add(-old, i, j, same)
            self.add(-old, -i, -j, same)


def extension(core):
    t = Formula()
    E = [[t.var() for j in range(16)] for i in range(16)]
    # 1 denotes a zero probability.
    for i, x in enumerate(core):
        for j in range(8):
            t.add(E[i][j] if x >> j & 1 else -E[i][j])
    for a, b in combinations(E, 2):
        for i, j in combinations(range(16), 2):
            t.add(-a[i], -a[j], -b[i], -b[j])
    for M in (E, list(zip(*E))):
        for g in GROUPS[2:]:
            for i, j in zip(g, g[1:]):
                t.lex(M[i], M[j])

        def flat(g):
            if M is E:
                return [z for i in g for z in M[i]]
            return [M[i][j] for j in range(16) for i in g]

        t.lex(flat(GROUPS[2]), flat(GROUPS[3]))
        for row in M:
            for g in GROUPS:
                for sub in combinations(g, 3):
                    t.add(*(-row[i] for i in sub))
            for i in range(16):
                t.add(*(row[:i] + row[i + 1 :]))
        for w in product(*GROUPS):
            flags = [t.var() for _ in GROUPS]
            t.add(*flags)
            for v, g in zip(flags, GROUPS):
                for j in g:
                    t.add(-v, *(M[i][j] for i in w))
    # An empty intersection of compatible replies at one input and a
    # singleton at another cannot give the same complex Gram entry.
    for M in (E, list(zip(*E))):

        def hit(i, j):
            if M is E:
                return (core[i] >> j) & 1
            return (core[j] >> i) & 1

        for i, k in combinations(range(8), 2):
            counts = [sum(hit(i, j) or hit(k, j) for j in g) for g in GROUPS[:2]]
            for g in GROUPS[2:]:
                if 4 in counts:
                    for out in g:
                        for sel in product((i, k), repeat=3):
                            rest = [x for x in g if x != out]
                            t.add(
                                M[i][out],
                                M[k][out],
                                *(-M[a][b] for a, b in zip(sel, rest)),
                            )
                if 3 in counts:
                    for sel in combinations(g, 2):
                        t.add(*(-M[i if x in sel else k][x] for x in g))
    return t


def task(pair):
    tag, core = pair
    assert len(core) == 8
    t = extension(core)
    lines = [f"{tag} {t.n} {len(t.cl)}"]
    lines.extend(" ".join(map(str, c)) + " 0" for c in t.cl)
    out = run(
        [sys.argv[1]], input="\n".join(lines) + "\n", text=True, stdout=-1, check=True
    ).stdout.strip()
    assert out.startswith(f"case {tag} status 0 conflicts ")
    print(out, flush=True)


if __name__ == "__main__":
    assert __debug__
    cases = [list(map(int, s.split())) for s in sys.stdin]
    assert len(cases) == 12
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(task, enumerate(cases)))
    print("PASS no full extension of any residual square")
