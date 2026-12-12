"""Replay an exact separation bound and a 4x4 RUP proof on rounded tables."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import lzma
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def bounds():
    # Scale the amplitude operator so both Gram matrices are within e of I.
    e = F(1, 10000)
    s, delta = F(1, 100), F(1011, 100000)
    assert s**2 == e
    # Round 51 pair lemma at a slightly smaller minimum g.
    g, a, b = F(333, 1000), F(27, 200), F(15, 14)
    assert (1 - e) / (3 * (1 + e)) >= g
    k = a * (b - 1) / (b - a)
    assert k == F(9, 874) and k / a + (1 - k) / b == 1
    z = g / (1 - g)
    p, q, r = 4 * (1 - a), -2 * a * b, (2 - b)**2 / 2 - b**2
    assert p * z**2 + q * z + r > 0 and 2 * p * z + q > 0 and p > 0
    c = F(9797, 10000)
    assert (1 - e) / (1 + e) * (1 - ((1 - k) / (1 + k))**2) > 1 - c**2

    # Block rounding. A single row or column has at most two genuine zeros.
    assert 0 < 2 * e < s < delta and (1 - e) / 2 > F(1, 4)
    # The two-disjoint-zero case, using sqrt(1+e) <= 1+e.
    assert (e + (1 + e) * s)**2 < delta**2 * (1 - 2 * e)
    # Disjoint 3-zero case: a row with a negligible entry has a large other one.
    assert 1 - e - (2 * e)**2 > F(1, 4)
    # A rounded zero rectangle contradicts the lower bound on the 2x2 norm.
    assert 4 * delta**2 < (1 - c)**2 * (1 - e)
    print("PASS: spectral and rounding bounds", flush=True)


def instance():
    groups = [range(3 * i, 3 * i + 3) for i in range(4)]
    slots = range(12)
    cnf = []
    count = 0

    def new():
        nonlocal count
        count += 1
        return count

    def add(*clause):
        cnf.append(list(clause))

    # E is true for an allowed position after rounding. S marks a match.
    E = [[new() for _ in slots] for _ in slots]
    S = [[new() for _ in slots] for _ in slots]
    for M in (S, list(zip(*S))):
        for row in M:
            for x, y in combinations(row, 2):
                add(-x, -y)

    for g, h in product(groups, repeat=2):
        block = list(product(g, h))
        for i, j in block:
            add(-S[i][j], E[i][j])
            for t in g:
                if t != i:
                    add(-S[i][j], -E[t][j])
            for t in h:
                if t != j:
                    add(-S[i][j], -E[i][t])
        for (i, j), (u, v) in combinations(block, 2):
            if i == u:
                t = next(t for t in h if t not in (j, v))
                add(E[i][j], E[u][v], S[i][t])
            elif j == v:
                t = next(t for t in g if t not in (i, u))
                add(E[i][j], E[u][v], S[t][j])
            else:
                add(E[i][j], E[u][v], S[i][v], S[u][j])

    for i, u in combinations(slots, 2):
        for j, v in combinations(slots, 2):
            add(E[i][j], E[i][v], E[u][j], E[u][v])

    def order(u, v):
        """Lexicographic u <= v, guarding each step by prefix equality."""
        guard = []
        for x, y in zip(u, v):
            add(*guard, -x, y)
            p = new()
            add(*guard, x, y, p)
            add(*guard, -x, -y, p)
            guard = [-p]

    for M in (E, list(zip(*E))):
        for g in groups:
            for i, j in zip(g, g[1:]):
                order(M[i], M[j])

        def sequence(g):
            if M is E:
                return [v for i in g for v in M[i]]
            return [v for row in zip(*(M[i] for i in g)) for v in row]

        for g, h in zip(groups, groups[1:]):
            order(sequence(g), sequence(h))

        for word in product(*groups):
            killers = [new() for _ in groups]
            add(*killers)
            for hit, g in zip(killers, groups):
                for j in g:
                    add(-hit, *(-M[i][j] for i in word))
    return count, cnf


def replay():
    if not __debug__:
        raise SystemExit("Enable assertions for the spectral checks")
    bounds()
    n, cnf = instance()
    print("4x4 rounded", n, "variables,", len(cnf), "clauses", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "rup"
        src = HERE.parents[1] / "round51" / "frames" / "rup.cpp"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", str(src), "-o", str(binary)],
            check=True,
        )
        with tempfile.TemporaryFile("w+b") as stream:
            stream.write(f"{n} {len(cnf)}\n".encode())
            for clause in cnf:
                stream.write((" ".join(map(str, clause)) + "\n").encode())
            with lzma.open(HERE / "near.rup.xz", "rb") as proof:
                shutil.copyfileobj(proof, stream)
            stream.seek(0)
            subprocess.run([str(binary)], stdin=stream, check=True)


if __name__ == "__main__":
    replay()
