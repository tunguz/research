"""Reconstruct the 4x4 obstruction CNF and replay the archived RUP proof."""

from itertools import product, combinations
from pathlib import Path
import shutil
import lzma
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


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

    E = [[new() for _ in slots] for _ in slots]  # True for positive probability
    T = list(zip(*E))

    def order(u, v):
        """Require u <= v in lex order. Force t as long as prefixes agree."""
        t = 0
        for a, b in zip(u, v):
            guard = [-t] if t else []
            add(*guard, -a, b)
            t = new()
            add(*guard, a, b, t)
            add(*guard, -a, -b, t)

    sides = []
    for M in (E, T):
        # Compare in the original E row-major order, including when
        # swapping two entire Bob inputs.
        for g in groups:
            for i, j in zip(g, g[1:]):
                order(M[i], M[j])

        def sequence(g):
            if M is E:
                return [v for i in g for v in M[i]]
            return [v for row in zip(*(M[i] for i in g)) for v in row]

        for g, h in zip(groups, groups[1:]):
            if h.start == (3 if M is E else 6):
                continue  # keep special and ordinary groups separate
            order(sequence(g), sequence(h))

        aliases = {}
        for i, row in enumerate(M):
            for j in range(i // 3 * 3):
                same = new()
                aliases[j, i] = same
                for u, v in zip(row, M[j]):
                    add(-same, -u, v)
                    add(-same, u, -v)
            for g in groups:
                block = [row[j] for j in g]
                add(*block)  # each triple spans
                x, y = (i // 3, g.start // 3) if M is E else (g.start // 3, i // 3)
                if x == 0 and y < 2:
                    continue
                for a, b in combinations(block, 2):
                    add(a, b)
        sides.append(aliases)

    left, right = sides
    for i, h in combinations(slots, 2):
        for j, t in combinations(slots, 2):
            # A zero rectangle needs parallel rays on at least one side.
            u = [left[i, h]] if (i, h) in left else []
            v = [right[j, t]] if (j, t) in right else []
            add(E[i][j], E[i][t], E[h][j], E[h][t], *u, *v)
    for M in (E, T):
        for word in product(*groups):
            killers = [new() for _ in groups]
            add(*killers)
            for hit, g in zip(killers, groups):
                for j in g:
                    add(-hit, *(-M[i][j] for i in word))
    return count, cnf


def replay():
    n, cnf = instance()
    print("4x4", n, "variables,", len(cnf), "clauses", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "rup"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", str(HERE / "rup.cpp"), "-o", str(binary)],
            check=True,
        )
        with tempfile.TemporaryFile("w+b") as stream:
            stream.write(f"{n} {len(cnf)}\n".encode())
            for clause in cnf:
                stream.write((" ".join(map(str, clause)) + "\n").encode())
            with lzma.open(HERE / "four.rup.xz", "rb") as proof:
                shutil.copyfileobj(proof, stream)
            stream.seek(0)
            subprocess.run([str(binary)], stdin=stream, check=True)


if __name__ == "__main__":
    replay()
