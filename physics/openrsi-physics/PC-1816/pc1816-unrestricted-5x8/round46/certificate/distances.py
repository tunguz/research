"""Linear certificates from conditional squared distances. See README.md."""
from collections import Counter
import gzip
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "distances.json"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def templates():
    # Only the identifiers of the independently enumerated representatives
    # are read here. No semidefinite multipliers enter the proof.
    with gzip.open(HERE.parent / "repeated" / "cycles.json.gz") as stream:
        keys = sorted(json.load(stream))
    five = [s for s in keys if len(s.split()[0]) == 15]
    six = [s for s in keys if len(s.split()[0]) == 18]
    require(len(five) == 5 and six, "missing cycle templates")
    return five + six[:1]


def layout(line):
    colors, *masks = line.split()
    m = len(colors)
    require(m in (15, 18) and len(masks) == m // 3, "wrong counts")
    A = [[i for i, c in enumerate(colors) if int(c) == k] for k in range(m // 3)]
    B = [[m+i for i in range(m) if int(t) >> i & 1] for t in masks]
    require(all(len(g) == 3 for g in A+B) and
            sorted(i for g in A+B for i in g) == list(range(2*m)), "bad partition")
    zeros = [set() for _ in range(2*m)]
    for i in range(m):
        n = 5 if i < 15 else 3
        for j in (i, i-i%n+(i+1)%n):
            zeros[i].add(m+j)
            zeros[m+j].add(i)
    return m, A, B, zeros


def forms(line):
    """Build homogeneous identities and nonnegative expressions."""
    m, A, B, zeros = layout(line)
    variables, eq, pos = {}, [], []

    def var(i, j, c=-1):
        # (-1,-1) is the unit and (-1,i) a marginal. Opposite labels
        # index joint probabilities. Same-side pairs index distances.
        if i > j:
            i, j = j, i
        if c >= 0:
            if i in zeros[c]:
                return var(j, c)
            if j in zeros[c]:
                return var(i, c)
        if i >= 0 and j in zeros[i]:
            return -1
        return variables.setdefault((i, j, c), len(variables))

    def push(table, *terms):
        row = Counter()
        for k, value in terms:
            if k >= 0:
                row[k] += value
        if any(row.values()):
            table.append({k: v for k, v in row.items() if v})

    unit = var(-1, -1)
    for g in A+B:
        push(eq, (unit, -1), *((var(-1, i), 1) for i in g))
        for c in range(2*m):
            if (c < m) != (g[0] < m):
                push(eq, (var(-1, c), -1), *((var(i, c), 1) for i in g))
    for i in range(m):
        for j in range(m, 2*m):
            push(pos, (var(i, j), 1))

    for own, opposite in ((A, B), (B, A)):
        for g, h in combinations(own, 2):
            for i in g:
                for j in h:
                    d = var(i, j)
                    for y in opposite:
                        push(eq, (d, -1), *((var(i, j, c), 1) for c in y))
                        for c in y:
                            if i not in zeros[c] and j not in zeros[c]:
                                push(pos, (var(i, j, c), 1))
                                push(pos, (var(i, j, c), -1), (var(-1, c), 1))
            for a, b in ((g, h), (h, g)):
                for i in a:
                    push(eq, (unit, -1), (var(-1, i), -1), *((var(i, j), 1) for j in b))
                    for y in opposite:
                        for c in y:
                            if i not in zeros[c]:
                                push(eq, (var(-1, c), -1), (var(i, c), -1),
                                     *((var(i, j, c), 1) for j in b))
    return len(variables), eq, pos


def verify(line, terms):
    n, eq, pos = forms(line)
    rows = eq + pos
    vector = [0]*n
    for index, scale in terms:
        require(type(index) is int and 0 <= index < len(rows), "unknown row")
        require(type(scale) is int and (index < len(eq) or scale >= 0), "bad multiplier")
        for j, value in rows[index].items():
            vector[j] += scale * value
    require(vector[0] < 0 and not any(vector[1:]), "no contradiction")
    return -vector[0]


def replay():
    data = json.loads(ARCHIVE.read_text())
    require(set(data) == set(templates()), "incomplete archive")
    for line, terms in sorted(data.items()):
        multiple = verify(line, terms)
        print(f"PASS {line}   {len(terms)} terms give -{multiple}")


if __name__ == "__main__":
    replay()
