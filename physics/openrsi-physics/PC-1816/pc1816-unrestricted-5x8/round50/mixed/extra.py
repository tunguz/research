"""Auxiliary tests for joint choices of additional Alice answers."""

from cases import *


def once(x):
    return bin(x).count("1")


def misses(r, b):
    for word in product(*(range(len(t)) for t in r)):
        h = 0
        for l, j in zip(r, word):
            h |= l[j]
        if not any(not t & ~h for t in b):
            yield word, h


def residual(line, m):
    kind, rows, b, y = unpack(line, m)
    sy = sum(once(t) == 3 and bool(t & y) for t in b)
    tests = set()
    if kind == 1:
        # All still missing words have no unspent incidence. At least
        # one of the indicated extra labels must be empty.
        avoid = []
        for w, h in misses(rows, b):
            need(
                all(once(t[j]) == 2 for t, j in zip(rows, w)), "incomplete passive word"
            )
            avoid.append({(i, j) for i, j in enumerate(w) if j >= 3})
        labels = [(i, j) for i, t in enumerate(rows) for j in range(3, len(t))]
        need(len(labels) <= 8, "large simultaneous residual")
        possible = []
        for mask in range((1 << len(labels)) - 1, -1, -1):
            s = {labels[j] for j in slots(mask)}
            if any(t <= s for t in avoid) or any(s <= t for t in possible):
                continue
            possible.append(s)
            r = sub(
                [
                    tuple(u for j, u in enumerate(t) if j < 3 or (i, j) in s)
                    for i, t in enumerate(rows)
                ]
            )
            need(not list(misses(r, b)), "uncertified passive choices")
            tests.add(canonical(*raw(r, b)))
        return tests
    need(kind == 2, "unexpected residual")
    need(str(1 << 30) not in line.split(), "unexpected extra X in active residual")
    extra = set()
    for w, h in misses(rows, b):
        new = [(i, j) for i, j in enumerate(w) if j >= 3]
        if len(new) != 1:
            continue
        users = [
            (i, j)
            for i, j in enumerate(w)
            if j < 3 and once(rows[i][j]) < 2 and not (i > m and j == 0 and w[m] == 0)
        ]
        need(len(users) == 1, "multiple active old rows")
        i, j = users[0]
        need(once(rows[i][j]) == 1, "old row with two spare incidences")
        if h & y:
            need(sy >= 1, "no private pair on Bob")
        extra.add(((i, j), new[0], bool(h & y)))
    out = [list(t) for t in rows]
    v = 1 << max(b).bit_length()
    for (i, j), (a, c), marked in sorted(extra):
        out[i][j] |= v
        out[a][c] |= 2 * v
        if marked:
            for t in out:
                for k, p in enumerate(t):
                    if p & y:
                        t[k] |= 4 * v
        b.append((7 if marked else 3) * v)
        v <<= 3
    r = sub(out)
    need(not list(misses(r, b)), "uncovered simultaneous extras")
    tests.add(canonical(*raw(r, b)))
    return tests


if __name__ == "__main__":
    result = set()
    for l in open(sys.argv[1]):
        result.update(residual(l, 3))
    print(len(result))
    json.dump(sorted(result), open(sys.argv[2], "w"))
