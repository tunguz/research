"""Reconcile all selections of triples and restore the missing Alice answers."""

import gzip, json, os, sys, subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import reduce
from operator import or_
from itertools import combinations, product
from collections import Counter
from cases import bits, wt, parse, must, completions

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "heavy"))
from keys import canonical, mask

sys.path.insert(0, str(HERE.parents[2] / "round44"))
import loss


def neighbors(A):
    a = sum(A, [])
    q = reduce(or_, a)
    return [(z, sum(1 << i for i, v in enumerate(a) if v & z)) for z in bits(q)]


def signature(A, x):
    l = neighbors(A)
    if not any(z == x for z, _ in l):
        return None
    return canonical(
        "000111222333444",
        [[t for z, t in l if z != x], [next(t for z, t in l if z == x)]],
    )


def trials(A, x, B):
    """Test spare incidences for each possible extra direction individually."""
    a = sum(A, [])
    used = reduce(or_, B)
    private = reduce(or_, (g ^ x for g in B if g & x))
    slots = [z for z, b in neighbors(A) if wt(b) == 1]
    high = 1 << max(v.bit_length() for v in a)
    for i in range(5):
        words = [
            reduce(or_, row)
            for row in product(*(A[:i] + A[i + 1 :]))
            if not any(g & ~reduce(or_, row) == 0 for g in B)
        ]
        for t in range(3):
            for L in combinations(slots, t):
                y = sum(L)
                if t == 2 and any(y & ~v == 0 for v in a):
                    continue
                if wt(y & private) > 1:
                    continue
                y |= [3, 1, 0][t] * high

                def possible(u):
                    if any(g & ~(u | y) == 0 for g in B):
                        return True
                    if len(B) >= 8:
                        return False
                    if (
                        (u | y) & x
                        and wt((u | y) & ~used) >= 2
                        and any((v & u & ~used) and not v & private for v in a + [y])
                    ):
                        return True
                    return wt((u | y) & ~used) >= 3

                if all(map(possible, words)):
                    yield i, y


def extend(A, extras):
    """Enumerate simultaneous extra outcomes, allowing shared new neighbours."""
    a = sum(A, [])
    mask = reduce(or_, a)

    def rec(i, rows, prev, ghost):
        if i == len(extras):
            if prev:
                yield rows
            return
        yield from rec(i + 1, rows, prev, ghost)
        g, y = extras[i]
        if y & prev & mask:
            return
        choices = [(y, ghost)]
        if y & ~mask:
            must(y & mask, "need one old incidence")
            choices = [((y & mask) | (1 << ghost), ghost + 1)]
            for l in range(mask.bit_length(), ghost):
                choices.append(((y & mask) | (1 << l), ghost))
        for new, high in choices:
            resp = rows[:]
            resp[g] = rows[g] + [new]
            yield from rec(i + 1, resp, prev | new, high)

    yield from rec(0, A, 0, mask.bit_length())


def cover(A, B, x):
    """Include whole omitted Bob inputs until every enlarged word is blocked."""
    saved = reduce(or_, B)
    W = {reduce(or_, row) for row in product(*A)}
    left = {p & (~saved | x) for p in W if not any(b & ~p == 0 for b in B)}

    def rec(words, g):
        if not words:
            yield g
            return
        target = min(words, key=lambda p: (wt(p), p))
        if wt(target) < 3 or len(g) == 8:
            return
        t = target
        while t:
            if wt(t) >= 3:
                new = {p & (~t | x) for p in words if t & ~p}
                if not any(wt(z) < 3 for z in new):
                    yield from rec(new, g + [t])
            t = (t - 1) & target

    yield from rec(left, B)


def regenerate(data):
    keys = {signature(A, x) for A, x, B in data}
    must(len(data) == 576 and len(keys) == 128, "projection signatures")
    counts = Counter()
    out = set()
    for A, x, B in data:
        extras = []
        for i, y in trials(A, x, B):
            counts["trials"] += 1
            for j in range(3):
                V = [row[:] for row in A]
                V[i][j] = y
                if signature(V, x) not in keys:
                    break
            else:
                extras.append((i, y))
        if not extras:
            continue
        counts["templates"] += 1
        counts["answers"] += len(extras)
        for rows in extend(A, extras):
            counts["expanded"] += 1
            for full in completions(A, x, B):
                for g in cover(rows, full, x):
                    counts["leaves"] += 1
                    w = "".join(str(i) * len(row) for i, row in enumerate(rows))
                    cols = dict(neighbors(rows))
                    out.add(canonical(w, [tuple(cols[c] for c in bits(h)) for h in g]))
    print("PASS selection consistency", dict(counts), "keys", len(out), flush=True)
    must(
        [counts[k] for k in ("trials", "templates", "answers", "expanded")]
        == [1405, 30, 147, 411],
        "extra selections",
    )
    return out


def run():
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "lift"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                HERE / "whole.cpp",
                "-o",
                binary,
            ],
            check=True,
        )
        raw = subprocess.check_output(
            [binary, "lift"], input=(HERE / "one.txt").read_bytes()
        )
    keys = regenerate([parse(s) for s in raw.decode().splitlines()])
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(json.dumps(sorted(keys)))
    checks = json.loads(gzip.decompress((HERE / "extend.json.gz").read_bytes()))
    have = {(tuple(a), tuple(map(tuple, g))) for (a, g), *rest in checks}
    must(have == keys and len(checks) == len(keys), "extended cases")
    floors = []
    for k, typ, value, p in checks:
        m = mask(k)
        method = {"joint": loss.verify, "conditional": loss.verify_conditional}[typ]
        bound = method(m["alice"], m["bob"], loss.forbidden(m), p)
        must(str(bound) == value and bound > 0, "loss")
        floors.append(bound)
    print(
        "PASS extra Alice outcomes",
        Counter(r[1] for r in checks),
        "minimum",
        min(floors),
    )


if __name__ == "__main__":
    run()
