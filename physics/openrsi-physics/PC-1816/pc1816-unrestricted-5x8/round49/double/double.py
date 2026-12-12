"""Round 49. Two separate Alice hubs and two enlarged ordinary inputs.

See PROOF.md for the reduction. Run directly or use generate_keys(lines, workers)
with the r=2 output of ../alice/verify.generate, then verify_keys(keys, workers).
"""

import argparse
import gzip
import json
import os
import subprocess
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [
    str(HERE.parent),
    str(HERE.parent / "alice"),
    str(HERE.parent / "ordinary"),
    str(HERE.parents[1] / "round44"),
]
from simple import bits, groups, keys, project, red, unpack, wt
from hub import legal, subsets
from augment import shrink
import loss
import consistent

need = keys.need
P, Q = 8192, 16384


def blocked(word, tests):
    return any(not h & ~word for h in tests)


def ordinary_covered(g, j, k):
    # The untouched three inputs already suffice when neither hub is chosen.
    w, a, b, *_ = unpack(g)
    return all(
        blocked(red(t), b)
        for t in product(
            *(row for h, row in enumerate(groups(w, a)) if h not in (j, k))
        )
    )


def read(line):
    g, tail = line.split("|")
    w, a, b, x, E, y, F = unpack(g)
    B = red(b)
    ids, *ext = tail.split(";")
    j, k = map(int, ids.split())
    need(2 <= j < k <= 4 and ordinary_covered(g, j, k), "ordinary coverage")
    rows = []
    for t in ext:
        v, u, *z = map(int, t.split())
        pairs = list(zip(z[::2], z[1::2]))
        # X,Y are marks on b. Additional exact residuals are disjoint from b.
        M, N = [next(h for i, h in pairs if i == r and not h & ~B) for r in (1, 2)]
        e = E + [h for i, h in pairs if i == 1 and h & ~B]
        f = F + [h for i, h in pairs if i == 2 and h & ~B]
        rows.append((v, u, M, e, N, f))
    return g, j, k, rows


def spans(g, j, k, rows):
    """If all three selected answers are G-orthogonal to a hub, some extra is not."""
    w, a, b, x, E, y, F = unpack(g)
    chosen = groups(w, a)
    for r, (p, T) in enumerate(((x, E), (y, F))):
        base = [h & ~p for h in b] + T
        for l, ix in enumerate((j, k)):
            if all(blocked(v, base) for v in chosen[ix]):
                if all(
                    blocked(t[l], [h & ~t[2 + 2 * r] for h in b] + t[3 + 2 * r])
                    for t in rows
                ):
                    return False
    return True


def missing(label, tests):
    for t in product(*groups(label, range(len(label)))):
        chosen = sum(1 << p for p in t)
        if not any(all(z & chosen for z in h) for h in tests):
            yield t


def projected(g, names, vals, added, positions, public):
    """One label per entry of vals. Combine auxiliary tests sharing the same residual."""
    w, a, b, x, E, y, F = unpack(g)
    col = {m: sum(1 << i for i, h in enumerate(vals) if m & h) for m in bits(positions)}
    base = [tuple(col[m] for m in bits(h)) for h in b]
    for z, R in ((P, E), (Q, F)):
        base.extend((z,) + tuple(col[m] for m in bits(h)) for h in R)
    for z, h in sorted(set().union(*added.values())):
        vs = sum(v for v, t in added.items() if (z, h) in t)
        base.append(
            (z, vs)
            + tuple(col[m] if not h & ~public else col[m] & 8191 for m in bits(h))
        )
    for _, g0 in project(g):
        dual = [h for h in g0 if P in h and Q in h]
        yield base, dual


def coarse(g, j, k, rows):
    """On an old-position mask keep only claims valid for all its possible partners."""
    w, a, b, x, E, y, F = unpack(g)
    old = red(a)
    labels = w + "01"
    added = {}
    vals = a + [x, y]
    for side, ix in enumerate((j, k)):
        for v in sorted({row[side] & old for row in rows}):
            vertex = 1 << len(labels)
            labels += str(ix)
            vals.append(v)
            options = []
            for row in rows:
                U = row[side]
                if U & old != v:
                    continue
                claims = set()
                for mark, (p, T) in enumerate(((row[2], row[3]), (row[4], row[5]))):
                    base = [h & ~p for h in b] + T
                    if blocked(U, base):
                        claims.add((P << mark, 0))
                    else:
                        for h in base:
                            if h & U and not (h & ~U) & ~old:
                                claims.add((P << mark, h & ~U))
                options.append(claims)
            added[vertex] = set.intersection(*options)
    for base, dual in projected(g, labels, vals, added, old, red(b + E + F)):
        yield shrink(labels, base + dual)


def compatible_marks(row, a, b, p, q):
    """Now p,q are exact on b. Check singleton contradictions."""
    v, u, m, e, n, f = row
    nz = any(wt(h & ~(p | q)) == 1 for h in b) or any(
        wt(t & r) == 1 for t in e for r in f
    )
    if nz and blocked(p | q, b):
        return False
    for z in ([h & ~p for h in b] + e, [h & ~q for h in b] + f):
        if sum(wt(h) == 1 for h in z) > 1:
            return False
        for m in a + [v, u]:
            if blocked(m, z) and any(wt(h & ~m) == 1 for h in z):
                return False
    return True


def branch(g, j, k, rows):
    w, a, b, x, E, y, F = unpack(g)
    solo = 0
    for t in a:
        solo ^= t
    free = solo & red(b)
    for p in subsets(free):
        if x & ~p or not legal(p, a) or blocked(p, b):
            continue
        for q in subsets(free & ~p):
            if y & ~q or not legal(q, a) or blocked(q, b):
                continue
            keep = []
            for row in rows:
                v, u, m, e, n, f = row
                if (p | q) & (v | u) or m & ~p or n & ~q:
                    continue
                if not compatible_marks(row, a, b, p, q):
                    continue
                keep.append((v, u, p, e, q, f))
            if not keep:
                continue
            s0, s1, _, _ = g.split(":")
            s = (
                s0
                + ":"
                + s1
                + ":"
                + str(p)
                + " "
                + " ".join(map(str, E))
                + ":"
                + str(q)
                + " "
                + " ".join(map(str, F))
            )
            if spans(s, j, k, keep):
                yield s, keep


def claims(row, side, old, b, E, F):
    """Only one varying extra remains. Its partner may anchor residuals."""
    v, u = row[1 - side], row[side]
    flags = set()
    for c, (p, T) in enumerate(((row[2], row[3]), (row[4], row[5]))):
        res = [h & ~p for h in b] + T
        if blocked(v, res):
            flags.add((P << c, 0))
        else:
            for h in res:
                if h & v or h not in E + F and h & ~red(b):
                    h &= ~v
                    need(not h & ~(old | u), "unidentified residual slot")
                    if h & ~old:
                        h = (h & old) | (1 << old.bit_length())
                    flags.add((P << c, h))
    return v & old, tuple(sorted(flags))


def pinned(g, j, k, t, side, w0):
    w, a, b, x, E, y, F = unpack(g)
    old = red(a)
    ext, fix = (j, k) if side == 1 else (k, j)
    p = w0 | ((1 << old.bit_length()) if wt(w0) == 1 else 0)
    keep = [row for row in t if row[side] & old == w0]
    names = w + "01" + str(fix)
    vals = a + [x, y, p]
    options = sorted({claims(row, side, old, b, E, F) for row in keep})
    labels = {}
    for mask, flags in options:
        labels[1 << len(names)] = flags
        names += str(ext)
        vals.append(mask)
    for base, dual in projected(g, names, vals, labels, old | p, old | p):
        extra = []
        for row in missing(names, base + dual):
            # A label with a nonempty old mask can represent only one ray.
            need(
                any(i >= 15 for i in row) and all(i < 16 or vals[i] for i in row),
                "ambiguous private test",
            )
            extra.append(tuple(1 << i for i in row))
        yield shrink(names, base + dual + extra)


def batch(records):
    out = set()
    counts = Counter()
    for g, j, k, t in records:
        w, a, b, x, E, y, F = unpack(g)
        old = red(a)
        weak = list(coarse(g, j, k, t))
        if not any(next(missing(*game), None) for game in weak):
            counts["coarse"] += 1
            out.update(weak)
            continue
        counts["branched"] += 1
        for s, T in branch(g, j, k, t):
            cap = [l for l in (0, 1) if all(r[l] & u[l] & old for r in T for u in T)]
            need(cap, "neither enlarged input has a unique extra answer")
            side = min(cap, key=lambda l: len({v[l] & old for v in T}))
            for w0 in sorted({v[side] & old for v in T}):
                counts["fixed"] += 1
                games = list(pinned(s, j, k, T, side, w0))
                counts["projections"] += len(games)
                out.update(games)
    return out, counts


def canon(item):
    w, h = item
    if len(w) > 24:
        # Avoid a large symmetry search. Just regroup by input, keeping order.
        seq = sorted(range(len(w)), key=w.__getitem__)
        return tuple(w.count(k) for k in sorted(set(w))), tuple(
            sorted(
                tuple(
                    sorted(
                        sum(1 << i for i, u in enumerate(seq) if c >> u & 1) for c in t
                    )
                )
                for t in h
            )
        )
    return keys.canonical(w, h)


def generate_keys(lines, workers):
    with TemporaryDirectory() as folder:
        exe = Path(folder) / "pairs"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                HERE / "pairs.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        proc = subprocess.run(
            [exe],
            input="".join(t.rstrip() + "\n" for t in lines),
            text=True,
            capture_output=True,
            check=True,
        )
    need(
        tuple(map(int, proc.stderr.split())) == (54354251, 4027415, 284670),
        "two-extra cover totals",
    )
    records = []
    raw = 0
    for line in proc.stdout.splitlines():
        g, j, k, t = read(line)
        if t:
            raw += 1
            if spans(g, j, k, t):
                records.append((g, j, k, t))
    need(
        (len(proc.stdout.splitlines()), raw, len(records)) == (27776, 7787, 1606),
        "two-extra span screen",
    )
    games = set()
    totals = Counter()
    with ProcessPoolExecutor(workers) as pool:
        for items, counts in pool.map(
            batch, [records[i : i + 16] for i in range(0, len(records), 16)]
        ):
            totals += counts
            games.update(items)
        result = set(pool.map(canon, games, chunksize=10))
    need(
        totals == dict(coarse=1406, branched=200, fixed=1442, projections=2692),
        "branch totals",
    )
    need((len(games), len(result)) == (1009, 162), "two-extra projections")
    print("Two enlarged ordinary inputs", totals, len(games), len(result), flush=True)
    return result


def check(row):
    key, typ, value, proof = row
    m = keys.mask(key)
    if typ == "consistent":
        need(value is None, "unexpected bound")
        consistent.verify(m["alice"], m["bob"], loss.forbidden(m), proof)
        return None
    need(typ == "conditional", "unknown loss type")
    f = loss.verify_conditional
    bound = f(m["alice"], m["bob"], loss.forbidden(m), proof)
    need(str(bound) == value and bound > 0, "invalid loss bound")
    return bound


def verify_keys(expected, workers):
    with gzip.open(HERE / "loss.json.gz", "rt") as stream:
        rows = [json.loads(t) for t in stream]
    got = {(tuple(a), tuple(map(tuple, g))) for (a, g), *rest in rows}
    need(len(got) == len(rows) and expected == got, "archive mismatch")
    with ProcessPoolExecutor(workers) as pool:
        low = min(v for v in pool.map(check, rows, chunksize=8) if v is not None)
    print(
        "PASS two enlarged ordinary inputs",
        Counter(row[1] for row in rows),
        "least conditional bound",
        low,
        flush=True,
    )


if __name__ == "__main__":
    from alice.verify import generate

    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=4)
    workers = max(1, parser.parse_args().workers)
    lines = next(rows for r, rows in generate(workers) if r == 2)
    verify_keys(generate_keys(lines, workers), workers)
