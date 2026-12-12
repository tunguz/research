#!/usr/bin/env python3
"""Exact cycle-colouring and quantum-loss replay. Python >=3.9 and C++17."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "round44"))
import loss


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def bracelet(w):
    return min(t[i:] + t[:i] for t in (w, w[::-1]) for i in range(len(w)))


def generate(m):
    """Three labelled five-cycles up to dihedral symmetry and global colour permutations."""

    @lru_cache(None)
    def words(c):
        return [
            w
            for w in product(*([i for i, v in enumerate(c) if v],) * 5)
            if all(w.count(i) <= v for i, v in enumerate(c)) and w == bracelet(w)
        ]

    @lru_cache(None)
    def act(p, w):
        return bracelet(tuple(p[i] for i in w))

    def build(c, group, prefix):
        if len(prefix) == 3:
            yield (
                prefix + ((tuple(i for i, v in enumerate(c) for _ in range(v))),)
                if m == 6
                else prefix
            )
            return
        seen = set()
        for w in words(c):
            if w in seen:
                continue
            seen.update(act(p, w) for p in group)
            stabilizer = [p for p in group if act(p, w) == w]
            rem = tuple(v - w.count(i) for i, v in enumerate(c))
            yield from build(rem, stabilizer, prefix + (w,))

    yield from build((3,) * m, list(permutations(range(m))), ())


@lru_cache(None)
def code(w):
    def renumber(w):
        p = {}
        return tuple(p.setdefault(i, len(p)) for i in w)

    return min(renumber(t[i:] + t[:i]) for t in [w, w[::-1]] for i in range(5))


def strings(m):
    for x in generate(m):
        a, b, d = (code(w) for w in x[:3])
        if a <= b <= d:
            yield "".join(map(str, sum(x, ())))


def normalize(line):
    a, *nums = line.split()
    B = list(map(int, nums))
    if len(B) * 3 + 3 == len(a):
        B.append((1 << len(a)) - 1 - sum(B))
    require(
        len(B) * 3 == len(a)
        and sum(B) == (1 << len(a)) - 1
        and all(bin(n).count("1") == 3 for n in B),
        "bad Bob partition",
    )
    b = "".join(
        str(next(k for k, v in enumerate(B) if v >> j & 1)) for j in range(len(a))
    )
    return a, b


def directions(a, b):
    k = len(a)
    for j in range(k):
        yield tuple((a[(j + i) % k], b[(j + i) % k]) for i in range(k))
        yield tuple((a[(j - i) % k], b[(j + 1 - i) % k]) for i in range(k))


@lru_cache(None)
def variants(a, b):
    return tuple(directions(a, b))


def canonical(a, b):
    cycles = tuple(variants(a[i : i + 5], b[i : i + 5]) for i in range(0, len(a), 5))

    def walk(ids, u, v):
        if not ids:
            return ""
        options = {}
        best = "z"
        for i in ids if len(ids) == 1 else [k for k in ids if k != 3]:
            for w in cycles[i]:
                A = u.copy()
                B = v.copy()
                out = ""
                for x, y in w:
                    out += A.setdefault(x, str(len(A))) + B.setdefault(y, str(len(B)))
                if out > best:
                    continue
                if out < best:
                    best = out
                    options = {}
                options[i, tuple(A), tuple(B)] = (tuple(k for k in ids if i != k), A, B)
        return best + min(walk(*p) for p in options.values())

    return walk(tuple(range(len(cycles))), {}, {})


def string(key):
    a, b = key[::2], key[1::2]
    return (
        a
        + " "
        + " ".join(
            str(sum(1 << i for i, x in enumerate(b) if x == str(j)))
            for j in range(len(a) // 3)
        )
    )


def adapted(line, deleted):
    a, b = normalize(line)
    N = len(a)
    indices = sorted(range(N), key=a.__getitem__)
    members = sorted(range(N), key=b.__getitem__)
    pos = [members.index(j) for j in range(N)]
    z = set()
    for ii, i in enumerate(indices):
        k = 5 if i < 15 else 3
        for e, j in enumerate((i, i - i % k + (i + 1) % k)):
            if i >= 15 and deleted >> (2 * (i - 15) + e) & 1:
                continue
            z.add(N * ii + pos[j])
    return [3] * (N // 3), z


def transversals(A, Z):
    N = sum(A)
    rows = [0] * N
    for i in Z:
        rows[i // N] |= 1 << (i % N)
    masks = {0}
    for x in range(0, N, 3):
        masks = {s | v for s in masks for v in rows[x : x + 3]}
    return any(not any((t >> j) & 7 == 7 for j in range(0, N, 3)) for t in masks)


def search(binary, m, workers):
    panels = list(strings(m))

    def job(i):
        data = "".join(x + "\n" for x in panels[i::workers])
        proc = subprocess.run(
            [str(binary)], input=data, capture_output=True, text=True, check=True
        )
        return tuple(map(int, proc.stderr.split())), proc.stdout.splitlines()

    with ThreadPoolExecutor(workers) as pool:
        runs = list(pool.map(job, range(workers)))
    stats = tuple(map(sum, zip(*(v for v, _ in runs))))
    survivors = [line for _, rows in runs for line in rows]
    require(stats[0] == len(panels) and stats[-1] == len(survivors), "lost a batch")
    reps = {string(canonical(*normalize(line))) for line in survivors}
    expected = {5: (552, 214293, 26, 5), 6: (15684, 143362256, 6695, 879)}
    require(
        stats + (len(reps),) == expected[m],
        f"unexpected census {m} {stats} {len(reps)}",
    )
    print("PASS cycle colourings", m, stats, len(reps), flush=True)
    return reps


def check(reps, records, m):
    floors = []
    kinds = Counter()
    covered = Counter()
    deletions = [0] if m == 5 else [9, 18, 36, 1, 2, 4, 8, 16, 32, 0]
    for line in reps:
        proofs = records[line]
        for d, certificate in proofs:
            require(d in deletions, "invalid deletion")
            A, Z = adapted(line, d)
            method = (
                loss.verify_conditional
                if isinstance(certificate[0], str)
                else loss.verify
            )
            kinds[method.__name__] += 1
            floors.append(method(A, A, Z, certificate))
        for d in deletions:
            # More deleted edges give a weaker quantum obstruction.
            if any(d & other == d for other, _ in proofs):
                covered["loss"] += 1
            else:
                require(transversals(*adapted(line, d)), "unproved subcase")
                covered["classical"] += 1
    print(
        "PASS cycles",
        m,
        "certificates",
        dict(kinds),
        "subcases",
        dict(covered),
        "min loss",
        min(floors),
        flush=True,
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, default=5)
    args = ap.parse_args()
    require(args.workers > 0, "no workers")
    records = json.loads(gzip.decompress((HERE / "cycles.json.gz").read_bytes()))
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "cycles"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                str(HERE / "cycles.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        used = set()
        for m in (5, 6):
            reps = search(binary, m, args.workers)
            check(reps, records, m)
            used.update(reps)
        require(used == set(records), "unexpected records")


if __name__ == "__main__":
    main()
