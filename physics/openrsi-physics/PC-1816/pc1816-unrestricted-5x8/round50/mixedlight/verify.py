"""One repeated ray per side, with at most one true Alice triple through hers."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import reduce
import gzip
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
import json
from operator import or_
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EIGHT = ROOT / "round47" / "copies" / "eight"
CYCLES = ROOT / "round46" / "repeated"
sys.path[:0] = [str(EIGHT), str(CYCLES), str(ROOT / "round49")]
from cases import bits, wt, parse, must, completions, extra_test
import extend, keys, cycles_verify as cy, loss, consistent

# Use exactly the sharded enumeration from Round 47 without depending on
# the module name of either verify.py.
spec = spec_from_file_location("previous", EIGHT / "verify.py")
previous = module_from_spec(spec)
spec.loader.exec_module(previous)


def build(src, tmp):
    binary = Path(tmp) / src.stem
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", src, "-o", binary],
        check=True,
    )
    return binary


def recover(exe, workers, quick):
    """Selected Alice triples with a designated repeated Bob position."""
    two = [parse(s) for s in previous.enumerate_cases(exe, workers, 2)]
    must(len(two) == 1463, "two-cycle leaves")
    must(sum(extra_test(*leaf) for leaf in two) == 229, "unexpected Alice extension")
    templates = (EIGHT / "one.txt").read_text().splitlines()
    must(len(templates) == len(set(templates)) == 140, "one-cycle projections")
    if quick:
        print("Using Round 47's archived one-cycle projections", flush=True)
    else:
        rows = previous.enumerate_cases(exe, workers, 3)
        expected = sorted({" ".join(s.split()[:3]) for s in rows})
        must(len(rows) == 576 and templates == expected, "projection census")
    raw = subprocess.check_output([exe, "lift"], input=(EIGHT / "one.txt").read_bytes())
    one = [parse(s) for s in raw.decode().splitlines()]
    must(len(one) == 576, "one-cycle leaves")
    return two, one


def ternary(data):
    for A, y, B in data:
        for full in completions(A, y, B):
            yield A, y, full


def enlarged(data):
    """Reproduce Round 47's consistency test and keep the underlying ray masks."""
    signatures = {extend.signature(A, y) for A, y, B in data}
    must(len(signatures) == 128, "one-cycle signatures")
    for A, y, B in data:
        extras = []
        for i, z in extend.trials(A, y, B):
            for j in range(3):
                V = [row[:] for row in A]
                V[i][j] = z
                if extend.signature(V, y) not in signatures:
                    break
            else:
                extras.append((i, z))
        for rows in extend.extend(A, extras):
            for full in completions(A, y, B):
                for g in extend.cover(rows, full, y):
                    yield rows, y, g


def conflict(A, B):
    """A fixed marginal entry cannot have no nonzero terms and exactly one."""
    for p, q in combinations(sum(A, []), 2):
        counts = [wt(h & ~(p | q)) for h in B]
        if 0 in counts and 1 in counts:
            return True
    return False


def copies(A):
    """Restore x. To check new words it suffices to take x everywhere possible."""
    for n in (2, 3):
        for groups in combinations(range(5), n):
            others = [g for i, g in enumerate(A) if i not in groups]
            for slot in groups:
                for x in A[slot]:
                    expanded = [
                        g + [x] if i in groups and i != slot else g
                        for i, g in enumerate(A)
                    ]
                    yield expanded, [[x]] + others


def key(A, B):
    w = "".join(str(i) * len(g) for i, g in enumerate(A))
    col = dict(extend.neighbors(A))
    return keys.canonical(w, [tuple(col[z] for z in bits(h)) for h in B])


def restore(data, name, expected):
    total = excluded = expanded = 0
    out = set()
    for A, y, B in data:
        total += 1
        if conflict(A, B):
            excluded += 1
            continue
        for E, residual in copies(A):
            # All ordinary words are covered. Try every further Bob input
            # in the unused part of a residual word, allowing reuse of y.
            for full in extend.cover(residual, B, y):
                must(full == B, "unexpected further input")
                expanded += 1
                out.add(key(E, full))
    counts = total, excluded, expanded, len(out)
    must(counts == expected, "restoration totals")
    print("PASS", name, counts, flush=True)
    return out


def covered(A, B):
    for row in product(*A):
        hits = reduce(or_, row)
        if not any(not h & ~hits for h in B):
            return False
    return True


def bob_copies(B):
    yield B
    for j in range(15):
        for n in range(1, 5):
            for S in combinations([p for p in range(5) if p != j // 3], n):
                yield [h | (1 << j) if i in S else h for i, h in enumerate(B)]


def cycles(exe, workers):
    out = set()
    expanded = both = 0
    for line in cy.search(exe, 5, workers):
        _, z = cy.adapted(line, 0)
        a = [sum(1 << j for j in range(15) if 15 * i + j in z) for i in range(15)]
        A = [a[i : i + 3] for i in range(0, 15, 3)]
        B = [7 << i for i in range(0, 15, 3)]
        for E, residual in copies(A):
            if not covered(residual, B):
                continue
            expanded += 1
            for full in bob_copies(B):
                if covered(E, full):
                    both += 1
                    out.add(key(E, full))
    counts = expanded, both, len(out)
    must(counts == (32, 252, 191), "three-cycle copies")
    print("PASS saturated cycles", counts, flush=True)
    return out


def generate(workers, quick):
    with TemporaryDirectory() as tmp:
        result = cycles(build(CYCLES / "cycles.cpp", tmp), workers)
        two, one = recover(build(EIGHT / "whole.cpp", tmp), workers, quick)
    result.update(restore(ternary(two), "two cycles", (1592, 0, 9726, 1771)))
    result.update(restore(ternary(one), "one cycle", (768, 0, 5794, 1039)))
    result.update(restore(enlarged(one), "extra answers", (888, 864, 208, 45)))
    must(len(result) == 2988, "union count")
    return result


def check(row):
    k, kind, value, proof = row
    m = keys.mask(k)
    args = m["alice"], m["bob"], loss.forbidden(m)
    if kind == "consistent":
        must(value is None, "unexpected loss value")
        consistent.verify(*args, proof)
        return None
    must(kind == "joint", "unknown proof type")
    bound = loss.verify(*args, proof)
    must(str(bound) == value and bound > 0, "joint loss")
    return bound


def verify(expected, workers):
    with gzip.open(HERE / "loss.jsonl.gz", "rt") as stream:
        rows = [json.loads(t) for t in stream]
    got = {(tuple(a), tuple(map(tuple, g))) for (a, g), *rest in rows}
    must(got == expected and len(rows) == len(expected), "certificate keys")
    with ProcessPoolExecutor(workers) as pool:
        low = min(v for v in pool.map(check, rows, chunksize=10) if v is not None)
    print("PASS", Counter(t[1] for t in rows), "least joint loss sum", low, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=min(os.cpu_count() or 1, 6))
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    workers = max(1, args.workers)
    expected = generate(workers, args.quick)
    if args.export:
        args.export.write_text(json.dumps(sorted(expected)))
    verify(expected, workers)
