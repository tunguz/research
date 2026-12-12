"""Two repeated Alice directions at degree at most two. Standard library and C++17 only."""

import argparse, gzip, json, os, subprocess, sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor
from functools import reduce
from operator import or_
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CYCLES = ROOT / "round46" / "repeated"
sys.path[:0] = [str(CYCLES), str(ROOT / "round47" / "heavy"), str(ROOT / "round44")]
import cycles_verify as cy
import keys, loss
from keys import need, slots


def red(values):
    return reduce(or_, values, 0)


def wt(v):
    return bin(v).count("1")


def compile_cpp(folder, source):
    binary = Path(folder) / source.stem
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-O3", "-std=c++17", source, "-o", binary],
        check=True,
    )
    return binary


def run(args, data=""):
    return subprocess.run(args, input=data, text=True, capture_output=True, check=True)


def encoded(rows, B):
    flat = sum(rows, [])
    labels = "".join(str(i) * len(g) for i, g in enumerate(rows))
    groups = tuple(
        sorted(
            tuple(
                sorted(
                    sum(1 << i for i, m in enumerate(flat) if m >> j & 1)
                    for j in slots(h)
                )
            )
            for h in B
        )
    )
    return labels, groups


def canonical(t):
    return keys.canonical(*t)


def blocked(base, extra, B):
    """Verify all simultaneous extensions of two or more selected answers."""
    if sum(map(bool, extra)) < 2:
        return True
    for choice in product(*([None] + g for g in extra)):
        if sum(v is not None for v in choice) < 2:
            continue
        for word in product(*(g if v is None else [v] for g, v in zip(base, choice))):
            z = red(word)
            if not any(not h & ~z for h in B):
                return False
    return True


def cycles(binary, workers):
    """No repeated direction in the selection. Add copies at the other inputs."""
    found = set()
    hits = extensions = 0
    for line in cy.search(binary, 5, workers):
        w, *b = line.split()
        B = list(map(int, b))
        a = [(1 << j) | (1 << (j - j % 5 + (j + 1) % 5)) for j in range(15)]
        base = [[p for p, k in zip(a, w) if k == str(i)] for i in range(5)]
        options = []
        for j in range(15):
            allowed = []
            for i in range(5):
                if w[j] == str(i):
                    continue
                words = product(*(base[:i] + base[i + 1 :]))
                if all(any(not m & ~(red(u) | a[j]) for m in B) for u in words):
                    allowed.append(i)
            options.append([c for k in (1, 2) for c in combinations(allowed, k)])
            hits += len(options[-1])
        for x, y in combinations(range(15), 2):
            for X, Y in product(options[x], options[y]):
                extra = [
                    [a[p] for p, t in [(x, X), (y, Y)] if i in t] for i in range(5)
                ]
                if blocked(base, extra, B):
                    extensions += 1
                    found.add(
                        canonical(encoded([g + t for g, t in zip(base, extra)], B))
                    )
    need((hits, extensions, len(found)) == (32, 69, 53), "three-cycle counts")
    print(
        "PASS three-cycle copy lists, extensions and games",
        hits,
        extensions,
        len(found),
        flush=True,
    )
    return found


def parse(s, case):
    """A indexes selected directions. a and B are masks of Bob positions."""
    if case < 10:
        shape, w, *b = s.split()
        a = []
        offset = 0
        for size in map(int, shape[:-1].split(",")):
            for i in range(abs(size)):
                a.append(
                    (1 << (offset + i))
                    | (1 << (offset + (i + 1 if size < 0 else (i + 1) % size)))
                )
            offset += abs(size) + (size < 0)
        w = w.replace("x", "5")
        X = (1 << case) - 1
        Y = 0
        allow = 0
    else:
        h, t = s.split(":")
        allow, w, *v = h.split()
        allow = int(allow)
        a = list(map(int, v))
        b = t.split()
        m, n, c = map(int, str(case))
        X = (1 << m) - 1
        Y = ((1 << n) - 1) << (m - c)
    A = [
        sum(
            1 << j
            for j, c in enumerate(w)
            if c == str(i) or (c == "5" and X >> i & 1) or (c == "6" and Y >> i & 1)
        )
        for i in range(5)
    ]
    B = list(map(int, b))
    need(len(w) == len(a) == len(set(a)) and all(wt(h) == 3 for h in A), "Alice slots")
    need(
        all(wt(h) == 2 for h in a)
        and all(sum(v >> i & 1 for v in a) <= 2 for i in slots(red(a))),
        "padded degrees",
    )
    need(
        red(B) & ~red(a) == 0
        and all(wt(h) >= 3 for h in B)
        and wt(red(B)) == sum(map(wt, B)),
        "whole groups",
    )
    return A, a, B, w, allow


def plane_ok(a, B, q):
    """The 2k private positions cannot collide, and blocked pairs form a matching."""
    private = [a[i] for i in slots(q)]
    if len(private) < 4:
        return True
    if wt(red(private)) != 2 * len(private):
        return False
    for p in private:
        if sum(any(not h & ~(p | v) for h in B) for v in private if p != v) > 1:
            return False
    return True


def plans(case, z, t):
    """All placements of the extra copies, allowing overcounts."""
    A, a, B, w, allowed = z
    x = 1 << w.index("5")
    if case < 10:
        # y occurs exactly once in the selection. Every x input is either
        # a true triple or a four-answer input with an additional y.
        for j in range(len(a)):
            y = 1 << j
            if y == x:
                continue
            possible = sum(1 << i for i, e in enumerate(t) if e[0] & y)
            for yt in range(1, 32):
                if yt & ~possible or wt(yt) > 2:
                    continue
                private = red(A[i] & ~x for i in range(case) if not (yt >> i & 1))
                if not plane_ok(a, B, private):
                    continue
                other = range(case, 5)
                for xt in [0] + [1 << i for i in other if t[i][0] & x and case == 2]:
                    yield x, y, xt, yt, other
    else:
        y = 1 << w.index("6")
        m, n, c = map(int, str(case))
        for k in slots(allowed):
            # A nonzero k marks the four-answer input. All other occurrences
            # in the selected graph are actual triples.
            if k and not t[k - 1][0] & y:
                continue
            other = range(m + n - c, 5)
            for xt in [0] + [1 << i for i in other if m < 3 and t[i][0] & x]:
                for yt in (
                    [1 << (k - 1)]
                    if k
                    else [0] + [1 << i for i in other if n < 3 and t[i][0] & y]
                ):
                    yield x, y, xt, yt, other


def restore(case, z, trial):
    A, a, B, w, allowed = z
    t = [tuple(map(int, p.split())) for p in trial.split(";")]
    need(
        len(t) == 5 and all(len(e) >= 2 and not e[1] for e in t),
        "copy would need additional groups",
    )
    base = [[a[i] for i in slots(g)] for g in A]
    for x, y, xt, yt, other in plans(case, z, t):
        extra = [[] for _ in A]
        for v, H in [(x, xt), (y, yt)]:
            for i in slots(H):
                extra[i].append(a[v.bit_length() - 1])
        fresh = 0
        for i in other:
            for v in t[i][2:]:
                need(v >= 0, "ordinary extension needs omitted group")
                extra[i].append(v)
                fresh += 1
        need(fresh <= 1, "multiple ordinary hit masks")
        need(blocked(base, extra, B), "uncovered simultaneous extension")
        yield fresh, encoded([g + h for g, h in zip(base, extra)], B)


# Codes 2,3 denote one repeat in the selection. Three digits give
# the two selected multiplicities and their overlap.
COUNTS = {
    2: (21825, 21825, 4172310, 11423),
    3: (9586, 9586, 213738, 8296),
    220: (5980021, 853693, 56361110, 31583, 5143),
    221: (7748560, 2361, 777961, 564, 254),
    320: (12297967, 3219892, 35476146, 116246, 12263),
    321: (2760051, 4077, 65487, 110, 91),
    331: (2762479, 5786, 55050, 349, 0),
}
EXTENSIONS = {
    2: (11777, 112, 9463, 1880),
    3: (1470, 0, 1122, 285),
    220: (9095, 68, 5682, 1565),
    221: (254, 0, 216, 60),
    320: (771, 0, 177, 26),
    321: (0, 0, 0, 0),
    331: (0, 0, 0, 0),
}


def generate(workers):
    with TemporaryDirectory() as d:
        one, search, extra, cycles_exe = [
            compile_cpp(d, p)
            for p in [
                HERE / "one.cpp",
                HERE / "search.cpp",
                HERE / "classify.cpp",
                CYCLES / "cycles.cpp",
            ]
        ]

        def process(case):
            args = [one, str(case)] if case < 10 else [search, *str(case)]
            p = run(args)
            counts = tuple(map(int, p.stderr.split()))
            need(counts == COUNTS[case], "search totals")
            Z = [parse(line, case) for line in p.stdout.splitlines()]
            data = "".join(
                " ".join(map(str, [len(a)] + A + a + B)) + "\n"
                for A, a, B, w, allowed in Z
            )
            out = run([extra], data).stdout.splitlines()
            need(len(out) == len(Z) == counts[-1], "classification totals")
            return Z, out

        with ThreadPoolExecutor(workers) as threads:
            results = dict(zip(COUNTS, threads.map(process, COUNTS)))
        games = cycles(cycles_exe, workers)
        with ProcessPoolExecutor(workers) as pool:
            for case, (records, extras) in results.items():
                K = set()
                stats = Counter()
                for z, t in zip(records, extras):
                    for fresh, g in restore(case, z, t):
                        stats[fresh] += 1
                        K.add(g)
                canonical_games = set(pool.map(canonical, K, chunksize=64))
                totals = stats[0], stats[1], len(K), len(canonical_games)
                need(totals == EXTENSIONS[case], "extensions")
                print(
                    "PASS",
                    case,
                    "search",
                    COUNTS[case],
                    "reconstruction",
                    totals,
                    flush=True,
                )
                games.update(canonical_games)
        need(len(games) == 3857, "game total")
        return games


def check(t):
    key, typ, value, proof = t
    m = keys.mask(key)
    f = {"joint": loss.verify, "conditional": loss.verify_conditional}[typ]
    bound = f(m["alice"], m["bob"], loss.forbidden(m), proof)
    need(str(bound) == value and bound > 0, "loss")
    return bound


def main(workers, export=None):
    games = generate(workers)
    if export:
        export.write_text(json.dumps(sorted(games)))
    with gzip.open(HERE / "loss.jsonl.gz", "rt") as f:
        rows = [json.loads(line) for line in f]
    got = {(tuple(a), tuple(map(tuple, b))) for (a, b), typ, val, proof in rows}
    need(len(got) == len(rows) and got == games, "archive equality")
    with ProcessPoolExecutor(workers) as pool:
        minimum = min(pool.map(check, rows, chunksize=32))
    print(
        "PASS",
        len(rows),
        "exact loss certificates",
        dict(Counter(t[1] for t in rows)),
        "minimum",
        minimum,
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=min(7, os.cpu_count() or 1))
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    main(max(1, args.workers), args.export)
