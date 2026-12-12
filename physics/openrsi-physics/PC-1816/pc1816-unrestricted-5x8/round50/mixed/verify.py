"""Full exact replay for opposite repeated directions and at least two true X triples."""

import argparse, os, subprocess, gzip, sys, json
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from cases import HERE, build
from extra import residual
from keys import mask, need

sys.path.insert(0, str(HERE.parents[1] / "round44"))
import loss

# Index by ordinary Alice inputs, m=5-r.
FIRST = {
    2: (415, 3932, 87479, 656, 656),
    3: (28368, 369205, 182871820, 3457603, 3457603),
}
LABELS = {2: (274, 148), 3: (971384, 313347)}
FULL = {
    2: (148, 148, 155726, 47383, 2441195),
    3: (313347, 313347, 605099, 4449706, 36197830),
}
RESTORE = {
    2: (5262, 5262, 5262, 2041, 0, 0),
    3: (72156, 72216, 71676, 54356, 29829, 49),
}


def call(cmd, lines=None):
    src = None if lines is None else b"".join(lines)
    p = subprocess.run(cmd, input=src, capture_output=True, check=True)
    return p.stdout.splitlines(keepends=True), tuple(map(int, p.stderr.split()))


def first(tmp, m, n):
    def job(i):
        rows, c = call([tmp / "core", str(i), str(n), str(m)])
        need(c[0] == FIRST[m][0], "coloring count")
        return set(rows), c[1:]

    stats = []
    raw = set()
    with ThreadPoolExecutor(n) as t:
        for s, c in t.map(job, range(n)):
            raw.update(s)
            stats.append(c)
    need(tuple(map(sum, zip(*stats))) == FIRST[m][1:], "core counts")
    nraw = len(raw)
    labels, _ = call([tmp / "norm", str(m)], sorted(raw))
    need((nraw, len(labels)) == LABELS[m], "first projections")
    print("PASS mixed", m, "ordinary inputs, core", FIRST[m], LABELS[m], flush=True)
    return labels


def full(tmp, m, n):
    labels = first(tmp, m, n)

    def job(rows):
        g, c = call([tmp / "full", str(m)], rows)
        need(len(g) == c[2], "extension count")
        return set(g), c

    stats = []
    raw = set()
    with ThreadPoolExecutor(n) as t:
        for g, c in t.map(job, [labels[i :: (4 * n)] for i in range(4 * n)]):
            raw.update(g)
            stats.append(c)
    need(tuple(map(sum, zip(*stats))) == FULL[m], "extension search")
    reduced, _ = call([tmp / "reduce", str(m)], sorted(raw))
    print("PASS full covers", m, FULL[m], "relabelled", len(reduced), flush=True)
    return reduced


def project(tmp, m, n, quick):
    cached = gzip.decompress(
        (HERE / ("projections%d.txt.gz" % m)).read_bytes()
    ).splitlines(keepends=True)
    if quick:
        print("Using archived complete projections", m, len(cached), flush=True)
    else:
        need(full(tmp, m, n) == cached, "projection archive")
    raw, c = call([tmp / "check", str(m)], cached)
    need(c == RESTORE[m] and len(raw) == c[3], "restorations")
    print("PASS restorations and extra tests", m, c, flush=True)
    direct, more = build([s.decode() for s in raw], m, n)
    need((len(direct), len(more)) == {2: (1112, 0), 3: (19676, 243)}[m], "direct cases")
    extra = set()
    for s in more:
        extra.update(residual(s, m))
    need(len(extra) == (152 if m == 3 else 0), "auxiliary tests")
    print("PASS remaining joint projections", len(more), "keys", len(extra), flush=True)
    return direct | extra


def replay(row):
    k, method, value, proof = row
    g = mask(k)
    verify = {"joint": loss.verify, "conditional": loss.verify_conditional}[method]
    f = verify(g["alice"], g["bob"], loss.forbidden(g), proof)
    need(f == Fraction(value) and f > 0, "loss certificate")
    return f


def verify(keys, n):
    with gzip.open(HERE / "loss.jsonl.gz", "rt") as f:
        rows = [json.loads(l) for l in f]
    got = {(tuple(a), tuple(map(tuple, g))) for (a, g), *_ in rows}
    need(len(rows) == len(got) == 20839 and keys == got, "loss archive")
    with ProcessPoolExecutor(n) as p:
        bound = min(p.map(replay, rows, chunksize=32))
    print(
        "PASS mixed",
        len(keys),
        "certificates",
        dict(Counter(r[1] for r in rows)),
        "minimum",
        bound,
        flush=True,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument(
        "--quick", action="store_true", help="use the saved complete projections"
    )
    p.add_argument("--export", type=Path, help="also export sorted game keys as JSON")
    args = p.parse_args()
    n = args.workers
    need(n > 0, "worker count")
    with TemporaryDirectory() as d:
        tmp = Path(d)
        for name in (
            ["check"] if args.quick else ["core", "norm", "full", "reduce", "check"]
        ):
            subprocess.run(
                [
                    os.environ.get("CXX", "c++"),
                    "-O3",
                    "-std=c++17",
                    HERE / (name + ".cpp"),
                    "-o",
                    tmp / name,
                ],
                check=True,
            )
        keys = project(tmp, 2, n, args.quick) | project(tmp, 3, n, args.quick)
    if args.export:
        args.export.write_text(json.dumps(sorted(keys)))
    verify(keys, n)


if __name__ == "__main__":
    main()
