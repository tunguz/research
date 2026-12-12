"""Optional discovery on a JSON array of Round 47 heavy game keys."""

import argparse
from collections import Counter
import json
from multiprocessing import Pool
import os
from pathlib import Path
import sys

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "round47" / "heavy"), str(ROOT / "round49")]
import fast
from keys import mask
import loss


def trial(key):
    game = mask(key)
    a, b = game["alice"], game["bob"]
    z = loss.forbidden(game)
    hit = fast.joint(a, b, z)
    if hit:
        record, bound = hit
        return [key, "joint", str(bound), record]
    sides = ("A", "B") if sum(a) - len(a) <= sum(b) - len(b) else ("B", "A")
    for side in sides:
        hit = fast.conditional(a, b, z, side)
        if hit:
            record, bound = hit
            return [key, "conditional", str(bound), record]
    return [key, "pending"]


def fallback(key):
    from propose import run
    import discover

    row = run(key)
    if row[1] != "pending":
        return row
    game = mask(key)
    a, b = game["alice"], game["bob"]
    z = loss.forbidden(game)
    record = discover.propose(a, b, z)
    if record:
        return [key, "consistent", "positive", record]
    return [key, "pending"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("keys", type=Path)
    parser.add_argument("workers", type=int)
    parser.add_argument("--fallback", action="store_true")
    options = parser.parse_args()
    jobs = json.loads(options.keys.read_text())
    jobs.sort(key=lambda k: (k[0], list(map(len, k[1]))))
    methods = [(trial, 16)]
    if options.fallback:
        methods.append((fallback, 1))
    counts = Counter()
    with options.output.open("x") as out, Pool(options.workers) as pool:
        for method, step in methods:
            if not jobs:
                break
            pending = []
            for row in pool.imap_unordered(method, jobs, chunksize=step):
                if row[1] == "pending":
                    pending.append(row[0])
                    continue
                counts[row[1]] += 1
                print(json.dumps(row, separators=(",", ":")), file=out, flush=True)
            jobs = pending
            print(method.__name__, dict(counts), "remaining", len(jobs), flush=True)
    if jobs:
        path = Path(str(options.output) + ".pending")
        with path.open("x") as out:
            json.dump(jobs, out)
        raise SystemExit(f"{len(jobs)} unresolved keys saved to {path}")


if __name__ == "__main__":
    main()

