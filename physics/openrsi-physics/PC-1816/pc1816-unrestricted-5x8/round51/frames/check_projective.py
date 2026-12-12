"""Replay the residual direct and symmetry-reduced projective covers."""

from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "round44"), str(ROOT / "round47" / "heavy")]
import keys
import loss


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parse(groups):
    return tuple(tuple(h) for h in groups)


def reconstruct(stream, limit):
    words = [
        sum(1 << (3 * i + j) for i, j in enumerate(w))
        for w in product(range(3), repeat=4)
    ]
    full = (1 << len(words)) - 1
    hit = [sum(1 << t for t, w in enumerate(words) if w & mask) for mask in range(4096)]
    required = {n: set() for n in range(7, limit + 1)}
    cnt = Counter()
    for line in stream:
        nums = list(map(int, line.split()))
        require(
            len(nums) % 3 == 0 and all(0 < x < 4096 for x in nums), "invalid Bob masks"
        )
        groups = tuple(sorted(tuple(nums[j : j + 3]) for j in range(0, len(nums), 3)))
        n = len(groups)
        require(n in required, "unexpected cover length")
        covered = 0
        for a, b, c in groups:
            covered |= hit[a] & hit[b] & hit[c]
        require(covered == full, "not a cover")
        cnt[n] += 1
        if n == 8:
            sizes, groups = keys.canonical("000111222333", groups)
            require(sizes == (3, 3, 3, 3), "unexpected Alice relabelling")
        required[n].add(groups)
    for n, need in required.items():
        print(
            "Enumerated",
            n,
            "settings,",
            cnt[n],
            "covers,",
            len(need),
            "keys",
            flush=True,
        )
    return required


def verify(n, need):
    seen = set()
    counts = Counter()
    with gzip.open(HERE / f"covers{n}.jsonl.gz", "rt") as f:
        for line in f:
            (a, b), method, lower, evidence = json.loads(line)
            group = parse(b)
            require(
                a == [3] * 4 and group in need and group not in seen,
                "unrequested or duplicate key",
            )
            seen.add(group)
            mask = keys.mask((a, b))
            zeros = loss.forbidden(mask)
            check = {"joint": loss.verify, "conditional": loss.verify_conditional}[
                method
            ]
            bound = check(a, [3] * n, zeros, evidence)
            require(str(bound) == lower, "recorded bound differs")
            counts[method] += 1
    require(seen == need, "incomplete coverage")
    print("PASS projective 4 x", n, "certificates", dict(counts), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int, choices=[7, 8])
    parser.add_argument("data", type=Path)
    parser.add_argument(
        "--keys-output",
        type=Path,
        help="write candidate keys of highest length for optional discovery",
    )
    options = parser.parse_args()
    with options.data.open() as f:
        required = reconstruct(f, options.length)
    if options.keys_output:
        with options.keys_output.open("x") as f:
            json.dump(
                [([3] * 4, groups) for groups in sorted(required[options.length])], f
            )
    else:
        for n, need in required.items():
            verify(n, need)


if __name__ == "__main__":
    main()
