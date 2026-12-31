"""Reconstruct the three large cyclic projection certificates.

The directions are read from ReversalWalkWeights.lean. The generator only
suggests a schedule and intermediate tables. The proof of coverage and
the verification of every table transition are performed by Lean.

Compare the results to the repository by default. Use --write to replace
the three generated files.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1] / "Turns"
BATCH_LIMITS = {16: 4300, 20: 11000, 22: 11500}


def projections(n):
    """Read the explicit modulus and direction vectors for degree n."""
    src = (ROOT / "ReversalWalkWeights.lean").read_text()
    modulus = int(re.search(rf"\| {n} => (\d+)", src)[1])
    weights = []
    for j in range(3):
        p = re.search(rf"\| {n}, {j} => !\[([\d, ]+)\]", src)
        row = [int(x) for x in p[1].split(",")]
        assert len(row) == 8
        weights.append(row)
    return modulus, weights


def prefixes(k, n, z):
    """Enumerate the top three exponent digits, all of weight two."""
    if k == 0:
        yield n, z
        return
    for d in range(n // 2 + 1):
        yield from prefixes(k - 1, n - 2 * d, 32 * z + d)


def complete(k, n, z):
    """Complete a prefix, forcing the final weight-one digit."""
    if k == 0:
        yield 32 * z + n
        return
    w = 2 if k > 2 else 1
    for d in range(n // w + 1):
        yield from complete(k - 1, n - w * d, 32 * z + d)


def batches(n):
    """Pack consecutive prefixes into chunks with bounded support size."""
    result, codes = [], []
    limit = BATCH_LIMITS[n]
    for p in prefixes(3, n, 0):
        block = list(complete(4, *p))
        assert len(block) <= limit
        if not result or len(codes[-1]) + len(block) > limit:
            result.append([])
            codes.append([])
        result[-1].append(p)
        codes[-1].extend(block)
    return result, codes


def schedule(n, codes):
    """Mark buckets hit by precisely one surviving point on each pass."""
    points = [x for group in codes for x in group]
    modulus, weights = projections(n)
    hashes = [
        {x: sum(w[j] * ((x >> (j * 5)) % 32) for j in range(8)) % modulus
         for x in points}
        for w in weights
    ]
    marks = []
    unchanged = 0
    while points:
        h = hashes[len(marks) % 3]
        count = Counter(h[x] for x in points)
        row = sum(1 << b for b, v in count.items() if v == 1)
        marks.append(row)
        unchanged = 0 if row else unchanged + 1
        if unchanged == 3:
            raise ValueError(f"Nonempty core at degree {n} with {len(points)} points")
        points = [x for x in points if count[h[x]] != 1]
    return hashes, marks


def witnesses(codes, hashes, marks):
    """Accumulate claims from suffixes. Bit zero flags a double claim."""
    seen = [0] * len(marks)
    for j in reversed(range(len(codes))):
        points = codes[j]
        for i, mark in enumerate(marks):
            h = hashes[i % 3]
            picked = [h[x] for x in points if mark >> h[x] & 1]
            assert len(picked) == len(set(picked))
            delta = sum(1 << (a + 1) for a in picked)
            assert not (seen[i] & delta)
            seen[i] |= delta
            points = [x for x in points if not (mark >> h[x] & 1)]
        assert not points
        yield j, tuple(seen)


def certificate(n):
    groups, codes = batches(n)
    hashes, marks = schedule(n, codes)
    async_option = "set_option Elab.async false\n" if n > 16 else ""
    rows = ",\n  ".join(f"({i % 3}, {hex(b)})" for i, b in enumerate(marks))
    lines = [f"""import Turns.ReversalWalkPeelBlocks
import Turns.ReversalWalkWeights

/-!
# Separation in weighted degree {n}

The schedule stores the marked buckets as bit sets, one per pass.
Each table stores the bits reached in the suffix of batches processed so far.
The Lean kernel checks all table transitions, coverage, and absence of errors.
-/
namespace Turns.Reversal.Packed
namespace Degree{n}

{async_option}set_option maxRecDepth 500000
set_option maxHeartbeats 20000000

private def proj (j : ℕ) := bucket (modulus {n}) (direction {n} j)
private def plan : Schedule := [
  {rows}]
"""]
    for j, group in enumerate(groups):
        pairs = ", ".join(f"({a},{b})" for a, b in group)
        lines.append(f"private def b{j} : Batch := [{pairs}]")
    for j, seen in witnesses(codes, hashes, marks):
        prior = f"s{j + 1}" if j + 1 < len(groups) else "(List.replicate plan.length 0)"
        table = ",\n  ".join(map(hex, seen))
        lines.append(f"""
private def s{j} : List ℕ := [
  {table}]

private theorem block{j} : audit proj plan (expandBatch b{j}) {prior} = s{j} := by
  decide +kernel""")
    names = ", ".join(f"b{i}" for i in range(len(groups)))
    proofs = ", ".join(f"block{i}" for i in reversed(range(len(groups))))
    lines.append(f"""
private def batches : List Batch := [{names}]
private theorem cover : batches.flatten = cuts 3 {n} 0 := by decide +kernel

private theorem done : clean (chain proj plan batches) = true := by
  simp only [batches, chain, {proofs}]
  decide +kernel

end Degree{n}

theorem separate_{n} : Separating (support {n}) (modulus {n}) (direction {n}) :=
  chain_check _ Degree{n}.cover Degree{n}.done

end Turns.Reversal.Packed
""")
    return "\n".join(lines)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for n in BATCH_LIMITS:
        path = ROOT / f"ReversalWalkPeel{n}.lean"
        text = certificate(n)
        if args.write:
            path.write_text(text)
            print(f"Generated {path.name}")
        elif text != path.read_text():
            raise SystemExit(f"Difference in {path.name}")
        else:
            print(f"Verified {path.name}")


if __name__ == "__main__":
    main()
