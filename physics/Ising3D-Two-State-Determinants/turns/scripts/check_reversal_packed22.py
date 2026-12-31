"""Reconstruct the three degree-22 kernel checkpoints.

Run python3 turns/scripts/check_reversal_packed22.py to compare with the
repository, or pass --write to regenerate ReversalWalkTest22.lean. Each
checkpoint is checked twice in Lean, once from the modular walk and once
from the sparse coefficient archive. Only the latter is used here.
"""

from argparse import ArgumentParser
from pathlib import Path

if __package__:
    from .generate_reversal_peel import projections
else:
    from generate_reversal_peel import projections


ROOT = Path(__file__).resolve().parents[1] / "Turns"


def terms():
    """Unpack the eight five-bit exponents and the ternary coefficient."""
    raw = (ROOT / "ReversalWalkExtra.lean").read_text()
    body = raw.split("def F22 : List ℕ := traceRows [", 1)[1].split("]", 1)[0]
    for chunk in body.split("),"):
        length, value = chunk.strip().strip("()").split(",")
        value = int(value, 16)
        for _ in range(int(length)):
            word = value & ((1 << 42) - 1)
            yield tuple((word >> (5*i)) & 31 for i in range(8)), word >> 40
            value >>= 42
        if value:
            raise ValueError("Unused digits at the end of a ternary chunk")


def words(entries, m, w):
    """Count each bucket modulo three and return its two disjoint bit planes."""
    tally = [0] * m
    for exponents, coefficient in entries:
        bucket = sum(a*b for a, b in zip(exponents, w)) % m
        tally[bucket] += coefficient
    return tuple(sum(1 << i for i, t in enumerate(tally) if t % 3 == sign)
                 for sign in (1, 2))


def certificate():
    m, weights = projections(22)
    entries = list(terms())
    lines = ["""import Turns.ReversalWalkPackDP
import Turns.ReversalWalkArchive
import Turns.ReversalWalkExtra

namespace Turns.Reversal.Packed

set_option maxRecDepth 500000
set_option Elab.async false
set_option maxHeartbeats 0

/-! The two exact reductions can discard their kernel caches separately.
Both equalities are checked against the same intermediate ternary word. -/"""]
    for j, w in enumerate(weights):
        a, b = words(entries, m, w)
        dp = f"DP (modulus 22) (twist (modulus 22) 1 (direction 22 {j})) 11"
        projection = f"archive (modulus 22) (direction 22 {j}) Poles.Finite.F22"
        lines.append(f"""private def mid_22_{j} : Pair := (0x{a:x},0x{b:x})

private theorem d_22_{j} : {dp} =
    mid_22_{j} := by decide +kernel

private theorem a_22_{j} : {projection} =
    mid_22_{j} := by decide +kernel

theorem test_22_{j} : {dp} =
    {projection} :=
  (d_22_{j}).trans (a_22_{j}).symm
""")
    lines.append("end Turns.Reversal.Packed\n")
    return "\n".join(lines)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = ROOT / "ReversalWalkTest22.lean"
    text = certificate()
    if args.write:
        path.write_text(text)
        print(f"Generated {path.name}")
    elif text != path.read_text():
        raise SystemExit(f"Difference in {path.name}")
    else:
        print(f"Verified {path.name}")


if __name__ == "__main__":
    main()
