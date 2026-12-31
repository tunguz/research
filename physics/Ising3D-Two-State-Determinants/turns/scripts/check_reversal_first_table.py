"""Recompute the shared eigenvalue rows directly from the two-state walk.

Run `.venv/bin/python -B turns/scripts/check_reversal_first_table.py`.
Requires python-flint. This is an independent exact check outside Lean
of the identities in ReversalFirstTable.lean. It reads the packed data
from ReversalSharedUbData.lean. No intermediate or archived rows are used.
"""

import argparse
import re
from collections import Counter
from pathlib import Path

from flint import fmpz_mpoly_ctx

DATA = Path(__file__).resolve().parents[1] / "Turns" / "ReversalSharedUbData.lean"
ROWS = DATA.with_name("ReversalSharedUbRows.lean")
RING = fmpz_mpoly_ctx.get(("x", "b", "r", "j"))
X, B, R, J = RING.gens()
ZERO, ONE = RING.constant(0), RING.constant(1)


def canonical(x, y, z, ray):
    """Orbit under signed permutations fixing the first ray, +x."""
    if abs(ray) == 1:
        return (x, *sorted((abs(y), abs(z))), ray)
    if abs(ray) == 3:
        y, z = z, y
    return x, y if ray > 0 else -y, abs(z), 2


def walks(stop):
    """Return the rooted walk polynomial at each even degree.

    Set u = 1, i = j + 2br in the three standard matrices. Right
    multiplication by a straight, reversal or turn block then gives
    the formulas below. Aggregate products by endpoint and final ray
    up to the stabilizer of the first ray. Every continuation of any
    representative corresponds to precisely one of each orbit member.
    """
    front = {(1, 0, 0, 1): (ONE, ZERO, ZERO, ONE)}
    c, d = 2 * R**2, 2 * R
    for length in range(2, stop + 1):
        nxt = {}
        while front:
            (x, y, z, prev), (p, q, s, t) = front.popitem()
            straight = (p + c * q, p + X * q, s + c * t, s + X * t)
            reverse = (c * q, d * q - p, c * t, d * t - s)
            turn = (-J * q, B * q, -J * t, B * t)
            for ray in (1, -1, 2, -2, 3, -3):
                loc = [x, y, z]
                loc[abs(ray) - 1] += 1 if ray > 0 else -1
                if sum(map(abs, loc)) > stop - length:
                    continue
                target = canonical(*loc, ray)
                block = straight if ray == prev else reverse if ray == -prev else turn
                if target in nxt:
                    block = tuple(a + b for a, b in zip(nxt[target], block))
                nxt[target] = block
        front = nxt
        if length % 2 == 0 and length >= 4:
            # Close the word by one transition to the original +x ray.
            total = ZERO
            for last in (1, -1, 2):
                p, q, s, t = front.get((0, 0, 0, last), (ZERO,) * 4)
                if last == 1:
                    total += p + c * q + s + X * t
                elif last == -1:
                    total += c * q + d * t - s
                else:
                    total += -J * q + B * t
            yield length, total


def packed_terms(source, n):
    """Read the small head and decode the 128-bit words used by Ub.raw."""
    declaration = f"def p{n} : List Mon := p{n}head ++ chunks p{n}words"
    if source.count("\n" + declaration + "\n") != 1:
        raise ValueError(f"unexpected Lean row declaration at order {n}")
    head = source.split(f"def p{n}head : List Mon := [", 1)[1].split("]", 1)[0]
    for item in head.split("⟩,⟨"):
        coeff, d, t, r, y, j = map(int, item.strip("⟨⟩").split(","))
        if y != 0:
            raise ValueError(f"unexpected y term at order {n}")
        yield coeff, d, t, r, j
    text = source.split(f"def p{n}words : List ℕ := [", 1)[1].split("]", 1)[0]
    if not re.fullmatch(r"[\s,0-9a-fx]*", text):
        raise ValueError(f"bad chunk list at order {n}")
    for item in text.split(","):
        if not item.strip():
            continue
        word = int(item, 16)
        for _ in range(32):
            word, code = divmod(word, 1 << 128)
            coeff = code >> 25
            if (code >> 24) & 1:
                coeff = -coeff
            d, t, r, j = ((code >> k) & 63 for k in (0, 6, 12, 18))
            yield coeff, d, t, r, j
        if word:
            raise ValueError(f"oversized chunk at order {n}")


def compare(source, n, walk):
    """Use independent θ,D,E,r,j with j = i − 2Eθr.

    The cleared walk evaluates x = Dθ², b = Eθ², r' = θr,
    j' = θ²j. The right hand side is θ^n times the table with
    exactly the natural-number subtraction and division of edeg.
    This change of variable in i is invertible over the integers.
    """
    lhs, rhs = Counter(), Counter()
    for powers, coeff in walk.to_dict().items():
        x, b, r, j = map(int, powers)
        lhs[2 * x + 2 * b + r + 2 * j, x, b, r, j] += int(coeff)
    for coeff, d, t, r, j in packed_terms(source, n):
        e = max(n + t - (2 * d + r + 2 * j), 0) // 2
        rhs[n + t, d, e, r, j] += coeff
    for key in lhs.keys() | rhs.keys():
        if lhs[key] != rhs[key]:
            raise ArithmeticError(f"order {n} at {key}: walk {lhs[key]} != table {rhs[key]}")
    print(f"Order {n:2d} matched all {len(lhs):5d} coefficients.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stop", type=int, default=36, choices=range(4, 37, 2))
    args = parser.parse_args()
    source = DATA.read_text(encoding="utf-8")
    raw = ROWS.read_text(encoding="utf-8").split("def raw :", 1)[1].split("def cut :", 1)[0]
    if re.findall(r"\| (\d+) => p(\d+)\n", raw) != [
        (str(k), str(2 * k + 4)) for k in range(17)
    ]:
        raise ValueError("unexpected order mapping in Ub.raw")
    count = 0
    for n, walk in walks(args.stop):
        if n != 4 + 2 * count:
            raise ArithmeticError("missing or repeated row")
        count += 1
        compare(source, n, walk)
    if 2 * count + 2 != args.stop:
        raise ArithmeticError("incomplete walk transfer")


if __name__ == "__main__":
    main()
