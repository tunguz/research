"""Generate the ub = 1 chart directly from the axis determinant in shared.tex.

    python3 -B turns/scripts/generate_reversal_shared_ub.py --check

With --write this replaces ReversalSharedUbData.lean. Requires python-flint.
No tabulated walks, pressure coefficients or data from the ux chart are used.
The Lean proof checks the initial forms and the subsequent arithmetic. This
script records how the input moment polynomials are obtained.
"""

import argparse
from functools import cache
from math import comb, factorial
from pathlib import Path

from flint import fmpz_mpoly_ctx

OUTPUT = Path(__file__).resolve().parents[1] / "Turns" / "ReversalSharedUbData.lean"

# u=1/t, x=d*t, b=t, i=j+2*t*r. The chart parameter t denotes theta,
# while the formal moment variable is called T.
S = fmpz_mpoly_ctx.get(("d", "t", "r", "j", "U", "Z", "X"))
d, t, r, j, U, Z, X = S.gens()
G = fmpz_mpoly_ctx.get(("d", "t", "r", "j", "T"))


def truncate(f, stop):
    """U starts in degree one, Z and X in degree two."""
    return S.from_dict({m: c for m, c in f.to_dict().items() if m[4] + 2*m[5] + 2*m[6] <= stop})


@cache
def axis(a, b):
    """CT of U^a Z^b divided by T^(a+2b), as a polynomial in uT.

    A nonzero power p of z*omega can be taken positive by z inversion.
    Its numerator contributes z^(2p-i) (-uT)^i. The exponent c from
    the reciprocal denominator is fixed by the constant-term condition.
    """
    out = {}
    for k in range(b + 1):
        p = abs(b - 2*k)
        h = comb(b, k)
        if not p:
            if a % 2 == 0:
                out[0] = out.get(0, 0) + h * comb(a, a//2)
            continue
        for i in range(p + 1):
            for ell in range(a + 1):
                c = 2*ell - a - 2*p + i
                if c >= 0:
                    coeff = h * comb(a, ell) * comb(p, i) * (-1)**i * comb(p-1+c, c)
                    out[i+c] = out.get(i+c, 0) + coeff
    return out


def constant_term(f, stop):
    out = {}
    for (D, theta, R, J, a, b, x), v in f.to_dict().items():
        for power, c in axis(int(a), int(b)).items():
            n = a + 2*b + 2*x + power
            if n > stop:
                continue
            assert theta >= power
            key = (D, theta - power, R, J, n)
            out[key] = out.get(key, 0) + c * int(v)
    return G.from_dict(out)


def group_by_order(f):
    bins = {}
    for m, value in f.to_dict().items():
        bins.setdefault(int(m[-1]), {})[m] = value
    return {n: G.from_dict(v) for n, v in bins.items()}


def derive(stop=36):
    # S_axis = 1 - h, V = g / S_axis. The D_u factors have zero CT logarithm.
    h = d*t*U - d**2*t**2*X + 2*r**2*Z
    g = t*U - 2*d*t**2*X + 2*(j + 2*t*r)*X - j*Z
    den = factorial(stop)
    powers = [S.constant(1)]
    log = S.constant(0)
    for n in range(1, stop+1):
        powers.append(truncate(h * powers[-1], stop))
        log += powers[-1] * (den // n)
    result = 3 * constant_term(log, stop)

    # The three axes factor after expansion. Record CT(V^n) by T-degree.
    bins = [group_by_order(G.constant(1))]
    numerator = S.constant(1)
    for n in range(1, stop//2+1):
        numerator = truncate(numerator * g, stop)
        reciprocal = sum(powers[k] * comb(n-1+k, k) for k in range(stop+1-n))
        bins.append(group_by_order(constant_term(truncate(numerator * reciprocal, stop), stop)))

    # -log(1 - V1*V2 - V2*V3 - V3*V1 - 2*V1*V2*V3).
    weights = {}
    for n in range(1, stop//2+1):
        for e in range(min(n, stop-2*n)+1):
            for a in range(n-e+1):
                for b in range(n-e-a+1):
                    c = n-e-a-b
                    key = tuple(sorted((a+b+e, b+c+e, c+a+e)))
                    ways = comb(n, e) * comb(n-e, a) * comb(n-e-a, b)
                    weights[key] = weights.get(key, 0) + den // n * ways * 2**e

    @cache
    def pair(a, b, k):
        return sum(bins[a][m] * bins[b][k-m] for m in bins[a] if k-m in bins[b])

    for (a, b, c), weight in weights.items():
        for m, factor in bins[a].items():
            terms = sum(pair(c, b, k) for k in range(0, stop-m+1, 2))
            result += terms * factor * weight

    # Extract n/6 times the order n coefficient of -CT log det.
    moments = {n: {} for n in range(4, stop+1, 2)}
    for (*m, n), value in result.to_dict().items():
        q, remainder = divmod(int(n) * int(value), 6 * den)
        assert not remainder
        moments[int(n)][tuple(map(int, m))] = q
    return moments


def bits(term):
    (D, theta, R, J), c = term
    assert max(D, theta, R, J) < 64 and abs(c) < 2**102
    return D + 64*theta + 4096*R + 262144*J + 16777216*(2*abs(c) + (c < 0))


def degree(m):
    _, theta, R, J = m
    return theta + 3*R + 6*J


def lean_list(terms):
    strings = (f"⟨{c},{D},{theta},{R},0,{J}⟩" for (D, theta, R, J), c in terms)
    return "[" + ",".join(strings) + "]"


HEADER = """import Turns.ReversalSharedUxWeight

/-! Full shared moment rows after the unit-b substitution.
A 128-bit word stores six bits for each exponent (D, t, r, j),
one sign bit, then the magnitude. Each chunk starts with its low word. -/
namespace Turns.Reversal.Ub
open Shared.Ux (Mon Weight)
set_option maxRecDepth 200000
set_option Elab.async false
set_option maxHeartbeats 100000000

def w : Weight := ⟨⟨6,true⟩,⟨0,true⟩,⟨1,false⟩,⟨3,false⟩,⟨0,false⟩,⟨6,false⟩⟩

def unpack (q : ℕ) : Mon :=
  ⟨if (q >>> 24) % 2 = 0 then ↑(q >>> 25) else -↑(q >>> 25),
    q % 64, (q >>> 6) % 64, (q >>> 12) % 64, 0, (q >>> 18) % 64⟩

def chunk : ℕ → ℕ → List Mon
  | 0, _ => []
  | n+1, a => unpack (a % 340282366920938463463374607431768211456) :: chunk n (a >>> 128)

def chunks (ns : List ℕ) : List Mon := ns.flatMap (chunk 32)

"""


def generate(moments):
    lines = []
    for n, terms in moments.items():
        low = sorted((m, c) for m, c in terms.items() if degree(m) <= 12)
        high = sorted((m, c) for m, c in terms.items() if degree(m) > 12)
        # Keep the head unpacked and move the short tail there as well.
        k = len(high) % 32
        low.extend(high[:k])
        high = high[k:]
        cut = [
            (m, c if degree(m) < 12 else c % 3)
            for m, c in low
            if degree(m) < 12 or (degree(m) == 12 and m[0] == 0 and c % 3)
        ]
        words = [
            sum(bits(term) << (128 * i) for i, term in enumerate(high[k:k+32]))
            for k in range(0, len(high), 32)
        ]
        lines.append(f"def p{n}head : List Mon := {lean_list(low)}")
        lines.append(f"def p{n}cut : List Mon := {lean_list(cut)}")
        data = ",\n".join(f"  0x{word:x}" for word in words)
        lines.append(f"def p{n}words : List ℕ := [\n{data}]")
        lines.append(f"def p{n} : List Mon := p{n}head ++ chunks p{n}words")
        lines.append(
            f"theorem check{n} : p{n}.filterMap (Mon.keep w 12) = p{n}cut := by decide +kernel"
        )
    lines.append("end Turns.Reversal.Ub")
    return HEADER + "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--write", action="store_true")
    args = parser.parse_args()
    moments = derive()
    expected = generate(moments)
    if args.check:
        if OUTPUT.read_text() != expected:
            raise SystemExit(f"{OUTPUT} disagrees with the axis calculation")
        print(f"{len(moments)} rows checked, {sum(map(len, moments.values()))} terms")
    else:
        OUTPUT.write_text(expected)


if __name__ == "__main__":
    main()
