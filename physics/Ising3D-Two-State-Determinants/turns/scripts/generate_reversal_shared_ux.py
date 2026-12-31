"""Build the ux=1 chart from the three displayed two-state matrices.

From the repository root run python3 -B turns/scripts/generate_reversal_shared_ux.py --check.
Pass --write to regenerate. Requires python-flint. No archived row files are used.
"""

import argparse
from pathlib import Path

from flint import fmpz_mpoly_ctx

S = fmpz_mpoly_ctx.get(("u", "x", "r", "b", "i"))
u, x, r, b, i = S.gens()
zero, one = S.constant(0), S.constant(1)
# The three matrices in the shared-eigenvalue normal form, in row order.
A = (u, one, 2 * r**2, x)
B = (zero, zero, 2 * r * b - i, b)
C = (zero, -one, 2 * r**2, 2 * r)
Z = {6: 11, 8: 125, 10: 1650, 12: 24044, 14: 372365, 16: 6019677, 18: 100505204}


def canonical(x, y, z, j):
    """Reduce by the signed permutations fixing the first positive ray."""
    if abs(j) == 1:
        return (x, *sorted((abs(y), abs(z))), j)
    if abs(j) == 2:
        return x, y if j == 2 else -y, abs(z), 2
    return x, z if j == 3 else -z, abs(y), 2


def mul(P, Q):
    a, b, c, d = P
    e, f, g, h = Q
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def step(h, j):
    return A if h == j else C if h == -j else B


def walks(stop):
    """Trace closed walks rooted at the first positive ray.

    For n edges, keep the product of the n−1 transition blocks grouped by
    endpoint and last ray. Symmetry identifies states whose continuations
    correspond bijectively. Thus we add products within an orbit and take
    all six possible continuations of a representative. Drop endpoints
    farther than stop−n from the origin. Only at the origin do we append
    the transition back to the first ray and take the trace.
    """
    front = {(1, 0, 0, 1): (one, zero, zero, one)}
    result = {}
    for n in range(2, stop + 1):
        nxt = {}
        while front:
            (x, y, z, h), p = front.popitem()
            bend = None
            for j in (1, -1, 2, -2, 3, -3):
                d = (
                    x + int(j == 1) - int(j == -1),
                    y + int(j == 2) - int(j == -2),
                    z + int(j == 3) - int(j == -3),
                )
                if sum(map(abs, d)) > stop - n:
                    continue
                key = canonical(*d, j)
                if abs(h) == abs(j):
                    v = mul(p, step(h, j))
                else:
                    if bend is None:
                        bend = mul(p, B)
                    v = bend
                if key in nxt:
                    v = tuple(a + b for a, b in zip(v, nxt[key]))
                nxt[key] = v
        front = nxt
        if n in Z or n == 4:
            total = zero
            for j in (1, -1, 2):
                p = front.get((0, 0, 0, j))
                if p is not None:
                    m = mul(p, step(j, 1))
                    total += m[0] + m[3]
            result[n] = total
    return result


def terms(f):
    return {tuple(map(int, m)): int(c) for m, c in f.to_dict().items()}


def coefficients():
    """Substitute u = 1/t, x = t, b = Et.

    In the raw rows, extract enough factors of b² to give r, i, b²
    total degree at least two. For the normalized rows substitute
    r = b²R, i = b²(I + 2bR), divide by b⁴ and subtract the fourth
    row multiplied by the target coefficient and power of y.
    """
    E, t, R, y, I = S.gens()
    P, H = {}, {}
    for n, f in walks(18).items():
        raw, scaled = {}, {}
        for (U, X, r, B, j), c in terms(f).items():
            a = max(2 - r - j, 0)
            key = (B - 2 * a, X + B - U - 2 * a, r, a, j)
            if min(key) < 0:
                raise ArithmeticError((n, key))
            raw[key] = raw.get(key, 0) + c
            p = B + 2 * r + 2 * j - 4
            key = (p, p + X - U, r, 0, j)
            if min(key) < 0:
                raise ArithmeticError((n, key))
            scaled[key] = scaled.get(key, 0) + c
        P[n] = raw
        H[n] = S.from_dict(scaled).compose(E, t, R, y, I + 2 * E * t * R)
    L = {n: terms(H[n] - Z[n] * H[4] * y ** (n // 2 - 2)) for n in Z}
    return P, L


def mon(v, c):
    return "⟨" + ",".join(map(str, [c, *v])) + "⟩"


def row(n, f):
    chunks = []
    text = ""
    terms = [mon(v, c) for v, c in sorted(f.items())]
    for k in range(0, len(terms), 100):
        name = n + "_" + str(k // 100)
        chunk = terms[k : k + 100]
        chunks.append(name)
        text += (
            f"private def {name} : List Mon := [\n  "
            + ",\n  ".join(", ".join(chunk[j : j + 4]) for j in range(0, len(chunk), 4))
            + "]\n\n"
        )
    return text + f"def {n} : List Mon := [" + ", ".join(chunks) + "].flatten\n\n"


# Weights for (EI, E, t, R, y, I), cutoff and selected degrees.
# A singleton tuple marks a strict bound. The first row uses (r,b²,i)
# in place of (R,y,I).
W = {
    "first": ((1, 0, (0,), 1, 1, 1), 2, [4, 6, 8, 10, 14, 18]),
    "pre": ((16, 0, 1, 8, (0,), 16), 2, [6]),
    "unit8": ((16, 0, 1, 8, 2, 16), 4, [8]),
    "unit14": ((16, 0, 1, 8, 2, 16), 10, [14]),
    "preNon": ((6, (0,), 1, 3, (0,), 3), 2, [6]),
    "small": ((6, (0,), 1, 3, (2,), 3), 6, [10, 14, 16]),
    "rescale": ((6, 3, 2, 3, (0,), 3), 4, [6]),
    "refine": ((6, 3, 2, 3, (4,), 3), 6, [6]),
    "bound": ((6, 3, 2, 3, (4,), 3), 12, [8, 10, 14, 16]),
    "strict": ((6, 3, 2, 3, (4,), 3), 16, [12, 14, 16]),
}


def trim(f, w, d):
    out = {}
    for m, c in sorted(f.items()):
        e, t, r, y, i = m
        k = min(e, i)
        a = (k, e - k, t, r, y, i - k)
        D = sum(n * (b[0] if isinstance(b, tuple) else b) for n, b in zip(a, w))
        strict = any(n and isinstance(b, tuple) for n, b in zip(a, w))
        if D < d:
            out[m] = c
        elif D == d and not strict and c % 3:
            out[m] = c % 3
    return out


header = """import Turns.ReversalSharedUxWeight

/-!
# Concrete weight tests for ux = 1

The six P rows take inputs (E,θ,r,b²,i). The six L rows take inputs
(E,θ,R,y,I) after division by b⁴ and the shift I ↦ I+2bR.
Lean verifies each leading form from the full integer table using the
ultrametric theorem `discard`. Identifying those tables with the original
matrix traces is separate from this calculation.
-/
namespace Turns.Reversal.Shared.Ux
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

"""


def form(t):
    def term(v, c):
        z = []
        for a, n in zip("etryi", v):
            if n:
                z.append("x." + a + ("^" + str(n) if n > 1 else ""))
        return " * ".join(([str(c)] if c != 1 or not z else []) + z)

    return " + ".join(term(v, c) for v, c in t.items()) or "0"


def script(V, L):
    s = header
    for k, F in [("P", V), ("L", L)]:
        for n, f in F.items():
            if (
                k == "P"
                and n not in [4, 6, 8, 10, 14, 18]
                or k == "L"
                and n not in [6, 8, 10, 12, 14, 16]
            ):
                continue
            s += row(k + str(n), f)
    s += "variable {K : Type*} [NormedField K] [IsUltrametricDist K]\n\n"
    for name, (w, d, rows) in W.items():
        WN = "w" + name
        s += (
            f"def {WN} : Weight := ⟨"
            + ", ".join(
                ("⟨" + str(b[0]) + ",true⟩")
                if isinstance(b, tuple)
                else ("⟨" + str(b) + ",false⟩")
                for b in w
            )
            + "⟩\n\n"
        )
        k = "P" if name == "first" else "L"
        for n in rows:
            r = k + str(n)
            nm = name + str(n)
            t = trim((V if k == "P" else L)[n], w, d)
            A = "[" + ", ".join(mon(v, c) for v, c in t.items()) + "]"
            forms = form(t)
            tail = (
                "; ring"
                if nm
                not in (
                    "first6",
                    "first18",
                    "preNon6",
                    "small14",
                    "small16",
                    "rescale6",
                    "refine6",
                )
                else ""
            )
            s += f"""private theorem check_{nm} :
    {r}.filterMap (Mon.keep {WN} {d}) = {A} := by
  decide +kernel

theorem {nm} {{s : ℝ}} (hs : 0 < s) (hs1 : s < 1) (h₃ : ‖(3 : K)‖ < 1)
    {{x : X K}} (h : Good s x {WN}) :
    ‖eval x {r} - ({forms})‖ < s ^ {d} := by
  have he := discard hs hs1 h₃ h {d} {r}
  rw [check_{nm}] at he
  have heq : eval x {A} = ({forms}) := by
    norm_num [eval, Mon.eval, Mon.bare]{tail}
  rwa [heq] at he

"""
    s += """omit [IsUltrametricDist K] in
theorem zero_P4 (x : X K) (hr : x.r = 0) (hi : x.i = 0) (hb : x.y = 0) :
    eval x P4 = 0 := by
  simp [P4, P4_0, eval, Mon.eval, Mon.bare, hr, hi, hb]

"""
    return s + "end Turns.Reversal.Shared.Ux\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--write", action="store_true")
    args = parser.parse_args()
    V, L = coefficients()
    raw = (
        """import Turns.ReversalSharedUxWeight

/-! # The degree 12 and 16 rows needed after the first comparison -/
namespace Turns.Reversal.Shared.Ux
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

"""
        + row("P12", V[12])
        + row("P16", V[16])
        + "end Turns.Reversal.Shared.Ux\n"
    )
    for stem, text in [("Data", script(V, L)), ("Raw", raw)]:
        dest = (
            Path(__file__).resolve().parents[1]
            / "Turns"
            / ("ReversalSharedUx" + stem + ".lean")
        )
        if args.check:
            if dest.read_text() != text:
                raise ArithmeticError(f"Mismatch at {dest}")
            print(f"Verified {dest.name}")
        else:
            dest.write_text(text)
            print(f"Wrote {dest.name}")


if __name__ == "__main__":
    main()
