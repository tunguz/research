"""Rebuild the unit-b tropical inputs and exact infeasibility certificate.

    python3 -B turns/scripts/generate_reversal_shared_ub_tree.py --check

Requires python-flint and NumPy. Use --write to replace the two generated
Lean files. The search computes extreme rays of open cones and splits on
the sign of differences of potentially minimal terms. It then discards
the rays, retaining only the split forms and small integer certificates.
Lean verifies every leaf directly, independently of this search.
"""

import argparse
import textwrap
from fractions import Fraction
from io import StringIO
from math import lcm
from pathlib import Path

import numpy as np

from generate_reversal_shared_ub import derive

OUTPUT = Path(__file__).resolve().parents[1] / "Turns"
Z = {4: 1, 6: 11, 8: 125, 10: 1650, 12: 24044, 14: 372365, 16: 6019677, 18: 100505204}


def order(c):
    """Three-adic order of a nonzero integer."""
    assert c
    n = 0
    while c % 3 == 0:
        n += 1
        c //= 3
    return n


def reduce_inputs():
    moments = derive(18)
    result = {}
    for n in [*Z, 99]:
        degrees = [n] if n != 99 else [12, 16]
        coefficients = {}
        for k in degrees:
            for m, c in moments[k].items():
                coefficients[m] = coefficients.get(m, 0) + c
        terms = [(*m, order(c), 0, 0) for m, c in coefficients.items() if c]
        frontier = []
        for u in sorted(terms, key=sum):
            if not any(all(a <= b for a, b in zip(v, u)) for v in frontier):
                frontier.append(u)
        frontier.extend((0, 0, 0, 0, order(Z[k]), 1, k//2-2) for k in degrees)
        result[n] = sorted(frontier)
    return result


def children(v, a, q):
    """Open positive, negative and zero sections, given rays v and facets a.

    Two extreme rays are adjacent precisely when no other generator
    belongs to their common active facets. Only adjacent pairs crossing
    the hyperplane contribute new extreme rays.
    """
    assert int(np.abs(v).max()) < 2**26 and int(np.abs(a).max()) < 2**12
    values = v @ q
    assert values.min() < 0 < values.max() and int(np.abs(values).max()) < 2**35
    incidence = v @ a.T > 0
    assert (v @ a.T >= 0).all()
    zero = v[values == 0]
    extra = []
    for i in np.nonzero(values > 0)[0]:
        for j in np.nonzero(values < 0)[0]:
            if np.sum(np.all(~incidence | (incidence[i] | incidence[j]), axis=1)) != 2:
                continue
            h = values[i]*v[j] - values[j]*v[i]
            extra.append(h // np.gcd.reduce(np.abs(h)))
    if extra:
        zero = np.vstack([zero, *extra])
    assert len(zero)
    return np.vstack([zero, v[values > 0]]), np.vstack([zero, v[values < 0]]), zero


def minimal(v, row):
    """Equivalence classes of possible minima on the relative interior."""
    m, idx, counts = np.unique(row @ v.T, axis=0, return_index=True, return_counts=True)
    dominated = np.all(m[:, None, :] >= m[None, :, :], axis=2) & ~np.eye(len(m), dtype=bool)
    keep = ~np.any(dominated, axis=1)
    return idx[keep], counts[keep]


def decision(v, rows):
    best, choice = None, None
    for k, row in enumerate(rows):
        idx, counts = minimal(v, row)
        single = [i for i, c in zip(idx, counts) if c == 1]
        if not single:
            continue
        if len(idx) == 1:
            return k, int(single[0])
        score = len(idx) + 2*(len(idx)-len(single))
        if best is not None and score >= best:
            continue
        best = score
        if len(single) < 2:
            single.extend(i for i in idx if i not in single)
        choice = tuple(map(int, row[single[0]] - row[single[1]]))
    if choice is None:
        raise ValueError(f"Unexpected simultaneous balance on rays {v}")
    return choice


def decomposition(v, a, equations):
    """Create a witness builder for one cone.

    Subtract a positive facet multiple until the form vanishes on every
    ray, clearing denominators as we go. The remainder must lie in the
    span of the active equations. Use exact elimination in dimension seven.
    """
    values = a @ v.T
    assert np.all(values >= 0)

    def mask(seq):
        return sum(1 << i for i, x in enumerate(seq) if x)

    supports = [mask(row) for row in values]
    priorities = [i for i in range(len(a)) if supports[i]]
    priorities.sort(key=lambda i: -supports[i].bit_count())
    basis = []
    for k, row in enumerate(equations):
        x = [Fraction(int(w)) for w in row]
        x.extend(Fraction(i == k) for i in range(len(equations)))
        for i, u in basis:
            x = [z - x[i]*w for z, w in zip(x, u)]
        i = next(i for i, z in enumerate(x[:7]) if z)
        basis.append((i, [z/x[i] for z in x]))

    def solve_form(q):
        projected = list(map(int, q @ v.T))
        support = mask(projected)
        assert support and min(projected) >= 0
        residual = list(map(int, q))
        scale = 1
        pos = {}
        while support:
            k = next(k for k in priorities if supports[k] & support == supports[k])
            factor = min(Fraction(m, int(n)) for m, n in zip(projected, values[k]) if n)
            f, b = factor.numerator, factor.denominator
            scale *= b
            pos = {k0: c*b for k0, c in pos.items()}
            pos[k] = f
            projected = [x*b - int(u)*f for x, u in zip(projected, values[k])]
            residual = [x*b - int(u)*f for x, u in zip(residual, a[k])]
            support = mask(projected)
            assert min(projected) >= 0
        rem = list(map(Fraction, residual)) + [Fraction(0)] * len(equations)
        for k, u in basis:
            rem = [z - rem[k]*x for z, x in zip(rem, u)]
        assert rem[:7] == [0]*7
        eq = {k: -v for k, v in enumerate(rem[7:]) if v}
        b = lcm(*(v.denominator for v in eq.values()))
        scale *= b
        pos = {i: w*b for i, w in pos.items()}
        eq = {i: int(w*b) for i, w in eq.items()}
        assert pos and min(pos.values()) > 0
        for j in range(7):
            lhs = scale*int(q[j])
            rhs = sum(int(a[k, j])*z for k, z in pos.items())
            rhs += sum(int(equations[k][j])*z for k, z in eq.items())
            assert lhs == rhs
        return scale, list(pos.items()), list(eq.items())

    return solve_form


def solve(rows, v, a, equations):
    branch = decision(v, rows)
    if len(branch) == 2:
        k, i = branch
        decompose = decomposition(v, a, equations)
        certs = [decompose(row - rows[k][i]) if u != i else None for u, row in enumerate(rows[k])]
        return k, i, certs
    q = np.array(branch, dtype=np.int64)
    pos, neg, zero = children(v, a, q)
    return (
        branch,
        solve(rows, pos, np.vstack([q, a]), equations),
        solve(rows, neg, np.vstack([-q, a]), equations),
        solve(rows, zero, a, [q, *equations]),
    )


def bits(witness):
    if witness is None:
        return 0
    k, pos, eq = witness
    assert 1 <= k < 1024 and 1 <= len(pos) <= 7 and len(pos)+len(eq) <= 7
    result = k + ((len(pos)-1) << 10) + (len(eq) << 13)
    entries = [(i, q-1) for i, q in pos] + [(i, q+1024) for i, q in eq]
    for i, (idx, c) in enumerate(entries):
        assert 0 <= idx < 32 and 0 <= c < 2048
        result += (idx + 32*c) << (16+16*i)
    return result


def vec(q):
    return "⟨" + ",".join(map(str, q)) + "⟩"


def context(a):
    return "[" + ",".join(map(vec, a)) + "]"


def leaves(tree):
    return 1 if len(tree) == 3 else sum(leaves(u) for u in tree[1:])


def terms(tree):
    if len(tree) == 3:
        k, i, witnesses = tree
        n = sum(bits(x) << (128*j) for j, x in enumerate(witnesses))
        return f"(.leaf {k} {i} 0x{n:x})"
    return "(.split " + vec(tree[0]) + "\n    " + "\n    ".join(terms(u) for u in tree[1:]) + ")"


def emit(f, tree, a, e, name):
    """Check subtrees independently to bound memory usage."""
    theorem = f"private theorem {name}ok : verify inputs {name} {context(a)} {context(e)} = true"
    if leaves(tree) <= 70:
        print(f"private def {name} : Proof :=\n    {terms(tree)}", file=f)
        print(theorem + " := by decide +kernel\n", file=f)
        return
    q = tree[0]
    emit(f, tree[1], [q, *a], e, name+"p")
    emit(f, tree[2], [[-x for x in q], *a], e, name+"n")
    emit(f, tree[3], a, [q, *e], name+"z")
    print(f"private def {name} : Proof := .split {vec(q)} {name}p {name}n {name}z", file=f)
    print(theorem + " := by", file=f)
    print(f"  exact combine {name}pok {name}nok {name}zok\n", file=f)


def lean_inputs(data):
    out = StringIO()
    print("""import Turns.ReversalSharedUbLinear

/-! Reduced linear forms for the even moments of orders 4 through 18,
followed by the sum of the moments of orders 12 and 16.
`ReversalSharedUbInputsProof` checks each reduction against the full polynomials. -/

namespace Turns.Reversal.Ub.Trop
""", file=out)
    for n, vectors in data.items():
        print(f"def input{n} : List Lin :=", file=out)
        text = "[" + ", ".join(map(vec, vectors)) + "]"
        print(textwrap.fill(text, width=99, initial_indent="  ", subsequent_indent="   ") + "\n", file=out)
    names = ", ".join(f"input{n}" for n in data)
    print(f"def inputs : List (List Lin) :=\n  [{names}]", file=out)
    print("\nend Turns.Reversal.Ub.Trop", file=out)
    return out.getvalue()


def lean_tree(data):
    # Initial strict inequalities D, T, R, J, G, F, F+7Y > 0.
    # F and F+7Y follow from the pressure targets at orders 4 and 18.
    rays = np.eye(7, dtype=np.int64)
    rays[5] = [0, 0, 0, 0, 0, 7, -1]
    normals = np.eye(7, dtype=np.int64)
    normals[6] = [0, 0, 0, 0, 0, 1, 7]
    root = normals.tolist()
    rows = [np.array(values, dtype=np.int64) for values in data.values()]
    tree = solve(rows, rays, normals, [])
    out = StringIO()
    print("""import Turns.ReversalSharedUbVerify

/-! The sign tree for orders 4 through 18.
Every leaf is checked by reduction in the Lean kernel. -/
namespace Turns.Reversal.Ub.Trop
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option Elab.async false

private theorem combine {q : Lin} {a e : List Lin} {x y z : Proof}
    (hx : verify inputs x (q::a) e = true)
    (hy : verify inputs y (q.neg::a) e = true)
    (hz : verify inputs z a (q::e) = true) :
    verify inputs (.split q x y z) a e = true := by
  change (verify inputs x (q::a) e && verify inputs y (q.neg::a) e &&
    verify inputs z a (q::e)) = true
  rw [hx,hy,hz]
  rfl
""", file=out)
    emit(out, tree, root, [], "pr")
    print(f"def roots : List Lin := {context(root)}\n", file=out)
    print("""theorem root_unsat {p : Pt} (hp : Pos p) (hs : Positive p roots)
    (hb : ∀ l ∈ inputs, Balanced p l) : False :=
  sound hp hb pr hs (by simp [Vanish] : Vanish p []) prok

end Turns.Reversal.Ub.Trop""", file=out)
    return out.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = reduce_inputs()
    for name, build in (("Inputs", lean_inputs), ("Tree", lean_tree)):
        target = OUTPUT / f"ReversalSharedUb{name}.lean"
        content = build(data)
        if args.check:
            if target.read_text() != content:
                raise SystemExit(f"{target} disagrees with regenerated {name}")
            print(f"{target.name} verified")
        else:
            target.write_text(content)


if __name__ == "__main__":
    main()
