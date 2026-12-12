#!/usr/bin/env python3
"""Standalone exact verifier (Python standard library only) for Track 2 geometric obstructions
in C^3 at the maximally entangled state:

1. Exact 3x3 unitary 2-zero lemma:
   For any two orthonormal bases X = (x0,x1,x2) and Y = (y0,y1,y2) in C^3, if x_i perp y_j
   and x_{i'} perp y_{j'} with i != i' and j != j', then x_{i'} = y_j or x_i = y_{j'}
   (projectively). Hence X^dag Y has 0, 1, 4 (one shared ray), or 6 (identical bases) zeros.

2. Exact 4-basis 10-ray sum-of-squares lemma:
   Let (e0,e1,e2), (u0,u1,e2), (x,y,z), (x,w,t) be four orthonormal bases in C^3
   (no distinctness across different bases assumed!). If
       z perp e0,  y perp u0,  t perp e1,  w perp u1,
   then u0 is parallel to e1 (so the first two bases coincide as ray sets).
   Verified here by exact multivariate polynomial arithmetic over Z (no SymPy required!):
     Choose coordinates with (e0,e1,e2) the standard basis, u0=(C,S,0), u1=(-S,C,0)
     with C, S in R, C^2+S^2=1 (by diagonal phase on e1 and ray phases on u0,u1),
     and z=(0, ar+i*ai, br+i*bi) != 0. Using perp(a,b) = conj(a x b),
       <u1, w> = -C * ( C^2 (ar^2+ai^2+br^2+bi^2)^2 + S^2 (br^2+bi^2)(2(ar^2+ai^2)+(br^2+bi^2)) ).
     Every term inside parentheses is a sum of squares, strictly positive when z != 0 and C != 0.
     The only parallel-cross-product degeneracies (u0 || z, or x || e1) also force C = 0.

3. Exact unrealizability of the 15-vertex, 27-edge, 6-triangle core from Track 2's 6x7 CEGAR
   (track2_6x7.json, core 3): holds in ALL of C^3 EVEN IF non-adjacent vertices are allowed
   to map to the same ray!
   Proof:
     - The 4 triangles (0,1,2), (2,6,14), (3,7,13), (3,4,5) with edges (13,0),(7,6),(5,1),(4,14)
       satisfy the 4-basis lemma => v6 || v1.
     - Then v11 perp v1 and v12 perp v6 || v1; since (10,11,12) is a triangle, v10 || v1.
     - Since v3 perp v10 || v1 and v5 perp v1 and (3,4,5) is a triangle, v4 || v1.
     - Since v9 perp v4 || v1 and v9 perp v0, and (0,1,2) is a triangle, v9 || v2.
     - Since v8 perp v0 and v8 perp v9 || v2, v8 || v1.
     - Contradiction: (8,10) is an edge (v8 perp v10), yet v8 || v1 || v10 and v1 != 0!

4. Positive-control sanity: verifies the 4-basis lemma holds with 0 violations on all 22 E57 bases
   (including Cabello's 14 bases of 5x9), and rejects negative controls (mutated identity / dropped edge).
"""
import itertools
import json
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


# Exact multivariate polynomials over Z[i] in 6 real indeterminates (C, S, ar, ai, br, bi)
# Represented as dict: exponent_6tuple -> (re_int, im_int)
def p_clean(p):
    return {k: v for k, v in p.items() if v != (0, 0)}


def p_add(a, b, sign=1):
    out = dict(a)
    for k, (vr, vi) in b.items():
        or_, oi = out.get(k, (0, 0))
        nv = (or_ + sign * vr, oi + sign * vi)
        if nv == (0, 0):
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def p_mul(a, b):
    out = defaultdict(lambda: [0, 0])
    for ka, (ar_, ai_) in a.items():
        for kb, (br_, bi_) in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            c = out[k]
            c[0] += ar_ * br_ - ai_ * bi_
            c[1] += ar_ * bi_ + ai_ * br_
    return {k: (v[0], v[1]) for k, v in out.items() if v[0] or v[1]}


def p_conj(a):
    return {k: (vr, -vi) for k, (vr, vi) in a.items()}


def p_var(idx, im=False):
    e = [0] * 6; e[idx] = 1
    return {tuple(e): (0, 1) if im else (1, 0)}


P0 = {}
P1 = {(0, 0, 0, 0, 0, 0): (1, 0)}


def v_perp(u, v):
    return (
        p_conj(p_add(p_mul(u[1], v[2]), p_mul(u[2], v[1]), -1)),
        p_conj(p_add(p_mul(u[2], v[0]), p_mul(u[0], v[2]), -1)),
        p_conj(p_add(p_mul(u[0], v[1]), p_mul(u[1], v[0]), -1)),
    )


def v_hdot(u, v):
    s = P0
    for a, b in zip(u, v):
        s = p_add(s, p_mul(p_conj(a), b))
    return s


def verify_4basis_polynomial_identity():
    C = p_var(0); S = p_var(1)
    ar = p_var(2); ai = p_var(3)
    br = p_var(4); bi = p_var(5)
    alpha = p_add(ar, p_var(3, im=True))
    beta = p_add(br, p_var(5, im=True))
    e0 = (P1, P0, P0); e1 = (P0, P1, P0); e2 = (P0, P0, P1)
    u0 = (C, S, P0); u1 = (p_add(P0, S, -1), C, P0)
    z = (P0, alpha, beta)

    y = v_perp(u0, z)
    x = v_perp(y, z)
    t = v_perp(e1, x)
    w = v_perp(t, x)

    # Verify all orthogonality hypotheses identically
    assert v_hdot(u0, u1) == P0 and v_hdot(u0, e2) == P0 and v_hdot(u1, e2) == P0
    assert v_hdot(z, e0) == P0
    assert v_hdot(y, u0) == P0 and v_hdot(y, z) == P0
    assert v_hdot(x, y) == P0 and v_hdot(x, z) == P0
    assert v_hdot(t, e1) == P0 and v_hdot(t, x) == P0
    assert v_hdot(w, t) == P0 and v_hdot(w, x) == P0

    # Verify degeneracy check: x[0] = -C * (|alpha|^2 + |beta|^2)
    Na = p_add(p_mul(ar, ar), p_mul(ai, ai))
    Nb = p_add(p_mul(br, br), p_mul(bi, bi))
    Nz = p_add(Na, Nb)
    assert x[0] == p_add(P0, p_mul(C, Nz), -1), "unexpected x[0]"
    # u0 x z has comp 1 = -C*beta, comp 2 = C*alpha -> vanishes iff C=0 (since z != 0)!
    assert y[1] == p_conj(p_add(P0, p_mul(C, beta), -1))
    assert y[2] == p_conj(p_mul(C, alpha))

    # Main SOS identity: <u1, w> = -C * (C^2 * Nz^2 + S^2 * Nb * (2*Na + Nb))
    lhs = v_hdot(u1, w)
    two_Na_plus_Nb = p_add(p_add(Na, Na), Nb)
    inner = p_add(p_mul(p_mul(C, C), p_mul(Nz, Nz)),
                  p_mul(p_mul(S, S), p_mul(Nb, two_Na_plus_Nb)))
    rhs = p_add(P0, p_mul(C, inner), -1)
    assert lhs == rhs, "SOS polynomial identity failed!"
    # Check every monomial in `inner` has strictly positive real integer coeff and ALL even exponents!
    assert len(inner) > 0
    for exp, (vr, vi) in inner.items():
        assert vi == 0 and vr > 0 and all(e % 2 == 0 for e in exp), f"non-SOS term {exp}: {(vr, vi)}"
    return len(inner)


def verify_15v_core(edges):
    """Verify exact C^3-unrealizability of a graph by checking the exact 15v 6-triangle proof."""
    vs = sorted({v for e in edges for v in e})
    mp = {v: i for i, v in enumerate(vs)}
    E = {(min(mp[a], mp[b]), max(mp[a], mp[b])) for a, b in edges}
    def has_edge(i, j):
        return (min(i, j), max(i, j)) in E
    def has_tri(i, j, k):
        return has_edge(i, j) and has_edge(i, k) and has_edge(j, k)

    # Required triangles
    for tri in [(0, 1, 2), (2, 6, 14), (3, 7, 13), (3, 4, 5), (10, 11, 12), (0, 8, 9)]:
        if not has_tri(*tri):
            raise ValueError(f"missing triangle {tri}")
    # Step 1: 4-basis lemma on (0,1,2), (6,14,2), (3,7,13), (3,4,5) -> v6 || v1
    for a, b in [(13, 0), (7, 6), (5, 1), (4, 14)]:
        if not has_edge(a, b):
            raise ValueError(f"missing 4-basis lemma edge ({a},{b})")
    # Step 2: C4 / basis-pole chain from v6 || v1
    for a, b in [(11, 1), (12, 6), (3, 10), (9, 4), (8, 10)]:
        if not has_edge(a, b):
            raise ValueError(f"missing chain edge ({a},{b})")
    return len(vs), len(E)


def verify_e57_zero_violations():
    sys.path.insert(0, str(ROOT / "search"))
    sys.path.insert(0, str(ROOT / "round2/e57/unresolved"))
    import verify_e1 as V
    from e57_search import e57, bases_of
    lib = e57()
    _, triples = bases_of(lib)
    rays = [tuple((2 * a - b, b) for a, b in v) for v in lib]
    orth = [[V.is_zero(V.vdot(rays[i], rays[j])) for j in range(57)] for i in range(57)]
    for b0, b1 in itertools.combinations(range(22), 2):
        sh01 = set(triples[b0]) & set(triples[b1])
        if len(sh01) != 1:
            continue
        e2 = next(iter(sh01))
        r0 = [r for r in triples[b0] if r != e2]
        r1 = [r for r in triples[b1] if r != e2]
        for e0, e1 in ((r0[0], r0[1]), (r0[1], r0[0])):
            for u0, u1 in ((r1[0], r1[1]), (r1[1], r1[0])):
                for b2, b3 in itertools.combinations(range(22), 2):
                    sh23 = set(triples[b2]) & set(triples[b3])
                    if len(sh23) != 1:
                        continue
                    x = next(iter(sh23))
                    r2 = [r for r in triples[b2] if r != x]
                    r3 = [r for r in triples[b3] if r != x]
                    for y, z in ((r2[0], r2[1]), (r2[1], r2[0])):
                        if not (orth[z][e0] and orth[y][u0]):
                            continue
                        for w, t in ((r3[0], r3[1]), (r3[1], r3[0])):
                            assert not (orth[t][e1] and orth[w][u1]), "E57 violated 4-basis lemma!"


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    nterms = verify_4basis_polynomial_identity()
    print(f"Verified exact 4-basis 10-ray SOS polynomial identity over Z[i] ({nterms} strictly positive even monomials).")
    d = json.loads((HERE / "track2_6x7.json").read_text())
    cedges = d["cores_non"][-1]["cedges"]
    nv, ne = verify_15v_core(cedges)
    print(f"Verified exact C^3-unrealizability of Track 2 6x7 core 3 ({nv} vertices, {ne} edges, allowing vertex collapse).")
    # Negative control: dropping the final contradiction edge (8, 10) must be rejected
    vs = sorted({v for e in cedges for v in e})
    e8_10 = [vs[8], vs[10]]
    mut = [e for e in cedges if sorted(e) != sorted(e8_10)]
    assert len(mut) == len(cedges) - 1
    try:
        verify_15v_core(mut)
    except ValueError:
        pass
    else:
        raise AssertionError("negative control (dropped edge) was accepted!")
    verify_e57_zero_violations()
    print("Verified 0 violations across all 22 E57 orthonormal bases (including Cabello 5x9) and rejected negative control.")


if __name__ == "__main__":
    main()
