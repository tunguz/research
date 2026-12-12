#!/usr/bin/env python3
"""Step 3 (upper bound, exact arithmetic): re-check the 12 cover POVMs of
step 1 in exact arithmetic over Q(w), w = exp(2 pi i/3) (w^2 = -1 - w).
Rays are scaled by sqrt(3) (Fourier copies) so all entries lie in Z[w];
z = exp(2 pi i/6) = 1 + w.  Special lines v = conj(a x b) are exact in Z[w].
For each column: the support lines and coefficients come from the float
decomposition (step-1 method), coefficients rationalised, then
  * sum_j c_j v_j v_j^H / (v_j^H v_j) == I exactly, all c_j > 0;
  * the words excluded by the POVM are recomputed from exact incidences
    (v_j^H a == 0 in Z[w]);  column subset of excluded set; union = all words.
Label: exact (rational / Z[w] arithmetic) for the 12-setting construction."""
import json, sys, os, itertools
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c3lib as L


class Qw:
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(s, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return Qw(s.a + o.a, s.b + o.b)

    __radd__ = __add__

    def __sub__(s, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return Qw(s.a - o.a, s.b - o.b)

    def __neg__(s):
        return Qw(-s.a, -s.b)

    def __mul__(s, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return Qw(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a - s.b * o.b)

    __rmul__ = __mul__

    def conj(s):
        return Qw(s.a - s.b, -s.b)

    def iszero(s):
        return s.a == 0 and s.b == 0

    def __eq__(s, o):
        o = o if isinstance(o, Qw) else Qw(o)
        return s.a == o.a and s.b == o.b

    def __complex__(s):
        w = complex(-0.5, 3 ** 0.5 / 2)
        return complex(float(s.a)) + float(s.b) * w


W = Qw(0, 1)
Z6 = Qw(1, 1)


def pw(x, k):
    r = Qw(1)
    for _ in range(k):
        r = r * x
    return r


def exact_rays():
    rays = [[Qw(1 if i == k else 0) for i in range(3)] for k in range(3)]
    for e in L.S_EXP:
        for j in range(3):
            rays.append([pw(Z6, e[0] % 6), pw(Z6, e[1] % 6) * pw(W, j % 3), pw(Z6, e[2] % 6) * pw(W, (2 * j) % 3)])
    return rays


def cross_conj(a, b):
    c = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
    return [x.conj() for x in c]


def herm_inner(u, v):           # u^H v
    s = Qw(0)
    for x, y in zip(u, v):
        s = s + x.conj() * y
    return s


if __name__ == '__main__':
    g = L.Geometry()
    R = exact_rays()
    # float/exact consistency of rays (up to the sqrt3 scaling and phase)
    for s, a in enumerate(g.rays):
        ae = np.array([complex(x) for x in R[s]])
        assert abs(abs(np.vdot(a, ae / np.linalg.norm(ae))) - 1) < 1e-12
    # exact orthonormality of Alice bases (orthogonality)
    for x in range(6):
        for o1, o2 in itertools.combinations(range(3), 2):
            assert herm_inner(R[3 * x + o1], R[3 * x + o2]).iszero()
    # exact lines: for each float line take two incident rays
    EL = []
    for j, v in enumerate(g.lines):
        s1, s2 = g.incid[j][:2]
        ve = cross_conj(R[s1], R[s2])
        vf = np.array([complex(x) for x in ve])
        assert abs(abs(np.vdot(v, vf / np.linalg.norm(vf))) - 1) < 1e-12
        inc = [s for s in range(18) if herm_inner(ve, R[s]).iszero()]
        assert inc == sorted(int(t) for t in g.incid[j]), (j, inc, g.incid[j])
        EL.append(ve)
    cg = json.load(open(os.path.join(L.FAM, 'data', 't1cg_mubF6_s5_000-001-002-004-010.json')))
    masks = [int(h, 16) for h in cg['int_cover_hex']]
    Wd = g.words
    union = set()
    out = {'columns': []}
    for k, x in enumerate(masks):
        mb = g.from_int(x)
        E = g.gens_containing(mb)
        dist, Ls, c, Ps, Xs = g.decomposition(E)
        assert not Ps or all(np.abs(X).max() < 1e-7 for X in Xs)
        supp = [(j, cj) for j, cj in zip(Ls, c) if cj > 1e-7]
        coef = [(j, Fr(float(cj)).limit_denominator(1000)) for j, cj in supp]
        # exact identity sum c_j v v^H / (v^H v) == I
        S = [[Qw(0) for _ in range(3)] for _ in range(3)]
        for j, cj in coef:
            v = EL[j]
            nv = herm_inner(v, v)
            assert nv.b == 0 and nv.a > 0
            for p in range(3):
                for q in range(3):
                    S[p][q] = S[p][q] + v[p] * v[q].conj() * Qw(cj / nv.a)
        is_I = all(S[p][q] == Qw(1 if p == q else 0) for p in range(3) for q in range(3))
        # exact exclusion
        ann = [set(s for s in range(18) if herm_inner(EL[j], R[s]).iszero()) for j, _ in coef]
        excl = set()
        for i, wd in enumerate(Wd):
            slots = {3 * xx + o for xx, o in enumerate(wd)}
            if all(slots & A for A in ann):
                excl.add(i)
        col = set(int(i) for i in np.where(mb)[0])
        union |= excl
        rec = {'col': k, 'size': len(col), 'lines': [int(j) for j, _ in coef],
               'coefficients': [str(cj) for _, cj in coef], 'all_positive': all(cj > 0 for _, cj in coef),
               'sum_equals_I_exactly': is_I, 'excluded_exact': len(excl), 'column_subset_of_excluded': col <= excl}
        out['columns'].append(rec)
        print(json.dumps(rec), flush=True)
    out['union_exact_is_all_729'] = (len(union) == 729)
    out['label'] = 'exact (Z[w] arithmetic); POVMs found numerically, verified exactly'
    print(json.dumps({'union_exact_is_all_729': out['union_exact_is_all_729']}))
    json.dump(out, open('step3_exact_cover.json', 'w'), indent=1)
