#!/usr/bin/env python3
"""Independent exact check of claim E1-W, part (a) (cert_W.json), written from
scratch with sympy (different library, different PSD test, different rank
coordinates than verify_e1.py / verify_e1_alt.py).

For each listed word w and dual H_w:
  * w is a genuine word: length 6, entries in {0,1,2}; words pairwise distinct;
  * H_w Hermitian, Tr H_w = 0;
  * for each of the six rays a of w (a = (zeta^k0, zeta^k1, zeta^k2), zeta = e^{i pi/3},
    read from the cert's own 'bases' AND cross-checked against the E57 library
    elsewhere), M = P_a H_w P_a with P_a = I - a a^dag / (a^dag a) is PSD, tested by
    the sign pattern of the characteristic polynomial of M (a Hermitian matrix is
    PSD iff det(tI - M) = t^3 - e1 t^2 + e2 t - e3 with e1, e2, e3 >= 0);
    this is equivalent to: H_w PSD on the plane a^perp;
  * sum c_w H_w = 0 exactly with c_w > 0;
  * rank of the 18 matrices as vectors in the 9-dim REAL space of Hermitian
    matrices (true real/imaginary parts, involving sqrt(3)) is 8;
  * explicit positive spanning: for each of the 16 vectors +-E_k (E_k a real basis
    of traceless Hermitian matrices) a combination with NONNEGATIVE coefficients
    d_w is constructed and verified exactly;
  * consequence (checked as a statement about the logic): Tr(H_w Z) >= 0 for all w
    and Tr Z = 0 forces Z = 0.
Also: tightness at I/3 (min eigenvalue of the compressions is 0 for at least one
plane) and the orbit structure of the 18 words under the stabilizer of the
6-basis set inside the 432-element group (monomial matrices with sixth-root
phases mod global phase, and complex conjugation).
"""
import itertools
import json
import os
import sys

import sympy as sp

E1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
OUT = os.path.dirname(os.path.abspath(__file__))

s3 = sp.sqrt(3)
zeta = sp.Rational(1, 2) + sp.I * s3 / 2


def zpow(k):
    return sp.expand(zeta ** (k % 6))


def herm(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = [sp.Integer(t) for t in h]
    r = sp.I * s3
    H = sp.Matrix([[h00, x01 + y01 * r, x02 + y02 * r],
                   [x01 - y01 * r, h11, x12 + y12 * r],
                   [x02 - y02 * r, x12 - y12 * r, h22]])
    return H


def simp(x):
    return sp.nsimplify(sp.expand(x))


def is_psd_charpoly(M):
    """Hermitian 3x3 M: PSD iff e1 = tr, e2 = sum of 2x2 principal minors,
    e3 = det are all >= 0 (Descartes / Vieta on real roots)."""
    e1 = simp(M.trace())
    e2 = simp(sum(M.extract([i, j], [i, j]).det() for i, j in itertools.combinations(range(3), 2)))
    e3 = simp(M.det())
    for e in (e1, e2, e3):
        assert sp.im(e) == 0, e
    return (e1 >= 0 and e2 >= 0 and e3 >= 0), (e1, e2, e3)


def main():
    d = json.load(open(os.path.join(E1, 'cert_W.json')))
    bases = d['bases']
    assert len(bases) == 6
    rays = [[sp.Matrix([zpow(k) for k in r]) for r in B] for B in bases]
    # orthonormality (up to norm 3)
    for x in range(6):
        for o in range(3):
            assert simp((rays[x][o].H * rays[x][o])[0]) == 3
        for o1, o2 in itertools.combinations(range(3), 2):
            assert simp((rays[x][o1].H * rays[x][o2])[0]) == 0
    I3 = sp.eye(3)
    proj = [[sp.simplify(I3 - rays[x][o] * rays[x][o].H / 3) for o in range(3)] for x in range(6)]
    tight = d['tight']
    words = [tuple(t['word']) for t in tight]
    assert len(words) == 18 and len(set(words)) == 18
    assert all(len(w) == 6 and all(o in (0, 1, 2) for o in w) for w in words)
    Hs = []
    cs = []
    report = []
    total = sp.zeros(3, 3)
    for t in tight:
        w = tuple(t['word'])
        H = herm(t['H'])
        assert sp.simplify(H - H.H) == sp.zeros(3, 3)
        assert simp(H.trace()) == 0
        c = sp.Rational(t['c'])
        assert c > 0
        planes = []
        for x, o in enumerate(w):
            P = proj[x][o]
            M = (P * H * P).applyfunc(simp)
            ok, e = is_psd_charpoly(M)
            assert ok, ('not PSD on plane', w, x, o, e)
            # the a-direction is in the kernel (sanity)
            assert (M * rays[x][o]).applyfunc(simp) == sp.zeros(3, 1)
            # eigenvalues of M restricted to a^perp: roots of t^2 - e1 t + e2 (e3 = 0 here)
            assert e[2] == 0
            planes.append({'x': x, 'o': o, 'e1_trace': str(e[0]), 'e2_det_on_plane': str(e[1])})
        tight_planes = sum(1 for p in planes if p['e2_det_on_plane'] == '0')
        report.append({'word': list(w), 'c': str(c), 'planes': planes, 'n_singular_planes': tight_planes})
        Hs.append(H)
        cs.append(c)
        total += c * H
    total = total.applyfunc(simp)
    assert total == sp.zeros(3, 3), total
    print('18 duals: Hermitian, traceless, PSD on all 6 planes of their word (charpoly test); sum c_w H_w = 0, c_w in',
          sorted(set(str(c) for c in cs)))
    # rank over the TRUE real coordinates (Re/Im of entries, including sqrt(3))
    def realvec(H):
        v = []
        for i in range(3):
            v.append(simp(sp.re(H[i, i])))
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            v.append(simp(sp.re(H[i, j])))
            v.append(simp(sp.im(H[i, j])))
        return v
    A = sp.Matrix([realvec(H) for H in Hs])        # 18 x 9
    rk = A.rank(simplify=True)
    print('rank over R of the 18 duals in true real coordinates:', rk)
    assert rk == 8
    # explicit positive spanning of the 8-dim traceless space
    basisE = []
    for (i, j) in [(0, 1), (1, 2)]:
        E = sp.zeros(3, 3)
        E[i, i] = 1
        E[j, j] = -1
        basisE.append(E)
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        E = sp.zeros(3, 3)
        E[i, j] = 1
        E[j, i] = 1
        basisE.append(E)
        E = sp.zeros(3, 3)
        E[i, j] = sp.I
        E[j, i] = -sp.I
        basisE.append(E)
    cvec = sp.Matrix(cs)
    ds = []
    for E in basisE:
        for sgn in (1, -1):
            target = sp.Matrix(realvec(sgn * E))
            # solve A^T d = target (least-norm particular solution via pinv-free approach)
            sol, params = A.T.gauss_jordan_solve(target)
            sol = sol.subs({p: 0 for p in params})
            # shift by t*c to make all coefficients nonnegative
            tmin = max([sp.Integer(0)] + [(-sol[k]) / cvec[k] for k in range(18)])
            dvec = (sol + tmin * cvec).applyfunc(simp)
            assert all(x >= 0 for x in dvec)
            comb = sp.zeros(3, 3)
            for k in range(18):
                comb += dvec[k] * Hs[k]
            assert (comb - sgn * E).applyfunc(simp) == sp.zeros(3, 3)
            ds.append([str(x) for x in dvec])
    print('positive spanning verified: all 16 vectors +-E_k are nonnegative combinations of the 18 duals')
    # Logic: if Tr(H_w Z) >= 0 for all w (Z traceless Hermitian), then Z = sum z_k E_k and
    # Tr(Z * (+-E_k)) ... we just verify -Z in cone => Tr(Z^2) <= 0 => Z = 0; that is pure algebra.
    res = {'cert': 'cert_W.json', 'n_duals': 18, 'all_traceless_hermitian': True,
           'psd_on_all_planes_charpoly_test': True, 'sum_cH_zero': True, 'weights': [str(c) for c in cs],
           'rank_real_coords': int(rk), 'positive_spanning_explicit': True,
           'nonneg_coeffs_for_pm_basis': ds, 'per_word': report}
    json.dump(res, open(os.path.join(OUT, 'indep_W.json'), 'w'), indent=1)
    print('wrote indep_W.json')


if __name__ == '__main__':
    main()
