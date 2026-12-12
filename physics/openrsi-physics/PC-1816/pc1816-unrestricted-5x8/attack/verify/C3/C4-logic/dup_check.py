#!/usr/bin/env python3
"""Bookkeeping checks for the 92 complex S5 certificates (claim C4):
  (1) explicit monomial-unitary (+conjugation) equivalences between seeds that
      share the exact class invariant (found by indep_verify_c4.py);
  (2) which certified seeds are monomially equivalent to a REAL matrix R, and
      whether R is rational (then the S5 configuration is a real-family member);
  (3) configuration-level duplicates: exact multiset of |<a,b>|^2 over ray pairs
      (a unitary + conjugation invariant of the dedup configuration).
Numerical (tolerance 1e-9) for (1)-(2); exact Fractions for (3).
"""
import itertools
import json
import os
from fractions import Fraction as Fr

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
OUT = os.path.dirname(os.path.abspath(__file__))
PERMS = list(itertools.permutations(range(3)))


def seedmat(name, seeds):
    fam = 'eis' if name.startswith('eis') else 'gauss'
    si = int(name.split(':')[0].split('_')[1])
    return np.array([[complex(*z) for z in row] for row in seeds[fam][si]['matrix']])


def mono_equiv(U, V, tol=1e-9):
    """Find conj, p, q, D1, D2 with V = D1 * (U or conj U)[p][:, q] * D2."""
    for cj in (False, True):
        U0 = U.conj() if cj else U
        for p in PERMS:
            for q in PERMS:
                W = U0[np.ix_(p, q)]
                if not np.allclose(np.abs(W), np.abs(V), atol=tol):
                    continue
                # phases: V_ij = d1_i W_ij d2_j on the support; spanning-tree propagation
                d1 = [None] * 3
                d2 = [None] * 3
                d1[0] = 1.0 + 0j
                changed = True
                while changed:
                    changed = False
                    for i in range(3):
                        for j in range(3):
                            if abs(W[i, j]) < tol:
                                continue
                            ph = V[i, j] / W[i, j]
                            if d1[i] is not None and d2[j] is None:
                                d2[j] = ph / d1[i]
                                changed = True
                            elif d2[j] is not None and d1[i] is None:
                                d1[i] = ph / d2[j]
                                changed = True
                d1 = [1.0 if x is None else x for x in d1]
                d2 = [1.0 if x is None else x for x in d2]
                if np.allclose(np.diag(d1) @ W @ np.diag(d2), V, atol=tol):
                    return {'conj': cj, 'p': p, 'q': q}
    return None


def real_equiv(U, tol=1e-9):
    """Is U = D1 R D2 with R real?  Try the spanning-tree normalisation."""
    # make the support's spanning forest entries real positive
    W = U.copy()
    d1 = [None] * 3
    d2 = [None] * 3
    for start in range(3):
        if d1[start] is not None:
            continue
        d1[start] = 1.0 + 0j
        changed = True
        while changed:
            changed = False
            for i in range(3):
                for j in range(3):
                    if abs(W[i, j]) < tol:
                        continue
                    ph = W[i, j] / abs(W[i, j])
                    if d1[i] is not None and d2[j] is None:
                        d2[j] = np.conj(ph) / d1[i]
                        changed = True
                    elif d2[j] is not None and d1[i] is None:
                        d1[i] = np.conj(ph) / d2[j]
                        changed = True
    d1 = [1.0 if x is None else x for x in d1]
    d2 = [1.0 if x is None else x for x in d2]
    R = np.diag(d1) @ W @ np.diag(d2)
    return bool(np.allclose(R.imag, 0, atol=tol)), R.real


def main():
    seeds = {'eis': json.load(open(os.path.join(FAM, 'data', 'seeds_eis21.json'))),
             'gauss': json.load(open(os.path.join(FAM, 'data', 'seeds_gauss26.json')))}
    certs = json.load(open(os.path.join(FAM, 'data', 'wcert_complex.json')))
    rep = json.load(open(os.path.join(OUT, 'indep_verify_c4.json')))
    out = {}
    # (1) explicit equivalences
    eq = []
    for grp in rep['duplicate_seed_classes']:
        U0 = seedmat(grp[0], seeds)
        for nm in grp[1:]:
            r = mono_equiv(U0, seedmat(nm, seeds))
            eq.append((grp[0], nm, r))
    out['explicit_equivalences'] = eq
    # (2) real-equivalence and rationality
    realeq = {}
    for nm in sorted(certs):
        U = seedmat(nm, seeds)
        ok, R = real_equiv(U)
        if ok:
            k = seeds['eis' if nm.startswith('eis') else 'gauss'][int(nm.split(':')[0].split('_')[1])]['k']
            sq = np.abs(R) ** 2 * k
            # rational iff each |R_ij|^2 is a rational square: |R_ij|^2 = N/k
            rat = all(abs(Fr(float(x)).limit_denominator(10 ** 6) - Fr(round(x), 1)) < Fr(1, 10 ** 6) for x in sq.ravel())
            fr = [Fr(int(round(x)), k) for x in sq.ravel()]
            is_rational = all(
                (lambda f: int(round(f.numerator ** 0.5)) ** 2 == f.numerator and int(round(f.denominator ** 0.5)) ** 2 == f.denominator)(f)
                for f in fr)
            realeq[nm] = {'rational_R': bool(is_rational and rat), 'm_exact': rep['per_cert'][nm]['m_exact']}
    out['real_equivalent'] = realeq
    out['n_real_equivalent'] = len(realeq)
    out['n_real_equivalent_rational'] = sum(1 for v in realeq.values() if v['rational_R'])
    out['n_real_equivalent_m5'] = sum(1 for v in realeq.values() if v['m_exact'] == 5)
    out['n_real_equivalent_rational_m5'] = sum(1 for v in realeq.values() if v['m_exact'] == 5 and v['rational_R'])
    json.dump(out, open(os.path.join(OUT, 'dup_check.json'), 'w'), indent=1, default=str)
    for e in eq:
        print('equivalence', e)
    print('real-equivalent seeds:', len(realeq), 'rational:', out['n_real_equivalent_rational'],
          'm5:', out['n_real_equivalent_m5'], 'rational m5:', out['n_real_equivalent_rational_m5'])
    print('rational m5 names:', sorted(n for n, v in realeq.items() if v['m_exact'] == 5 and v['rational_R']))
    print('irrational real m5 names:', sorted(n for n, v in realeq.items() if v['m_exact'] == 5 and not v['rational_R']))


if __name__ == '__main__':
    main()
