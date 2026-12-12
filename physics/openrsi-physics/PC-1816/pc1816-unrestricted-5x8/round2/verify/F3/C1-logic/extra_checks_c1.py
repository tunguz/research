#!/usr/bin/env python3
"""Extra adversarial checks for claim C1 (track F3, task 1).

1. Negative controls for indep_verify_c1.py: the track's three mutations plus
   four new ones (non-Hermitian Z, swapped separators, mu inflated on a word
   of an integer-cover column, a ray of the 5th Fourier copy replaced in the
   cert by the conjugate basis).
2. Consistency with the numerical column generation: mu(T) for every one of
   the 408 stored CG columns and the 12 integer-cover columns (exact rational
   arithmetic).  An excludable column with mu > 1 would contradict the
   certificate; a 12-column cover forces mu = 1 on every cover column and
   disjointness on supp(mu).
3. Numerical SDP (cvxpy/Clarabel): each integer-cover column T is excludable
   at G = I, i.e. I in cone(E(T)) with E(T) built from my own float
   generators (all 78 lines + 18 planes, masks over all 729 words).  Also the
   SDP is infeasible for a sample of the certified minimal heavy closed sets
   (sanity: agrees with the exact separators).
"""
import copy
import itertools
import json
import os
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify_c1 as IV  # noqa: E402

FAM = IV.FAM


def negative_controls(base):
    muts = []
    m1 = copy.deepcopy(base)
    m1['certificates'] = m1['certificates'][:-1]
    muts.append(('drop last separator', m1))
    m2 = copy.deepcopy(base)
    ks = sorted(m2['mu_numerators_over_18'], key=lambda w: -m2['mu_numerators_over_18'][w])
    m2['mu_numerators_over_18'][ks[0]] -= 1
    m2['mu_numerators_over_18'][ks[-1]] += 1
    muts.append(('move 1/18 from heaviest to lightest word', m2))
    m3 = copy.deepcopy(base)
    m3['certificates'][0]['Z'][0][0][0] = str(Fraction(m3['certificates'][0]['Z'][0][0][0]) + 10)
    muts.append(('Z00 of first separator +10', m3))
    m4 = copy.deepcopy(base)
    z = m4['certificates'][5]['Z']
    z[0][1][1] = str(-Fraction(z[0][1][1]) + 1)
    muts.append(('non-Hermitian Z (5th separator)', m4))
    m5 = copy.deepcopy(base)
    c = m5['certificates']
    c[0]['Z'], c[1]['Z'] = c[1]['Z'], c[0]['Z']
    muts.append(('swap separators of sets 0 and 1', m5))
    m6 = copy.deepcopy(base)
    # conjugate basis of the 5th Fourier copy (e = 010) in the cert rays
    B = m6['exact_rays'][5]
    m6['exact_rays'][5] = [[r[0], [(-n) % 12 for n in r[1]]] for r in B]
    muts.append(('cert rays: 6th basis conjugated', m6))
    out = []
    for label, mut in muts:
        try:
            IV.main(mut, quiet=True)
            out.append((label, 'NOT rejected'))
        except (AssertionError, KeyError) as e:
            out.append((label, 'rejected: ' + str(e)[:70]))
    return out


def inflate_cover_control(base, cover_cols):
    """Raise the weight of one supp word inside an integer-cover column by
    1/18, keeping the total 12 by lowering a word outside that column: the
    column (numerically excludable) becomes heavy; must be rejected."""
    supp = sorted(int(w) for w in base['mu_numerators_over_18'])
    res = []
    for ci, col in enumerate(cover_cols[:3]):
        inside = [w for w in supp if (col >> w) & 1]
        outside = [w for w in supp if not (col >> w) & 1 and base['mu_numerators_over_18'][str(w)] > 1]
        if not inside or not outside:
            continue
        mut = copy.deepcopy(base)
        mut['mu_numerators_over_18'][str(inside[0])] += 1
        mut['mu_numerators_over_18'][str(outside[0])] -= 1
        try:
            IV.main(mut, quiet=True)
            res.append(('cover col %d: +1/18 on word %d, -1/18 on word %d' % (ci, inside[0], outside[0]), 'NOT rejected'))
        except (AssertionError, KeyError) as e:
            res.append(('cover col %d: +1/18 on word %d, -1/18 on word %d' % (ci, inside[0], outside[0]),
                        'rejected: ' + str(e)[:70]))
    return res


def float_model():
    bases = IV.build_config()
    def tc(x):
        return complex(float(x[0]) + float(x[1]) * 3 ** .5, float(x[2]) + float(x[3]) * 3 ** .5)
    R = [np.array([tc(x) for x in u]) for B in bases for u in B]
    R = [r / np.linalg.norm(r) for r in R]
    m = len(bases)
    words = list(itertools.product(range(3), repeat=m))
    nb = len(words)
    lines = []
    for i, j in itertools.combinations(range(len(R)), 2):
        if abs(abs(np.vdot(R[i], R[j])) - 1) < 1e-9:
            continue
        v = np.conj(np.cross(R[i], R[j]))
        v = v / np.linalg.norm(v)
        if not any(abs(abs(np.vdot(v, q)) - 1) < 1e-9 for q in lines):
            lines.append(v)
    planes = []
    for a in R:
        if not any(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for b in planes):
            planes.append(a)
    def wr(w):
        return [R[3 * x + o] for x, o in enumerate(words[w])]
    lmask = []
    for v in lines:
        lmask.append(sum(1 << w for w in range(nb) if any(abs(np.vdot(a, v)) < 1e-9 for a in wr(w))))
    pmask = []
    for a in planes:
        pmask.append(sum(1 << w for w in range(nb) if any(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for b in wr(w))))
    return lines, planes, lmask, pmask, nb


def cone_feasible(T, lines, planes, lmask, pmask):
    import cvxpy as cp
    L = [v for v, mk in zip(lines, lmask) if mk & T == T]
    P = [a for a, mk in zip(planes, pmask) if mk & T == T]
    lam = cp.Variable(len(L), nonneg=True) if L else None
    expr = 0
    cons = []
    for k, v in enumerate(L):
        expr = expr + lam[k] * np.outer(v, v.conj())
    for a in P:
        # orthonormal basis of a^perp
        # a^perp = {x : a^dag x = 0} = null space of the row a^dag (first run used a^T: wrong plane)
        U = np.linalg.svd(a.conj().reshape(1, 3))[2][1:].conj().T
        assert np.allclose(a.conj() @ U, 0)
        Q = cp.Variable((2, 2), hermitian=True)
        cons.append(Q >> 0)
        expr = expr + U @ Q @ U.conj().T
    if not L and not P:
        return False, None, 0, 0
    # maximise t with expr = t I ... feasibility of expr == I
    t = cp.Variable()
    cons.append(expr == t * np.eye(3))
    cons.append(t <= 1)
    if L:
        cons.append(cp.sum(lam) <= 100)
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    return (prob.status == 'optimal' and t.value is not None and t.value > 1e-6), (None if t.value is None else float(t.value)), len(L), len(P)


def main():
    cert = json.load(open(os.path.join(FAM, 'data', 't1_exact_cert.json')))
    report = {}
    # counts of checks actually performed by the separator stage
    report['negative_controls'] = negative_controls(cert)
    res = json.load(open(os.path.join(FAM, 'data', 't1cg_mubF6_s5_000-001-002-004-010.json')))
    cols = [int(h, 16) for h in json.load(open(os.path.join(FAM, 'data', 't1cg_mubF6_s5_000-001-002-004-010_cols.json')))]
    cover = [int(h, 16) for h in res['int_cover_hex']]
    mu = {int(w): Fraction(k, 18) for w, k in cert['mu_numerators_over_18'].items()}
    def muT(T):
        return sum((v for w, v in mu.items() if (T >> w) & 1), Fraction(0))
    colmu = [muT(T) for T in cols]
    report['cg_columns'] = {'n': len(cols), 'max_mu': str(max(colmu)), 'n_mu_eq_1': sum(1 for x in colmu if x == 1),
                            'n_mu_gt_1': sum(1 for x in colmu if x > 1)}
    covmu = [muT(T) for T in cover]
    allw = (1 << 729) - 1
    union = 0
    for T in cover:
        union |= T
    supp_bits = sum(1 << w for w in mu)
    disjoint = all((cover[i] & cover[j] & supp_bits) == 0 for i in range(len(cover)) for j in range(i + 1, len(cover)))
    report['int_cover'] = {'n': len(cover), 'covers_all_729': union == allw, 'mu_each': [str(x) for x in covmu],
                           'disjoint_on_supp': disjoint, 'sizes': [bin(T).count('1') for T in cover]}
    report['inflate_cover_controls'] = inflate_cover_control(cert, cover)
    # numerical SDP: cover columns excludable at I
    lines, planes, lmask, pmask, nb = float_model()
    report['float_model'] = {'lines': len(lines), 'planes': len(planes)}
    feas = []
    for T in cover:
        ok, t, nl, npl = cone_feasible(T, lines, planes, lmask, pmask)
        feas.append({'size': bin(T).count('1'), 'feasible': ok, 't': t, 'lines': nl, 'planes': npl})
    report['cover_columns_sdp'] = feas
    # sample of certified minimal heavy sets: SDP must be infeasible
    rng = np.random.default_rng(1)
    sample = rng.choice(len(cert['certificates']), size=60, replace=False)
    infe = []
    for s in sample:
        K = sum(1 << int(w) for w in cert['certificates'][int(s)]['set'])
        ok, t, nl, npl = cone_feasible(K, lines, planes, lmask, pmask)
        infe.append({'idx': int(s), 'feasible': ok, 't': t, 'lines': nl, 'planes': npl})
    report['cert_sets_sdp_sample'] = {'n': len(infe), 'n_feasible': sum(1 for x in infe if x['feasible']),
                                      'max_t': max(x['t'] if x['t'] is not None else -1 for x in infe),
                                      'items': infe}
    json.dump(report, open(os.path.join(HERE, 'extra_checks_c1.json'), 'w'), indent=1, default=str)
    print(json.dumps({k: v for k, v in report.items() if k != 'cert_sets_sdp_sample'}, indent=1, default=str))
    print('cert_sets_sdp_sample:', {k: v for k, v in report['cert_sets_sdp_sample'].items() if k != 'items'})


if __name__ == '__main__':
    main()
