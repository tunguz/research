#!/usr/bin/env python3
"""Exact certificate that configuration mubF6_s5:000|001|002|004|010 needs at
least 12 Bob settings at the maximally entangled state (G = I), for arbitrary
Bob POVMs.

Dual certificate.  mu: words -> (1/18) Z_{>=0} with sum 12 (the dual of the
converged column generation, t1cg_*.json, support of 30 words).  Claim: every
word set T that one Bob POVM setting can exclude at G = I has mu(T) <= 1.
Then sum_y mu(excluded by y) >= mu(all) = 12 forces >= 12 settings.

Generators (complete): a rank-one term v v^dag of a refined excluding setting
annihilates a ray of every word of T; either v is orthogonal to two
non-parallel Alice rays a, b (then v ~ perp(a, b): a 'line'), or every word
of T contains one ray a with v in a^perp (a 'plane').  So T is excludable at
I iff I in cone(E(T)), E(T) = generators that hit every word of T.
Reduction to finitely many sets: if T is excludable and mu(T) > 1, then
K = {w in supp mu : E(T cap supp) subset elig(w)} is an intersection of
generator masks restricted to supp mu (a 'closed set') with mu(K) > 1 and
I in cone(E(K)).  So it suffices to give, for every closed set K with
mu(K) > 1, a Hermitian separator Z with v^dag Z v >= 0 on its lines, Z PSD on
its planes and tr Z < 0 (then I is not in cone(E(K))).

This script (numpy/cvxpy for the search only) writes data/t1_exact_cert.json;
verify_t1_exact.py re-checks everything in exact arithmetic (stdlib).
"""
import json
import os
import sys
import warnings
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'lib'))
warnings.filterwarnings('ignore')
from wcert_fourier import Z12, exact_ray, ray_vec, cross, plane, form  # noqa: E402

NAME = 'mubF6_s5:000|001|002|004|010'
TAG = 'mubF6_s5_000-001-002-004-010'


def herm(u, v):
    s = Z12.rat(0)
    for a, b in zip(u, v):
        s = s + a.conj() * b
    return s


def is_zero_vec(v):
    return all(x.is_zero() for x in v)


def main():
    import cvxpy as cp
    import fam_common as FC
    import run_eval as RE
    cfgs = {c['name']: c for c in json.load(open(os.path.join(HERE, 'data', 'cfg_mubF6.json')))}
    al = FC.distinct_bases(RE.to_alice(cfgs[NAME]['alice']))
    C = FC.Config(al)
    m = C.m
    xr = [[exact_ray(v) for v in B] for B in C.alice]
    R = [ray_vec(r) for B in xr for r in B]          # slot order (x, o)
    slots = [(x, o) for x in range(m) for o in range(3)]
    words = C.words
    nb = len(words)
    res = json.load(open(os.path.join(HERE, 'data', 't1cg_%s.json' % TAG)))
    mu = np.array(res['best_mu'])
    k = np.rint(mu * 18).astype(int)
    assert np.allclose(mu * 18, k, atol=1e-6) and k.sum() == 216
    supp = [w for w in range(nb) if k[w] > 0]
    wt = {w: int(k[w]) for w in supp}
    # exact generators: lines = perp(a, b) for non-parallel rays (deduplicated), planes = distinct rays
    def parallel(u, v):
        return is_zero_vec(cross(u, v))
    lines = []
    for i in range(len(R)):
        for j in range(i + 1, len(R)):
            if parallel(R[i], R[j]):
                continue
            p = [x.conj() for x in cross(R[i], R[j])]
            if not any(parallel(p, q) for q in lines):
                lines.append(p)
    rays_d = []
    for a in R:
        if not any(parallel(a, b) for b in rays_d):
            rays_d.append(a)
    # masks on the support (exact orthogonality / equality)
    def word_rays(w):
        return [R[slots.index((x, o))] for x, o in enumerate(words[w])]
    lmask = []
    for p in lines:
        mk = 0
        for t, w in enumerate(supp):
            if any(herm(a, p).is_zero() for a in word_rays(w)):
                mk |= 1 << t
        lmask.append(mk)
    pmask = []
    for a in rays_d:
        mk = 0
        for t, w in enumerate(supp):
            if any(parallel(a, b) for b in word_rays(w)):
                mk |= 1 << t
        pmask.append(mk)
    masks = lmask + pmask
    ns = len(supp)
    full = (1 << ns) - 1
    W = [wt[w] for w in supp]

    def weight(S):
        return sum(W[t] for t in range(ns) if (S >> t) & 1)
    closed = {full}
    for mk in masks:
        new = set()
        for S in closed:
            T = S & mk
            if weight(T) > 18:
                new.add(T)
        closed |= new
    closed = sorted(closed, key=lambda S: bin(S).count('1'))
    nheavy = len(closed)
    # by monotonicity it suffices to separate the inclusion-minimal heavy closed sets
    minimal = []
    for S in closed:                      # increasing size: a set is minimal iff it contains no earlier minimal set
        if not any((T & S) == T for T in minimal):
            minimal.append(S)
    print('lines', len(lines), 'planes', len(rays_d), 'support', ns, 'heavy closed sets', nheavy,
          'minimal', len(minimal), flush=True)
    closed = minimal
    # numeric versions for the SDP
    def num(v):
        return np.array([x.to_complex() for x in v])
    nlines = [num(p) for p in lines]
    nplanes = []
    for a in rays_d:
        u, v = plane(a)
        nplanes.append(np.array([num(u), num(v)]).T)
    certs = []
    for S in closed:
        Eidx = [g for g, mk in enumerate(masks) if (mk & S) == S]
        Ls = [g for g in Eidx if g < len(lines)]
        Ps = [g - len(lines) for g in Eidx if g >= len(lines)]
        Z = cp.Variable((3, 3), hermitian=True)
        d = cp.Variable()
        cons = [cp.real(cp.trace(Z)) == -1, cp.abs(cp.real(Z)) <= 20, cp.abs(cp.imag(Z)) <= 20, d <= 1]
        for g in Ls:
            p = nlines[g] / np.linalg.norm(nlines[g])
            cons.append(cp.real(p.conj() @ Z @ p) >= d)
        for q in Ps:
            U = nplanes[q]
            U = U / np.linalg.norm(U, axis=0)
            cons.append(U.conj().T @ Z @ U - d * np.eye(2) >> 0)
        prob = cp.Problem(cp.Maximize(d), cons)
        prob.solve(solver=cp.CLARABEL)
        ok = False
        if prob.status in ('optimal', 'optimal_inaccurate') and d.value is not None and d.value > 1e-9:
            Zv = (Z.value + Z.value.conj().T) / 2
            for den in (6, 12, 60, 120, 600, 1200, 6000, 60000):
                M = [[None] * 3 for _ in range(3)]
                for i in range(3):
                    M[i][i] = Z12.rat(Fraction(Zv[i, i].real).limit_denominator(den))
                    for j in range(i + 1, 3):
                        M[i][j] = Z12.gauss(Fraction(Zv[i, j].real).limit_denominator(den),
                                            Fraction(Zv[i, j].imag).limit_denominator(den))
                        M[j][i] = M[i][j].conj()
                tr = M[0][0] + M[1][1] + M[2][2]
                if tr.sign() >= 0:
                    continue
                good = all(form(M, lines[g], lines[g]).sign() >= 0 for g in Ls)
                if good:
                    for q in Ps:
                        u, v = plane(rays_d[q])
                        a_, c_, b_ = form(M, u, u), form(M, v, v), form(M, u, v)
                        if a_.sign() < 0 or c_.sign() < 0 or (a_ * c_ - b_ * b_.conj()).sign() < 0:
                            good = False
                            break
                if good:
                    certs.append({'set': [supp[t] for t in range(ns) if (S >> t) & 1],
                                  'Z': [[[str(z.c[0]), str(z.c[3])] for z in row] for row in M], 'den': den,
                                  'margin': float(d.value)})
                    ok = True
                    break
        if not ok:
            certs.append({'set': [supp[t] for t in range(ns) if (S >> t) & 1], 'Z': None,
                          'status': prob.status, 'margin': None if d.value is None else float(d.value)})
            print('NO separator for closed set of size', bin(S).count('1'), 'weight', weight(S), prob.status,
                  None if d.value is None else d.value, flush=True)
    nok = sum(1 for c in certs if c['Z'] is not None)
    out = {'name': NAME, 'G': 'I (maximally entangled)', 'mu_numerators_over_18': {str(w): wt[w] for w in supp},
           'sum_mu': '12', 'exact_rays': [[[r[0], r[1] if r[0] == 'e' else list(r[1])] for r in B] for B in xr],
           'n_lines': len(lines), 'n_planes': len(rays_d), 'heavy_closed_sets': nheavy, 'minimal_heavy_closed_sets': len(closed),
           'separators_found': nok, 'certificates': certs}
    json.dump(out, open(os.path.join(HERE, 'data', 't1_exact_cert.json'), 'w'))
    print('separators', nok, 'of', len(closed))


if __name__ == '__main__':
    main()
