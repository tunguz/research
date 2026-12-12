#!/usr/bin/env python3
"""Standalone exact check (Python standard library only) that the Alice
configuration mubF6_s5:000|001|002|004|010 (std basis + diag(z^e) F for
e = 000, 001, 002, 004, 010, z = exp(i pi/3)) needs at least 12 Bob settings
at the maximally entangled state (G = I), for arbitrary Bob POVMs.

Certificate data: data/t1_exact_cert.json (written by t1_exact.py).
Arithmetic: Q(zeta12) as in verify_wcert_fourier.py (polynomials modulo
Phi_12, exact sign test in Q(sqrt3)).

Steps
  1. Rays: rebuilt exactly (e_k or (zeta^n0, zeta^n1, zeta^n2)); bases
     orthogonal; ray-by-ray match with data/cfg_mubF6.json (bookkeeping).
  2. Weights: mu(w) = k_w/18 >= 0 on 30 words, sum k_w = 216 (mu total 12).
  3. Generators, complete for rank-one refinements: lines conj(a x b) for every
     pair of non-parallel rays (deduplicated), planes a^perp for every ray.
     Masks on the support of mu by exact orthogonality.
  4. All intersections of masks restricted to supp(mu) with weight > 1
     ('heavy closed sets', including supp(mu) itself) are enumerated, and
     each must contain one of the certified sets K.
  5. For every certified K: Z Hermitian, tr Z < 0, p^dag Z p >= 0 for every
     line whose mask contains K, Z PSD on a^perp for every plane whose mask
     contains K (exact).  Hence I is not in cone(E(K)), and not in
     cone(E(K')) for any K' containing K.
Conclusion: a word set T excludable by one Bob setting at G = I has
mu(T) <= 1 (else the closure of T cap supp(mu) is a heavy closed set whose
cone contains I).  So 12 = mu(all) <= number of settings.
Run: python3 -B verify_t1_exact.py            (the certificate)
     python3 -B verify_t1_exact.py --negative (three mutated certificates must be rejected)
"""
import itertools
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify_wcert_fourier import (ZERO, ONE, add, sub, mul, conj, power, is_zero, sign_real, to_c,  # noqa: E402
                                  gauss, rat, herm, cross, plane, form)


def ray(r):
    if r[0] == 'e':
        return [ONE if i == r[1] else ZERO for i in range(3)]
    return [power(n) for n in r[1]]


def parallel(u, v):
    return all(is_zero(x) for x in cross(u, v))


def main(data=None):
    c = data if data is not None else json.load(open(os.path.join(HERE, 'data', 't1_exact_cert.json')))
    name = c['name']
    rb = [[ray((r[0], r[1])) for r in B] for B in c['exact_rays']]
    m = len(rb)
    for B in rb:
        for i in range(3):
            assert not is_zero(herm(B[i], B[i]))
            for j in range(i + 1, 3):
                assert is_zero(herm(B[i], B[j]))
    # bookkeeping: the exact rays are the distinct bases of the configuration file
    cfg = {x['name']: x['alice'] for x in json.load(open(os.path.join(HERE, 'data', 'cfg_mubF6.json')))}
    flo = [[[complex(*z) for z in v] for v in B] for B in cfg[name]]

    def same(u, v):
        nu = sum(abs(x) ** 2 for x in u) ** .5
        nv = sum(abs(x) ** 2 for x in v) ** .5
        return abs(abs(sum(x.conjugate() * y for x, y in zip(u, v))) - nu * nv) < 1e-9 * nu * nv
    distinct = []
    for B in flo:
        if not any(all(any(same(u, v) for v in D) for u in B) for D in distinct):
            distinct.append(B)
    assert len(distinct) == m
    for B, D in zip(rb, distinct):                    # same order and same ray order (Config keeps both)
        for u, v in zip(B, D):
            assert same([to_c(x) for x in u], v), name
    words = list(itertools.product(range(3), repeat=m))
    # weights
    mu = {int(w): int(k) for w, k in c['mu_numerators_over_18'].items()}
    assert all(k > 0 for k in mu.values()) and sum(mu.values()) == 216
    supp = sorted(mu)
    ns = len(supp)
    W = [mu[w] for w in supp]
    R = [a for B in rb for a in B]
    slot = {(x, o): 3 * x + o for x in range(m) for o in range(3)}

    def wrays(w):
        return [R[slot[(x, o)]] for x, o in enumerate(words[w])]
    lines = []
    for i in range(len(R)):
        for j in range(i + 1, len(R)):
            if parallel(R[i], R[j]):
                continue
            p = [conj(x) for x in cross(R[i], R[j])]
            assert is_zero(herm(R[i], p)) and is_zero(herm(R[j], p))
            if not any(parallel(p, q) for q in lines):
                lines.append(p)
    planes = []
    for a in R:
        if not any(parallel(a, b) for b in planes):
            planes.append(a)
    lmask = [sum(1 << t for t, w in enumerate(supp) if any(is_zero(herm(a, p)) for a in wrays(w))) for p in lines]
    pmask = [sum(1 << t for t, w in enumerate(supp) if any(parallel(a, b) for b in wrays(w))) for a in planes]
    masks = lmask + pmask
    full = (1 << ns) - 1

    half = (ns + 1) // 2
    lo_tab = [sum(W[t] for t in range(half) if (x >> t) & 1) for x in range(1 << half)]
    hi_tab = [sum(W[half + t] for t in range(ns - half) if (x >> t) & 1) for x in range(1 << (ns - half))]
    lo_mask = (1 << half) - 1

    def weight(S):
        return lo_tab[S & lo_mask] + hi_tab[S >> half]
    assert all(weight(1 << t) == W[t] for t in range(ns))
    heavy = {full}
    for mk in masks:
        heavy |= {S & mk for S in heavy if weight(S & mk) > 18}
    assert weight(full) == 216
    # certified sets
    idx = {w: t for t, w in enumerate(supp)}
    cert_sets = []
    nsep = 0
    for cc in c['certificates']:
        assert cc['Z'] is not None, 'missing separator'
        K = sum(1 << idx[w] for w in cc['set'])
        Z = [[gauss(Fraction(p), Fraction(q)) for p, q in row] for row in cc['Z']]
        for i in range(3):
            for j in range(3):
                assert Z[i][j] == conj(Z[j][i])
        assert sign_real(add(add(Z[0][0], Z[1][1]), Z[2][2])) < 0
        for p, mk in zip(lines, lmask):
            if (mk & K) == K:
                assert sign_real(form(Z, p, p)) >= 0
        for a, mk in zip(planes, pmask):
            if (mk & K) == K:
                u, v = plane(a)
                pp, qq, rr = form(Z, u, u), form(Z, v, v), form(Z, u, v)
                assert sign_real(pp) >= 0 and sign_real(qq) >= 0 and sign_real(sub(mul(pp, qq), mul(rr, conj(rr)))) >= 0
        cert_sets.append(K)
        nsep += 1
    # every heavy closed set contains a certified set: it suffices that every
    # MINIMAL heavy closed set is certified.  A heavy closed set S is minimal iff
    # S & mask is S or light for every mask (an intersection with several masks
    # is contained in one with a single mask).
    certified = set(cert_sets)
    nmin = 0
    for S in heavy:
        if all((S & mk) == S or weight(S & mk) <= 18 for mk in masks):
            nmin += 1
            assert S in certified, 'minimal heavy closed set without separator'
    print('%s: lines %d, planes %d, support %d words, mu total %s, heavy closed sets %d (minimal %d), separators %d verified'
          % (name, len(lines), len(planes), ns, Fraction(sum(W), 18), len(heavy), nmin, nsep))
    print('=> every Bob setting excludes words of total weight <= 1 at G = I: at least 12 settings (exact)')


def negative_controls():
    import copy
    base = json.load(open(os.path.join(HERE, 'data', 't1_exact_cert.json')))
    muts = []
    m1 = copy.deepcopy(base)
    m1['certificates'] = m1['certificates'][:-1]                 # drop one separator
    muts.append(('drop last separator', m1))
    m2 = copy.deepcopy(base)
    ks = sorted(m2['mu_numerators_over_18'], key=lambda w: -m2['mu_numerators_over_18'][w])
    a, b = ks[0], ks[-1]                                         # move weight 1/18 between two words
    m2['mu_numerators_over_18'][a] -= 1
    m2['mu_numerators_over_18'][b] += 1
    muts.append(('move weight 1/18 from word %s to word %s' % (a, b), m2))
    m3 = copy.deepcopy(base)
    Z = m3['certificates'][0]['Z']
    Z[0][0][0] = str(Fraction(Z[0][0][0]) + 10)                 # break one separator's trace
    muts.append(('shift Z00 of the first separator by +10', m3))
    rejected = 0
    for label, mut in muts:
        try:
            main(mut)
            print('NOT rejected:', label)
        except AssertionError as e:
            rejected += 1
            print('rejected as expected:', label, '|', str(e)[:80])
    print('negative controls rejected: %d of %d' % (rejected, len(muts)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('run with assertions enabled')
    if '--negative' in sys.argv:
        negative_controls()
    else:
        main()
