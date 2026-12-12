#!/usr/bin/env python3
"""Numerical sanity test (consistency only, NOT a proof) of the inference-rule schemas that both
checkers accept, over every (rule, exponent pattern) instance that actually occurs in the 25 B2
certificates.  The exact justification is the hand proof in the docstrings; this script only guards
against a sign/index slip shared by both checkers (e.g. q-k vs q+k, p-m vs m-p).

For each instance we build random data satisfying the premises (random Hermitian PD K in C^3,
random vectors), and check the conclusion numerically:
  transfer  PROP(a,b,k) & REL(b,c,q)   =>  a^* K^(q-k) c = 0
  chain     PROP(a,b,k) & PROP(b,c,l)  =>  a  || K^(k+l) c
  eigen     PROP(a,a,k), k != 0        =>  a  || K a
  perp      REL(a,b,m), REL(a,c,m+j), REL(d,b,p), REL(d,c,p+j), REL(b,c,r)  =>  a || K^(p-m) d
  positivity / self_orthogonal: b^* K^n b > 0 for all integer n (checked on random data)
It also tabulates core sizes / settings per core (claimed elsewhere: 5-12 edges, 20 on 4 settings,
5 on 3 settings).
"""
import json
import os

import numpy as np

B2DIR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11'
OUT = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(12345)


def rand_pd():
    A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    H = A @ A.conj().T + 0.3 * np.eye(3)
    return H / np.linalg.norm(H, 2) * 2.0


def kpow(K, n):
    w, U = np.linalg.eigh(K)
    return (U * w ** n) @ U.conj().T


def rv():
    return rng.normal(size=3) + 1j * rng.normal(size=3)


def perp_to(*vs):
    """A nonzero vector w with w^* v = 0 for the given (independent) vectors (needs len(vs)==2)."""
    M = np.array([v.conj() for v in vs])          # rows v^*, want M w = 0
    _, _, Vh = np.linalg.svd(M)
    return Vh[-1].conj()                          # null vector of M = last column of V


def parallel(x, y):
    x = x / np.linalg.norm(x)
    y = y / np.linalg.norm(y)
    return abs(abs(np.vdot(x, y)) - 1.0) < 1e-8


st = json.load(open(os.path.join(B2DIR, 'state_fresh.json')))
certs = [json.load(open(os.path.join(B2DIR, 'certificates', i['cert_file']))) for i in st['core_info']]
inst = {'transfer': set(), 'chain': set(), 'eigen': set(), 'perp': set(), 'positivity': set(), 'self': set()}
for c in certs:
    F = {f['id']: f for f in c['facts']}
    for f in c['facts']:
        if f['rule'] == 'transfer':
            p, r = F[f['premises'][0]], F[f['premises'][1]]
            inst['transfer'].add((p['k'], r['m']))
        elif f['rule'] == 'chain':
            p1, p2 = F[f['premises'][0]], F[f['premises'][1]]
            inst['chain'].add((p1['k'], p2['k']))
        elif f['rule'] == 'eigen':
            inst['eigen'].add(F[f['premises'][0]]['k'])
        elif f['rule'] == 'perp':
            prem = [F[q]['m'] for q in f['premises']]
            r = F[f['indep']['fact']]['m']
            inst['perp'].add((prem[0], f['j'], prem[2], r))
    cc = c['contradiction']
    if cc['rule'] == 'positivity':
        inst['positivity'].add((F[cc['prop']]['k'], F[cc['rel']]['m']))
    else:
        inst['self'].add(F[cc['fact']]['m'])

res = {k: {'instances': len(v), 'trials': 0, 'failures': 0} for k, v in inst.items()}
TR = 200
for (k, q) in inst['transfer']:
    for _ in range(TR):
        K = rand_pd()
        b = rv()
        c = perp_to(kpow(K, q) @ b, rv())          # c^* K^q b = 0  <=>  b^* K^q c = 0
        a = (0.7 - 0.2j) * kpow(K, k) @ b          # a = c0 K^k b
        val = a.conj() @ kpow(K, q - k) @ c
        res['transfer']['trials'] += 1
        res['transfer']['failures'] += abs(val) > 1e-8 * np.linalg.norm(a) * np.linalg.norm(c) * 50
for (k1, k2) in inst['chain']:
    for _ in range(TR):
        K = rand_pd()
        cvec = rv()
        b = (1.3 + 0.4j) * kpow(K, k2) @ cvec
        a = (-0.5 + 0.9j) * kpow(K, k1) @ b
        res['chain']['trials'] += 1
        res['chain']['failures'] += not parallel(a, kpow(K, k1 + k2) @ cvec)
for k in inst['eigen']:
    for _ in range(TR):
        K = rand_pd()
        Kk = kpow(K, k)
        w, U = np.linalg.eigh(Kk)
        a = U[:, rng.integers(3)] * (0.3 + 1.1j)     # a = c K^k a  <=> eigenvector of K^k
        res['eigen']['trials'] += 1
        res['eigen']['failures'] += not parallel(a, K @ a)
for (m, j, p, r) in inst['perp']:
    for _ in range(TR):
        K = rand_pd()
        b = rv()
        c = perp_to(kpow(K, r) @ b, rv())          # REL(b,c,r): b^* K^r c = 0
        # a with a^*K^m b = 0 and a^*K^(m+j) c = 0  <=> a ⟂ K^m b, K^(m+j) c
        a = perp_to(kpow(K, m) @ b, kpow(K, m + j) @ c)
        d = perp_to(kpow(K, p) @ b, kpow(K, p + j) @ c)
        chk = [abs(a.conj() @ kpow(K, m) @ b), abs(a.conj() @ kpow(K, m + j) @ c),
               abs(d.conj() @ kpow(K, p) @ b), abs(d.conj() @ kpow(K, p + j) @ c),
               abs(b.conj() @ kpow(K, r) @ c)]
        assert max(chk) < 1e-8, chk
        res['perp']['trials'] += 1
        ok = parallel(a, kpow(K, p - m) @ d)
        # the wrong-sign variant must FAIL generically (shows the test has teeth)
        bad = parallel(a, kpow(K, m - p) @ d) if p != m else False
        res['perp']['failures'] += not ok
        res['perp'].setdefault('wrong_sign_parallel', 0)
        res['perp']['wrong_sign_parallel'] += bad
for (k, m) in inst['positivity']:
    for _ in range(TR):
        K = rand_pd()
        b = rv()
        res['positivity']['trials'] += 1
        res['positivity']['failures'] += not ((b.conj() @ kpow(K, k + m) @ b).real > 0)
for m in inst['self']:
    for _ in range(TR):
        K = rand_pd()
        a = rv()
        res['self']['trials'] += 1
        res['self']['failures'] += not ((a.conj() @ kpow(K, m) @ a).real > 0)

sizes = [len(C) for C in st['cores']]
nset = [len({w[0] for e in C for w in e}) for C in st['cores']]
out = {'kind': 'numerical consistency check of rule schemas (not a proof)',
       'instances': {k: sorted(map(lambda t: list(t) if isinstance(t, tuple) else t, v)) for k, v in inst.items()},
       'results': res,
       'core_edge_counts_minmax': [min(sizes), max(sizes)],
       'cores_by_num_settings': {str(s): nset.count(s) for s in sorted(set(nset))}}
json.dump(out, open(os.path.join(OUT, 'rule_semantics_numeric.json'), 'w'), indent=1, default=int)
print(json.dumps({'results': res, 'core_edge_counts_minmax': out['core_edge_counts_minmax'],
                  'cores_by_num_settings': out['cores_by_num_settings']}, indent=1, default=int))
