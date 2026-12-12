#!/usr/bin/env python3
"""Targeted negative controls for indep_verify.py: each mutant breaks exactly one
certificate condition (line, word-plane, shared-plane, negative definiteness) by
an exact rank-one / projector / identity shift, so it MUST be rejected."""
import copy, json, random, sys, os
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify as IV
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results'

def to_F(Hs):
    return [[(Fr(Hs[i][j][0]), Fr(Hs[i][j][1])) for j in range(3)] for i in range(3)]
def to_S(H):
    return [[[str(H[i][j][0]), str(H[i][j][1])] for j in range(3)] for i in range(3)]
def fmul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def fcj(x): return (x[0] - x[1], -x[1])
def outer(v):  # v v^dag
    return [[fmul((Fr(v[i][0]), Fr(v[i][1])), fcj((Fr(v[j][0]), Fr(v[j][1])))) for j in range(3)] for i in range(3)]
def axpy(H, c, M):  # H + c M
    return [[(H[i][j][0] + c * M[i][j][0], H[i][j][1] + c * M[i][j][1]) for j in range(3)] for i in range(3)]
def formF(H, v):
    s = (Fr(0), Fr(0))
    for i in range(3):
        for j in range(3):
            t = fmul(fmul(fcj((Fr(v[i][0]), Fr(v[i][1]))), H[i][j]), (Fr(v[j][0]), Fr(v[j][1])))
            s = (s[0] + t[0], s[1] + t[1])
    assert s[1] == 0
    return s[0]
def tocomplex(H):
    w = complex(-0.5, np.sqrt(3) / 2)
    return np.array([[float(H[i][j][0]) + float(H[i][j][1]) * w for j in range(3)] for i in range(3)])

def main():
    rays = IV.e57_rays(); bases = IV.bases_of(rays)
    recs = []
    for f in ['anystate_certs', 'anystate_certs2', 'anystate_certs5']:
        recs += [json.loads(l) for l in open(os.path.join(SRC, f + '.jsonl')) if l.strip()]
    good = [r for r in recs if r.get('all_pairs_certified') and not r.get('err')]
    rng = random.Random(2026)
    muts = []
    for r in rng.sample(good, 12):
        idx = r['idx']
        def wrays(w): return [rays[bases[idx[x]][o]] for x, o in enumerate(w)]
        k = rng.randrange(len(r['pairs']))
        p = r['pairs'][k]; c = p['certificate']
        w1, w2 = p['pair']
        H0 = to_F(c['H0'])
        lines, shared = [], []
        for a in wrays(w1):
            for b in wrays(w2):
                cr = IV.cross(a, b)
                if all(IV.iszero(t) for t in cr): shared.append(a)
                else: lines.append(tuple(IV.cj(t) for t in cr))
        # (1) break a line: H0 - ((q+eps)/|v|^4) v v^dag
        v = min(lines, key=lambda v: formF(H0, v) / Fr(IV.real(IV.dot(v, v))) ** 2)
        q = formF(H0, v); n2 = Fr(IV.real(IV.dot(v, v)))
        m = copy.deepcopy(r); m['pairs'][k]['certificate']['H0'] = to_S(axpy(H0, -(q + Fr(1, 10 ** 6)) / n2 ** 2, outer(v)))
        m['mutation'] = 'line broken'; muts.append(m)
        # (2) break a word plane: H_w - 10 * P_a  (P_a = |a|^2 I - a a^dag)
        j = rng.randrange(len(c['words']))
        w, Hs = c['words'][j]; Hw = to_F(Hs)
        a = wrays(w)[rng.randrange(7)]
        na = Fr(IV.real(IV.dot(a, a)))
        Pa = axpy([[(na if i == jj else Fr(0), Fr(0)) for jj in range(3)] for i in range(3)], -1, outer(a))
        m = copy.deepcopy(r); m['pairs'][k]['certificate']['words'][j][1] = to_S(axpy(Hw, Fr(-10), Pa))
        m['mutation'] = 'word plane broken'; muts.append(m)
        # (3) break negative definiteness: H0 + (lmax + 1e-6) I
        S = tocomplex(H0)
        for _, Hs2 in c['words']:
            S = S + tocomplex(to_F(Hs2))
        lmax = Fr(float(np.max(np.linalg.eigvalsh((S + S.conj().T) / 2)))).limit_denominator(10 ** 12)
        I = [[(Fr(1) if i == jj else Fr(0), Fr(0)) for jj in range(3)] for i in range(3)]
        m = copy.deepcopy(r); m['pairs'][k]['certificate']['H0'] = to_S(axpy(H0, -lmax + Fr(1, 10 ** 4), I))
        m['mutation'] = 'sum not ND (shift by |lmax|+1e-4)'; muts.append(m)
        # (4) shared plane broken (if any shared ray in this pair)
        if shared:
            a = shared[0]; na = Fr(IV.real(IV.dot(a, a)))
            Pa = axpy([[(na if i == jj else Fr(0), Fr(0)) for jj in range(3)] for i in range(3)], -1, outer(a))
            m = copy.deepcopy(r); m['pairs'][k]['certificate']['H0'] = to_S(axpy(H0, Fr(-10), Pa))
            m['mutation'] = 'shared plane broken'; muts.append(m)
        # (5) clique word duplicated / shrunk to 6
        m = copy.deepcopy(r); m['clique'] = m['clique'][:6]; m['mutation'] = 'clique of 6'; muts.append(m)
    path = os.path.join(HERE, 'my_negctrl_mutants.jsonl')
    with open(path, 'w') as f:
        for m in muts: f.write(json.dumps(m) + '\n')
    print('mutants', len(muts), [m['mutation'] for m in muts].count('shared plane broken'), 'with shared planes')

if __name__ == '__main__':
    main()
