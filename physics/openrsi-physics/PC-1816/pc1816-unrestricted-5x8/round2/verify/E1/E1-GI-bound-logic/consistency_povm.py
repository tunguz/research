#!/usr/bin/env python3
"""End-to-end consistency test of the E1 G = I bounds against EXPLICIT Bob POVMs.

The excluded set of an explicit POVM is computed straight from the definition
(word w excluded iff every POVM element annihilates some ray of w), with no
generator/cone machinery.  If the certificates are right, every explicit
POVM at G = I must exclude
  * weight <= 24 of the P435 test set (weights 4/20/24/4/1),
  * weight <= 6 of the P42 test set,
  * at most 1 word of the I41 and of the I36 test sets,
  * at most 5 words of the I (72-word) test set.
POVM sources:
  (a) the 729 exact POVMs of cert_member.json (sum checked exactly here);
  (b) every frame made of Alice rays, one ray from each of k distinct bases
      (k = 3..6) that admits positive weights summing to I (LP, numerical;
      the sum is re-checked with a float residual);
  (c) frames of 2 or 3 rays per basis subset (all subsets of the 18 rays of
      size <= 7 with positive weights summing to I), numerical.
"""
import itertools
import json
import os
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
OUT = os.path.dirname(os.path.abspath(__file__))
zeta = np.exp(1j * np.pi / 3)


def load(f):
    return json.load(open(os.path.join(D, f)))


def main():
    P435 = load('cert_P435.json')
    bases = P435['bases']
    rays = [np.array([zeta ** k for k in r]) / np.sqrt(3) for B in bases for r in B]   # index 3x+o
    words = list(itertools.product(range(3), repeat=6))
    tests = {}
    for f in ['cert_P435.json', 'cert_P42.json', 'cert_I41.json', 'cert_I36.json', 'cert_I.json']:
        d = load(f)
        S = [tuple(w) for w in d['test_set']]
        w = [int(x) for x in d.get('weights', [1] * len(S))]
        U = int(d['U']) if 'U' in d else int(d['k']) - 1
        tests[f] = (dict(zip(S, w)), U)

    def excluded(vecs):
        """words excluded by a POVM with rank-one elements along vecs."""
        # kills[k] = set of ray indices orthogonal to element k
        kills = []
        for v in vecs:
            kills.append({s for s in range(18) if abs(np.vdot(v, rays[s])) < 1e-9})
        out = []
        for w in words:
            if all(any(3 * x + w[x] in K for x in range(6)) for K in kills):
                out.append(w)
        return out

    def score(T):
        return {f: sum(ws.get(w, 0) for w in T) for f, (ws, U) in tests.items()}

    report = {'violations': [], 'max_scores': {f: 0 for f in tests}, 'argmax': {}}

    def record(src, T):
        sc = score(T)
        for f, (ws, U) in tests.items():
            if sc[f] > report['max_scores'][f]:
                report['max_scores'][f] = sc[f]
                report['argmax'][f] = src
            if sc[f] > U:
                report['violations'].append({'source': src, 'file': f, 'score': sc[f], 'U': U, 'n_excluded': len(T)})

    # (a) cert_member POVMs, exact sum + excluded sets
    M = load('cert_member.json')
    s3 = np.sqrt(3) * 1j
    nA = 0
    for it in M['words']:
        vecs_exact = [[(int(p), int(q)) for p, q in vec] for vec, c in it['terms']]
        cs = [Fraction(c) for vec, c in it['terms']]
        # exact sum: entries in Z[sqrt-3] as (p, q); (p1+q1 s)(p2 - q2 s) with s^2 = -3
        acc = [[[Fraction(0), Fraction(0)] for _ in range(3)] for _ in range(3)]
        for v, c in zip(vecs_exact, cs):
            for i in range(3):
                for j in range(3):
                    p1, q1 = v[i]
                    p2, q2 = v[j][0], -v[j][1]
                    acc[i][j][0] += c * (p1 * p2 - 3 * q1 * q2)
                    acc[i][j][1] += c * (p1 * q2 + q1 * p2)
        assert all(acc[i][j] == [Fraction(int(i == j)), Fraction(0)] for i in range(3) for j in range(3))
        vecs = [np.array([p + q * s3 for p, q in v]) for v in vecs_exact]
        T = excluded(vecs)
        assert tuple(it['word']) in T
        record('member:%s' % (it['word'],), T)
        nA += 1
    report['n_member_povms'] = nA
    print('member done', report['max_scores'], flush=True)

    # (b)+(c) Alice-ray frames: subsets of the 18 rays (size 3..7) with positive weights summing to I
    def frame_weights(idx):
        A = np.array([np.outer(rays[s], rays[s].conj()).reshape(-1) for s in idx]).T   # 9 x k complex
        Aeq = np.vstack([A.real, A.imag])
        beq = np.concatenate([np.eye(3).reshape(-1), np.zeros(9)])
        r = linprog(np.zeros(len(idx)), A_eq=Aeq, b_eq=beq, bounds=[(1e-6, None)] * len(idx), method='highs')
        if r.status != 0:
            return None
        res = np.abs(Aeq @ r.x - beq).max()
        return r.x if res < 1e-8 else None

    nF = 0
    for k in range(3, 8):
        for idx in itertools.combinations(range(18), k):
            # skip subsets containing a full basis plus extra (still valid, keep them all)
            wts = frame_weights(idx)
            if wts is None:
                continue
            nF += 1
            T = excluded([rays[s] for s in idx])
            record('rays:%s' % (list(idx),), T)
        print('k', k, 'frames so far', nF, report['max_scores'], flush=True)
    report['n_ray_frames'] = nF
    report['ok'] = len(report['violations']) == 0
    json.dump(report, open(os.path.join(OUT, 'consistency_povm.json'), 'w'), indent=1)
    print('violations', len(report['violations']), 'max scores', report['max_scores'])


if __name__ == '__main__':
    main()
