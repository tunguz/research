#!/usr/bin/env python3
"""Negative and boundary controls for verify_c2.check_record.

For a random sample of genuine certified records, apply mutations to one
pair certificate and record whether the exact checker accepts.  Besides
gross mutations (expected: reject), three SHARP boundary tests, each with
a 'just inside' twin that must still be accepted:
  A: H0 - t I, t = (min over the 49 checks of the normalised value) +- eps
     (condition (a) breaks exactly when t exceeds that minimum);
  B: H_w - t I for one multiplier, t = (min over its 7 planes of the least
     eigenvalue of the compression) +- eps (condition (b) boundary);
  C: H0 + t I, t = lambda_min(-(H0 + sum H_w)) * (1 +- 1e-4) (condition (c)).
"""
import copy
import itertools
import json
import os
import random
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify_c2 import build_e57, check_record, to_c, cross, cj  # noqa: E402

R = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results'
FILES = ['anystate_certs', 'anystate_certs2', 'anystate_certs3', 'anystate_certs4',
         'anystate_certs5', 'anystate_certs6', 'anystate_certs7']


def fmat(Hs):
    return np.array([[float(Fr(e[0])) - float(Fr(e[1])) / 2 + 1j * float(Fr(e[1])) * np.sqrt(3) / 2
                      for e in row] for row in Hs])


def vec(r):
    return np.array([to_c(t) for t in r])


def perp_basis(a):
    a = a / np.linalg.norm(a)
    u, s, vh = np.linalg.svd(a.conj().reshape(1, 3))
    return vh[1:].conj().T          # 3x2 orthonormal basis of a-perp


def shift(Hs, t):
    """H + t I (t Fraction), entries are [p, q] strings meaning p + q w"""
    H = copy.deepcopy(Hs)
    for i in range(3):
        H[i][i][0] = str(Fr(H[i][i][0]) + t)
    return H


def rat(x):
    return Fr(x).limit_denominator(10 ** 12)


def main():
    rays, bases = build_e57()
    recs = []
    for f in FILES:
        for line in open(os.path.join(R, f + '.jsonl')):
            if line.strip():
                r = json.loads(line)
                if r.get('all_pairs_certified') and not r.get('err'):
                    recs.append(r)
    rng = random.Random(20261207)
    sample = rng.sample(recs, 12)
    log = []
    for r in sample:
        idx = r['idx']
        k = rng.randrange(len(r['pairs']))
        p = r['pairs'][k]
        c = p['certificate']
        w1, w2 = [tuple(w) for w in p['pair']]

        def wr(w):
            return [vec(rays[bases[idx[x]][o]]) for x, o in enumerate(w)]
        H0 = fmat(c['H0'])
        S = H0 + sum(fmat(Hs) for _, Hs in c['words'])
        lam = float(np.linalg.eigvalsh(-(S + S.conj().T) / 2).min())
        # A: minimum normalised value of the (a) checks
        vals = []
        for a1 in wr(w1):
            for a2 in wr(w2):
                cr = np.cross(a1, a2)
                if np.linalg.norm(cr) < 1e-9:
                    B = perp_basis(a1)
                    vals.append(float(np.linalg.eigvalsh(B.conj().T @ H0 @ B).min()))
                else:
                    v = cr.conj() / np.linalg.norm(cr)
                    vals.append(float(np.real(v.conj() @ H0 @ v)))
        mA = min(vals)
        # B: one multiplier, minimum least-eigenvalue over its planes
        j = rng.randrange(len(c['words']))
        wj, Hj = c['words'][j]
        Hf = fmat(Hj)
        mB = min(float(np.linalg.eigvalsh(perp_basis(a).conj().T @ Hf @ perp_basis(a)).min()) for a in wr(wj))
        eps = 1e-9
        muts = []

        def mk(name, expect, fn):
            m = copy.deepcopy(r)
            fn(m, m['pairs'][k]['certificate'])
            muts.append((name, expect, m))
        mk('genuine', True, lambda m, cc: None)
        mk('negate H0', False, lambda m, cc: cc.__setitem__('H0', [[[str(-Fr(a)), str(-Fr(b))] for a, b in row] for row in cc['H0']]))
        mk('H0 - 10 I', False, lambda m, cc: cc.__setitem__('H0', shift(cc['H0'], Fr(-10))))
        mk('drop all multipliers', False, lambda m, cc: cc.__setitem__('words', []))

        def chword(m, cc):
            w = list(cc['words'][j][0]); w[3] = (w[3] + 1) % 3; cc['words'][j][0] = w
        mk('change a multiplier word', False, chword)

        def herm(m, cc):
            cc['H0'][0][1][0] = str(Fr(cc['H0'][0][1][0]) + Fr(1, 1000))
        mk('break Hermiticity of H0', False, herm)

        def other(m, cc):
            o = rng.choice([g for g in recs if g['idx'] != r['idx']])
            m['idx'] = o['idx']
        mk('other configuration', False, other)

        def dup(m, cc):
            m['clique'][1] = list(m['clique'][0])
        mk('duplicate clique word', False, dup)

        def badword(m, cc):
            w = list(m['clique'][0]); w[0] = (w[0] + 1) % 3
            if w not in m['clique']:
                m['clique'][0] = w
            else:
                m['clique'][0] = [3] + w[1:]
        mk('replace a clique word', False, badword)
        mk('A: H0 - (min+eps) I', False, lambda m, cc: cc.__setitem__('H0', shift(cc['H0'], -rat(mA + eps))))
        mk('A: H0 - (min-eps) I [inside]', True, lambda m, cc: cc.__setitem__('H0', shift(cc['H0'], -rat(mA - eps))))

        def bshift(t):
            def f(m, cc):
                cc['words'][j][1] = shift(cc['words'][j][1], t)
            return f
        mk('B: H_w - (min+eps) I', False, bshift(-rat(mB + eps)))
        mk('B: H_w - (min-eps) I [inside]', True, bshift(-rat(mB - eps)))
        mk('C: H0 + lam(1+1e-4) I', False, lambda m, cc: cc.__setitem__('H0', shift(cc['H0'], rat(lam * (1 + 1e-4)))))
        mk('C: H0 + lam(1-1e-4) I [inside]', True, lambda m, cc: cc.__setitem__('H0', shift(cc['H0'], rat(lam * (1 - 1e-4)))))
        for name, expect, m in muts:
            res = check_record(m, rays, bases)
            log.append({'idx': idx, 'pair': k, 'mutation': name, 'expect_accept': expect,
                        'accepted': bool(res['ok']), 'why': res['why'],
                        'mA': mA, 'mB': mB, 'lam': lam})
    bad = [e for e in log if e['accepted'] != e['expect_accept']]
    summ = {'records_sampled': len(sample), 'tests': len(log),
            'gross_mutants': len([e for e in log if not e['expect_accept']]),
            'gross_mutants_accepted': len([e for e in log if not e['expect_accept'] and e['accepted']]),
            'inside_twins_and_genuine': len([e for e in log if e['expect_accept']]),
            'inside_twins_and_genuine_rejected': len([e for e in log if e['expect_accept'] and not e['accepted']]),
            'mismatches': bad,
            'reasons': sorted(set((e['mutation'], e['why']) for e in log if not e['accepted']))}
    json.dump({'summary': summ, 'log': log}, open(os.path.join(HERE, 'negctrl_c2.json'), 'w'), indent=1)
    print(json.dumps(summ, indent=1))


if __name__ == '__main__':
    main()
