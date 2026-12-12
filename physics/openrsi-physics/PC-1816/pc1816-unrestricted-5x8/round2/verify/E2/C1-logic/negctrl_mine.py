#!/usr/bin/env python3
"""Negative controls and primitive validation for indep_verify.py.

1. Primitive tests: psd_on_perp and the line form are compared with floating
   eigenvalue computations on random Hermitian H over Z[omega] and random E57 rays
   (cases within 1e-9 of the boundary are skipped and counted).
2. Mutants of genuine dead and clique records that must be rejected (negated H,
   H - 2I, inflated off-diagonals, dropped pair, duplicated word, 6-word clique,
   idx moved to a 7-subset that is not a listed rep).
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
import indep_verify as V  # noqa: E402

E2 = V.E2


def to_np(M):
    return np.array([[V.to_c(t) for t in row] for row in M])


def primitive_tests(rays, rng, n=4000):
    stats = {'plane_agree': 0, 'plane_disagree': 0, 'plane_borderline': 0,
             'line_agree': 0, 'line_disagree': 0, 'line_borderline': 0}
    for _ in range(n):
        H = [[None] * 3 for _ in range(3)]
        for i in range(3):
            H[i][i] = (rng.randint(-6, 6), 0)
            for j in range(i + 1, 3):
                z = (rng.randint(-6, 6), rng.randint(-6, 6))
                H[i][j] = z
                H[j][i] = V.cj(z)
        Hn = to_np(H)
        assert np.allclose(Hn, Hn.conj().T)
        a = rays[rng.randrange(len(rays))]
        an = np.array([V.to_c(t) for t in a])
        an = an / np.linalg.norm(an)
        # orthonormal basis of a^perp
        Qm, _ = np.linalg.qr(np.column_stack([an, np.eye(3)]))
        B = Qm[:, 1:3]
        ev = np.linalg.eigvalsh(B.conj().T @ Hn @ B).min()
        exact = V.psd_on_perp(H, a)
        if abs(ev) < 1e-9:
            stats['plane_borderline'] += 1
        elif (ev > 0) == exact:
            stats['plane_agree'] += 1
        else:
            stats['plane_disagree'] += 1
        b = rays[rng.randrange(len(rays))]
        if V.parallel(a, b):
            continue
        c = V.cross(a, b)
        v = [V.cj(t) for t in c]
        f = V.form(H, v, v)
        vn = np.array([V.to_c(t) for t in v])
        bn = np.array([V.to_c(t) for t in b])
        assert abs(np.vdot(an, vn)) < 1e-9 and abs(np.vdot(bn, vn)) < 1e-9
        fn = (vn.conj() @ Hn @ vn).real
        if abs(fn) < 1e-9:
            stats['line_borderline'] += 1
        elif (fn >= 0) == (f[0] >= 0):
            stats['line_agree'] += 1
        else:
            stats['line_disagree'] += 1
    return stats


def neg_H(Hs):
    return [[[str(-Fr(p)), str(-Fr(q))] for p, q in row] for row in Hs]


def shift_H(Hs, s):
    out = copy.deepcopy(Hs)
    for i in range(3):
        out[i][i][0] = str(Fr(out[i][i][0]) + s)
    return out


def inflate_off(Hs, f):
    out = copy.deepcopy(Hs)
    for i in range(3):
        for j in range(3):
            if i != j:
                out[i][j] = [str(Fr(out[i][j][0]) * f), str(Fr(out[i][j][1]) * f)]
    return out


def main():
    rng = random.Random(20261207)
    rays, bases, keys = V.build_library()
    res = {'primitive': primitive_tests(rays, rng)}
    print('primitive', res['primitive'], flush=True)
    reps = [tuple(r) for r in json.load(open(os.path.join(V.ROOT, 'attack/povm/survivors/results/e57_seven_reps.json')))['reps']]
    reps_set = set(reps)
    nonrep = None
    for c in itertools.combinations(range(22), 7):
        if c not in reps_set:
            nonrep = list(c)
            break
    dead = [json.loads(l) for l in open(os.path.join(E2, 'results/dead7_exact.jsonl')) if l.strip()]
    cl = [json.loads(l) for l in open(os.path.join(E2, 'results/clique7.jsonl')) if l.strip()]
    cl += [json.loads(l) for l in open(os.path.join(E2, 'results/clique7_retry.jsonl')) if l.strip()]
    cl = [r for r in cl if r.get('all_pairs_certified') and len(r['clique_numeric']) >= 7]
    acc_dead, rej_dead = [], 0
    for r in rng.sample(dead, 25):
        assert V.check_dead(r, rays, bases, reps_set) is None
        muts = []
        m = copy.deepcopy(r); c = m['certified_word']['certificate']; c['H'] = neg_H(c['H']); muts.append(('negate H', m))
        m = copy.deepcopy(r); c = m['certified_word']['certificate']; c['H'] = shift_H(c['H'], -2); muts.append(('H-2I', m))
        m = copy.deepcopy(r); c = m['certified_word']['certificate']; c['H'] = inflate_off(c['H'], 5); muts.append(('offdiag x5', m))
        m = copy.deepcopy(r); m['idx'] = nonrep; muts.append(('non-rep idx', m))
        for name, m in muts:
            why = V.check_dead(m, rays, bases, reps_set)
            if why is None:
                acc_dead.append([name, r['idx']])
            else:
                rej_dead += 1
    acc_cl, rej_cl = [], 0
    for r in rng.sample(cl, 25):
        assert V.check_clique(r, rays, bases, reps_set)[0] is None
        muts = []
        m = copy.deepcopy(r); m['pair_certificates'] = m['pair_certificates'][1:]; muts.append(('drop pair', m))
        m = copy.deepcopy(r); m['clique_numeric'][6] = m['clique_numeric'][0]; muts.append(('duplicate word', m))
        m = copy.deepcopy(r); c = m['pair_certificates'][3]['certificate']; c['H'] = neg_H(c['H']); muts.append(('negate H', m))
        m = copy.deepcopy(r); c = m['pair_certificates'][5]['certificate']; c['H'] = shift_H(c['H'], -2); muts.append(('H-2I', m))
        m = copy.deepcopy(r); c = m['pair_certificates'][7]['certificate']; c['H'] = inflate_off(c['H'], 5); muts.append(('offdiag x5', m))
        m = copy.deepcopy(r); m['idx'] = nonrep; muts.append(('non-rep idx', m))
        for name, m in muts:
            why, k = V.check_clique(m, rays, bases, reps_set)
            if why is None and k >= 7:
                acc_cl.append([name, r['idx']])
            else:
                rej_cl += 1
        # 6-word sub-clique must not count as a 7-clique
        m = copy.deepcopy(r); m['clique_numeric'] = m['clique_numeric'][:6]
        why, k = V.check_clique(m, rays, bases, reps_set)
        if why is None and k >= 7:
            acc_cl.append(['6-word clique', r['idx']])
        else:
            rej_cl += 1
    res['dead_mutants_rejected'] = rej_dead
    res['dead_mutants_accepted'] = acc_dead
    res['clique_mutants_rejected'] = rej_cl
    res['clique_mutants_accepted'] = acc_cl
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(HERE, 'negctrl_mine_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
