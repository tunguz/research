#!/usr/bin/env python3
"""Positive controls, single process: re-run the track's run_eval.evaluate on Cabello's
configuration in both encodings present in the family data (eis3_0:S5 and the Fourier
phase-copy orbit mubF6_s4:000|003|012|015, which is {000,003,030,033} after the
column-shift normalisation, i.e. Cabello's std + F + three coordinate-sign flips of F).
Expect: all words excludable at I, POVM fractional cover 9 (complete), integer cover 9.
Also: slack W test (as p4) for eis9_5:Z6c_01_o6 restricted to its unexcludable words plus
150 random words (positive slack on a subset => full W empty).
Writes p5_results.json.  Numerical.
"""
import json
import os
import sys
import warnings

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402

warnings.filterwarnings('ignore')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p5_results.json')


def slack_subset(al, words):
    import cvxpy as cp
    import wset
    C = FC.Config(al)
    G = cp.Variable((3, 3), hermitian=True)
    s = cp.Variable(nonneg=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 1]
    planes = {C.slot[q]: wset.plane_basis(a) for q, a in enumerate(C.rays)}
    for w in words:
        Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(C.m)]
        acc = 0
        for x, Y in enumerate(Ys):
            acc = acc + planes[(x, w[x])] @ Y @ planes[(x, w[x])].conj().T
        D = acc - G
        cons += [cp.norm(cp.hstack([cp.real(cp.vec(D)), cp.imag(cp.vec(D))]), 2) <= s] + [Y >> 0 for Y in Ys]
    prob = cp.Problem(cp.Minimize(s), cons)
    prob.solve(solver=cp.CLARABEL)
    return {'status': prob.status, 'd_star': None if s.value is None else float(s.value)}


def main():
    import povm_check as PC
    out = {}
    cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', 'cfg_queue1.json')))}
    for nm in ['eis3_0:S5', 'mubF6_s4:000|003|012|015']:
        rec = RE.evaluate((nm, cfgs[nm]['alice'], {'node_limit': 300_000, 'cg': True}))
        out[nm] = {k: rec.get(k) for k in ('m', 'target', 'unexcludable_words', 'povm_lp', 'povm_lp_complete',
                                           'povm_lower', 'povm_int_upper', 'povm_int_sizes', 'time')}
        print(nm, out[nm], flush=True)
        json.dump(out, open(OUT, 'w'), indent=1)
    nm = 'eis9_5:Z6c_01_o6'
    al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
    C = FC.Config(al)
    cone = PC.Cone(C, None)
    exc = RE.word_excludable(C, cone)
    bad = [w for w in range(len(C.words)) if not (exc >> w) & 1]
    rng = np.random.default_rng(0)
    others = [w for w in range(len(C.words)) if w not in bad]
    sub = bad + [int(x) for x in rng.choice(others, size=150, replace=False)]
    r = slack_subset(al, [C.words[w] for w in sub])
    r.update({'unexcludable_at_I': len(bad), 'subset_size': len(sub)})
    rb = slack_subset(al, [C.words[w] for w in bad])
    r['bad_only'] = rb
    out[nm + ' slack'] = r
    print(nm, r, flush=True)
    json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
