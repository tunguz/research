#!/usr/bin/env python3
"""Negative controls for indep_lb.py (is the independent dual check able to
reject a dual vector that is NOT feasible?) and an independent numerical
re-check of the dead word of each of the 9 round-one near-threshold orbits.

(1) For each record, mutate the stored dual mu: add one word u not in the
    support with weight 1, where u differs from a support word in exactly
    one setting.  A mutant is 'rejected' if the decision search finds an
    uncertified set of weight > 1.  Also mutate by raising one support entry
    to 1.5 (must be rejected unless that singleton is unexcludable).
(2) For the 9 round-one orbits with bounds in (6, 6.05], test the stored
    dead word with indep_lb.Inst.certify_infeasible (own generators, own
    verified dual certificate).  Numerical.
Usage: negctrl_indep.py OUT.json"""
import itertools
import json
import os
import random
import sys

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_lb as IL
import ub_check as UB

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TR = os.path.join(ROOT, 'round2', 'e57', 'seven', 'results')


def main():
    import library_sweep as LS
    LS.init('e57')
    out = {'mutants': [], 'dead9': []}
    recs = [json.loads(l) for l in open(os.path.join(TR, 'reexam.jsonl'))]
    recs += [json.loads(l) for l in open(os.path.join(TR, 'reexam_r1alive.jsonl'))]
    rng = random.Random(5)
    for rec in recs[::3]:
        alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in rec['idx']]
        words = list(itertools.product(*[range(3) for _ in range(7)]))
        widx = {w: i for i, w in enumerate(words)}
        mu0 = {int(w): float(v) for w, v in rec['best_mu_clarabel']['mu'] if v > 1e-12}
        supp = list(mu0)
        # (a) add a neighbour word with weight 1
        for trial in range(2):
            w = words[rng.choice(supp)]
            x = rng.randrange(7)
            o = rng.choice([t for t in range(3) if t != w[x]])
            u = list(w); u[x] = o; u = widx[tuple(u)]
            if u in mu0:
                continue
            mu = dict(mu0); mu[u] = 1.0
            I = IL.Inst(alice)
            d = UB.indep_dual(I, words, mu)
            out['mutants'].append({'idx': rec['idx'], 'kind': 'add-neighbour', 'word': u,
                                   'rejected': not d['U_le_1_certified'], 'heavy': d['heavy_uncertified_set']})
        # (b) raise one support entry to 1.5
        w = rng.choice(supp)
        mu = dict(mu0); mu[w] = 1.5
        I = IL.Inst(alice)
        d = UB.indep_dual(I, words, mu)
        out['mutants'].append({'idx': rec['idx'], 'kind': 'raise-to-1.5', 'word': w,
                               'rejected': not d['U_le_1_certified'], 'heavy': d['heavy_uncertified_set']})
        print(out['mutants'][-3:], flush=True)
    # (2) dead words of the 9 round-one near-threshold orbits
    orb = {}
    for line in open(os.path.join(TR, 'orbits7.jsonl')):
        o = json.loads(line)
        orb[tuple(o['idx'])] = o
    r1 = [json.loads(l) for l in open(os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results', 'e57_seven.jsonl'))]
    near = [r for r in r1 if 6.0 < r['lb'] <= 6.05]
    for r in near:
        o = orb[tuple(r['idx'])]
        alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in r['idx']]
        I = IL.Inst(alice)
        w = tuple(o['dead_certificate']['word'])
        lm, pm = I.word_gens(w)
        ok = I.certify_infeasible(lm, pm)
        out['dead9'].append({'idx': r['idx'], 'round1_lb': r['lb'], 'verdict': o['verdict'], 'word': list(w),
                             'track_trace': o['dead_certificate']['trace'], 'indep_certified_unexcludable': ok})
        print(out['dead9'][-1], flush=True)
    json.dump(out, open(sys.argv[1], 'w'), indent=1)
    print('mutants rejected', sum(m['rejected'] for m in out['mutants']), 'of', len(out['mutants']))
    print('dead9 independently certified', sum(d['indep_certified_unexcludable'] for d in out['dead9']), 'of', len(out['dead9']))


if __name__ == '__main__':
    main()
