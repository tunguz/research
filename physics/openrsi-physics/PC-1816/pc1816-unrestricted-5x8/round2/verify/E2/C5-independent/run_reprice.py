#!/usr/bin/env python3
"""Verifier C5: independent re-pricing of the track's final dual vectors and
independent dead-word scan of the nine round-one near-threshold orbits.
Reads only input data from the track's results; all model/oracle code is in
myoracle.py (own implementation, HiGHS LP + cutting planes, no conic solver).
Usage: run_reprice.py OUT.jsonl [--procs 2]"""
import os
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import json
import sys
import time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors/results/'


def job_reprice(arg):
    sys.path.insert(0, HERE)
    import numpy as np
    import myoracle as MO
    src, rec = arg
    t = time.time()
    rays, bases = MO.e57()
    C = MO.Config(rays, bases, rec['idx'])
    mu = np.zeros(len(C.words))
    for w, v in rec['best_mu_clarabel']['mu']:
        mu[w] = v
    best, bestT, nfeas, nsupp = C.price(mu)
    lb = float(mu.sum() / max(1.0, best))
    out = {'kind': 'reprice', 'src': src, 'idx': rec['idx'], 'sum_mu': float(mu.sum()), 'supp': nsupp,
           'U_mine': float(best), 'argmax_T': bestT, 'lb_mine': lb,
           'lb_track_converged': rec['converged_run']['lb'], 'restricted_lp_track': rec['converged_run']['restricted_lp'],
           'status_track': rec['converged_run']['status'], 'lb_scs_track': rec['scs_check']['lb_scs'],
           'U_scs_track': rec['scs_check']['U_scs'], 'U_clarabel_track': rec['scs_check']['U_clarabel'],
           'feasible_sets_by_size': nfeas, 'oracle': C.stats, 'n_lines': C.nl, 'n_planes': len(C.planes),
           'time': time.time() - t}
    # singletons of the whole orbit must all be feasible (alive orbit at G = I): full scan
    t2 = time.time()
    dead = [i for i in range(len(C.words)) if not C.decide(C.elig[i])]
    out['n_unexcludable_words_mine'] = len(dead)
    out['unexcludable_examples'] = dead[:5]
    out['scan_time'] = time.time() - t2
    out['oracle_after_scan'] = C.stats
    return out


def job_dead(arg):
    sys.path.insert(0, HERE)
    import myoracle as MO
    idx, r1lb, drec = arg
    t = time.time()
    rays, bases = MO.e57()
    C = MO.Config(rays, bases, idx)
    cw = drec['certified_word']
    w = [int(z) for z in cw['word']] if not isinstance(cw['word'], str) else json.loads(cw['word'])
    i = sum(o * 3 ** (6 - x) for x, o in enumerate(w))
    cert_inf = not C.decide(C.elig[i])
    cert_val = C.cache[C.elig[i]][1]
    dead = [j for j in range(len(C.words)) if not C.decide(C.elig[j])]
    return {'kind': 'dead', 'idx': idx, 'round1_lb': r1lb, 'certified_word': w,
            'certified_word_infeasible_mine': cert_inf, 'certified_word_margin': None if cert_val is None else float(cert_val),
            'n_unexcludable_mine': len(dead), 'n_dead_numerical_track': drec.get('n_dead_numerical'),
            'examples': dead[:10], 'oracle': C.stats, 'time': time.time() - t}


def main():
    out = sys.argv[1]
    procs = 2
    if '--procs' in sys.argv:
        procs = int(sys.argv[sys.argv.index('--procs') + 1])
    jobs = []
    for fn in ('reexam.jsonl', 'reexam_r1alive.jsonl'):
        for line in open(TR + fn):
            r = json.loads(line)
            jobs.append(('reprice', (fn, r)))
    r1 = [json.loads(l) for l in open(SURV + 'e57_seven.jsonl')]
    near = sorted([(r['lb'], r['idx']) for r in r1 if r.get('lb') is not None and 6 < r['lb'] <= 6.05])
    dead = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(TR + 'dead7_exact.jsonl')}
    for lb, idx in near:
        jobs.append(('dead', (idx, lb, dead[tuple(idx)])))
    print('jobs', len(jobs), 'near round-one', len(near), flush=True)
    t = time.time()

    def dispatch(j):
        return j

    with open(out, 'w') as f, Pool(procs) as P:
        rs = [P.apply_async(job_reprice if k == 'reprice' else job_dead, (a,)) for k, a in jobs]
        for n, r in enumerate(rs):
            x = r.get()
            f.write(json.dumps(x, default=float) + '\n')
            f.flush()
            if x['kind'] == 'reprice':
                print(n, '%.0fs' % (time.time() - t), x['idx'], 'U_mine %.6f lb_mine %.6f | track lb %s scs %s' %
                      (x['U_mine'], x['lb_mine'], x['lb_track_converged'], x['lb_scs_track']),
                      'dead_scan', x['n_unexcludable_words_mine'], 'amb', x['oracle_after_scan']['ambiguous'],
                      'minmargin', x['oracle_after_scan']['min_infeasible_margin'], flush=True)
            else:
                print(n, '%.0fs' % (time.time() - t), 'DEAD', x['idx'], x['round1_lb'], 'cert_inf', x['certified_word_infeasible_mine'],
                      'n_unexc_mine', x['n_unexcludable_mine'], 'track', x['n_dead_numerical_track'],
                      'amb', x['oracle']['ambiguous'], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
