#!/usr/bin/env python3
"""Verifier C4-stress: interior-point re-check for the 131 'clearly larger'
orbits.  At G_t = I/3 + t (G_w - I/3) (G_w = E2's stored witness), t in
{0.9, 1.0}: all words are scanned with the Clarabel primal oracle (prefix
pruning at 1e-9); every word flagged > 1e-9 is re-solved with SCS (eps 1e-11).
Reports the max over words of min(Clarabel, SCS) honest residual bound.
Numerical.  Usage: interior_recheck.py OUT.jsonl"""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_lib as L
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/'


def main():
    out = sys.argv[1]
    R = json.load(open(E2 + 'results.json'))
    big = [tuple(i) for i in R['W_larger_than_I3']]
    rows = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(E2 + 'results/wset7.jsonl')}
    rays, bases = L.load_library()
    oc = L.Oracle(rays, 'clarabel'); osc = L.Oracle(rays, 'scs')
    I3 = np.eye(3) / 3
    done = set()
    if os.path.exists(out):
        done = {tuple(json.loads(l)['idx']) for l in open(out)}
    with open(out, 'a') as f:
        for idx in big:
            if idx in done:
                continue
            t0 = time.time()
            B7 = [bases[b] for b in idx]
            Gw = np.array([[complex(*z) for z in row] for row in rows[idx]['witness']['G']])
            rec = {'idx': list(idx), 'dist_from_I3_witness': float(np.linalg.norm(Gw - I3)), 'points': []}
            for t in (0.9, 1.0):
                g = L.coords(I3 + t * (Gw - I3))
                leaves, nc = L.max_violation(oc, B7, g)
                worst = 0.0; worst_word = None; n_scs_gt_1e9 = 0
                for ub, s, st, w in leaves:
                    rs = sorted(set(B7[x][o] for x, o in enumerate(w)))
                    ub2, s2, st2 = osc.dist(rs, g)
                    b = min(ub, ub2)
                    if b > 1e-9:
                        n_scs_gt_1e9 += 1
                    if b > worst:
                        worst, worst_word = b, list(w)
                rec['points'].append({'t': t, 'n_clarabel_flagged': len(leaves), 'n_after_scs_gt_1e-9': n_scs_gt_1e9,
                                      'worst_bound': worst, 'worst_word': worst_word})
            rec['time'] = time.time() - t0
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(idx, [(p['t'], p['n_clarabel_flagged'], '%.1e' % p['worst_bound']) for p in rec['points']],
                  '%.1fs' % rec['time'], flush=True)


if __name__ == '__main__':
    main()
