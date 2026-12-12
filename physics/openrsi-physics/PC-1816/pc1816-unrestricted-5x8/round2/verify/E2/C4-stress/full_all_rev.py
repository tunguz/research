#!/usr/bin/env python3
"""Verifier C4-stress: relaxation-free W extents.  For every orbit in E2's
jobs_alive_all.json and each of the 16 directions +-D_k, solve
   max tr(D G)  s.t. tr G = 1, G in K_w for ALL words (minimal ray sets)
with Clarabel (and SCS for orbits whose max extent < 1e-6; SCS on the 1e-5-level
ambiguous orbits did not finish in 4 min and was dropped, see full_all.log).  Also checks
I/3 in W with the primal oracle (alive sanity).  Numerical.
Usage: full_all.py OUT.jsonl   (full_all_rev.py: same, jobs in reverse order,
skipping jobs already present in full_all.jsonl; written by the verifier to
use the second core)"""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_lib as L
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'


def main():
    out = sys.argv[1]
    rays, bases = L.load_library()
    orc = L.Oracle(rays)
    jobs = [tuple(i) for l, i in json.load(open(E2 + 'jobs_alive_all.json'))]
    done = set()
    if os.path.exists(out):
        done = {tuple(json.loads(l)['idx']) for l in open(out)}
    Ds = L.gellmann()
    I3_E2 = json.load(open(E2 + '../results.json'))['W_equal_I3']
    jobs = jobs[::-1]
    other = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'full_all.jsonl')
    with open(out, 'a') as f:
        for idx in jobs:
            if idx in done:
                continue
            if idx in {tuple(json.loads(l)['idx']) for l in open(other)}:
                break
            t0 = time.time()
            B7 = [bases[b] for b in idx]
            ms = L.minimal_raysets(B7)
            leaves, nc = L.max_violation(orc, B7, L.coords(np.eye(3) / 3))
            rec = {'idx': list(idx), 'n_minimal_raysets': len(ms),
                   'I3_worst_dist': leaves[0][0] if leaves else 0.0, 'I3_n_leaves_gt_1e-9': len(leaves),
                   'dirs': []}
            for k, D0 in enumerate(Ds):
                for sg in (1, -1):
                    val, G, st = L.full_W_max(orc, ms, sg * D0)
                    ev = np.sort(np.linalg.eigvalsh(G))[::-1]
                    rec['dirs'].append({'k': k, 'sign': sg, 'ext': val, 'status': st,
                                        'dist_from_I3': float(np.linalg.norm(G - np.eye(3) / 3)),
                                        'eig': ev.tolist(),
                                        'G': [[[float(z.real), float(z.imag)] for z in row] for row in G]})
            rec['max_ext'] = max(d['ext'] for d in rec['dirs'])
            if list(idx) in I3_E2:   # SCS cross-check only for E2's W={I/3} orbits (ambiguous ones: see ambig_probe.py)
                rec['scs'] = []
                for k, D0 in enumerate(Ds):
                    for sg in (1, -1):
                        val, G, st = L.full_W_max(orc, ms, sg * D0, solver='scs')
                        rec['scs'].append({'k': k, 'sign': sg, 'ext': val, 'status': st})
                rec['scs_max_ext'] = max(d['ext'] for d in rec['scs'])
            rec['time'] = time.time() - t0
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(idx, 'max_ext %.4e' % rec['max_ext'], 'scs %s' % rec.get('scs_max_ext'),
                  'I3worst %.2e' % rec['I3_worst_dist'], '%.1fs' % rec['time'], flush=True)


if __name__ == '__main__':
    main()
