#!/usr/bin/env python3
"""Verifier C4-stress: independent membership check of E2's stored points.
For every orbit in E2's wset7.jsonl:
  * every directional maximiser G_d: tr(D_d G_d) vs reported ext, and the
    worst primal distance max_w dist(G_d, K_w) (own oracle, all 2187 words
    via exact prefix pruning at 1e-9);
  * for the stored witness: radial scan G_t = I/3 + t (G_w - I/3),
    t in {0.5, 1.0, 1.1, 1.5}; Schmidt conditions at G_w.
Numerical.  Usage: witness_check.py OUT.jsonl"""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_lib as L
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'


def mat(Gl):
    return np.array([[complex(*z) for z in row] for row in Gl])


def main():
    out = sys.argv[1]
    rays, bases = L.load_library()
    orc = L.Oracle(rays)
    rows = [json.loads(l) for l in open(E2 + 'wset7.jsonl')]
    done = set()
    if os.path.exists(out):
        done = {tuple(json.loads(l)['idx']) for l in open(out)}
    Ds = L.gellmann()
    I3 = np.eye(3) / 3
    with open(out, 'a') as f:
        for r in rows:
            idx = tuple(r['idx'])
            if idx in done:
                continue
            t0 = time.time()
            B7 = [bases[b] for b in idx]
            rec = {'idx': list(idx), 'dirs': []}
            for d in r['directions']:
                G = mat(d['G'])
                D = d['sign'] * Ds[d['k']]
                trDG = float(np.real(np.trace(D @ G)))
                trG = float(np.real(np.trace(G)))
                leaves, nc = L.max_violation(orc, B7, L.coords(G / trG))
                rec['dirs'].append({'k': d['k'], 'sign': d['sign'], 'ext': d['ext'], 'trDG': trDG, 'trG': trG,
                                    'min_eig': float(np.linalg.eigvalsh(G).min()),
                                    'worst_dist': leaves[0][0] if leaves else 0.0,
                                    'n_gt_1e-9': len(leaves), 'n_gt_1e-8': sum(1 for x in leaves if x[0] > 1e-8),
                                    'n_gt_1e-7': sum(1 for x in leaves if x[0] > 1e-7),
                                    'worst_word': list(leaves[0][3]) if leaves else None})
            if 'witness' in r:
                Gw = mat(r['witness']['G'])
                scan = []
                for t in (0.5, 1.0, 1.1, 1.5):
                    G = I3 + t * (Gw - I3)
                    leaves, nc = L.max_violation(orc, B7, L.coords(G))
                    scan.append({'t': t, 'worst_dist': leaves[0][0] if leaves else 0.0, 'n_gt_1e-9': len(leaves),
                                 'n_gt_1e-7': sum(1 for x in leaves if x[0] > 1e-7)})
                ev = np.sort(np.linalg.eigvalsh(Gw))[::-1]
                s = np.sqrt(np.maximum(ev, 0))
                rec['witness'] = {'dist_from_I3': float(np.linalg.norm(Gw - I3)), 'eig': ev.tolist(),
                                  'schmidt_tri_slack': float(s[1] + s[2] - s[0]), 's1_over_s3': float(s[0] / s[2]),
                                  's1_lt_s2_plus_s3': bool(s[0] < s[1] + s[2]), 's1_le_26_s3': bool(s[0] <= 26 * s[2]),
                                  'radial_scan': scan}
            rec['time'] = time.time() - t0
            f.write(json.dumps(rec) + '\n'); f.flush()
            wd = max(x['worst_dist'] for x in rec['dirs'])
            print(idx, 'worst dist over 16 maximisers %.2e' % wd,
                  'scan', [(s_['t'], '%.1e' % s_['worst_dist']) for s_ in rec.get('witness', {}).get('radial_scan', [])],
                  '%.1fs' % rec['time'], flush=True)


if __name__ == '__main__':
    main()
