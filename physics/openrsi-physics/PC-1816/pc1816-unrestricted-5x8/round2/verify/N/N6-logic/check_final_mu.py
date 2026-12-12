#!/usr/bin/env python3
"""Independent re-check (verifier N6-logic, NUMERICAL) of track N's converged
fractional cover 37.2 at G = I for E57 [10,11,13,14,16,18,19]
(anystate/results/symcg_I_10-11-13-14-16-18-19.json: final_mu, final columns).

Checks:
  (i)   the stored word list equals PC.Config(core.alice_from(...)).words;
  (ii)  mu >= 0 and sum(mu);
  (iii) max over stored master columns of mu(column) (dual feasibility on the master);
  (iv)  every stored master column is cone-feasible at I (FastCone), i.e. the
        master LP value is a genuine upper bound on the fractional cover;
  (v)   U = max mu(T) over ALL cone-feasible word sets recomputed with the
        CONSERVATIVE oracle of robust_U_check.ConsCone (distance <= tol counts
        as feasible; unclear solver status counts as feasible), for tol 1e-6
        and 1e-4 -> Farley bound sum(mu)/max(1, U).
Output: check_final_mu_10-11-13-14-16-18-19.json
"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import robust_U_check as R  # noqa: E402  (sets up paths, ConsCone)
import numpy as np  # noqa: E402

core, FG, PC = R.core, R.FG, R.PC


def main():
    fn = os.path.join(R.ANY, 'results', 'symcg_I_10-11-13-14-16-18-19.json')
    d = json.load(open(fn))
    idx = d['idx']
    C = PC.Config(core.alice_from('e57', idx))
    out = {'idx': idx, 'claimed': d['best_farley_lb'], 'complete': d['complete']}
    out['words_match'] = [list(w) for w in C.words] == d['words']
    mu = np.array(d['final_mu'])
    out['mu_min'] = float(mu.min())
    out['sum_mu'] = float(mu.sum())
    cols = [int(h, 16) for h in d['final_columns_hex']]
    nb = len(C.words)

    def wsum(mk):
        s = 0.0
        x = mk
        while x:
            low = x & -x
            s += mu[low.bit_length() - 1]
            x ^= low
        return s
    out['n_cols'] = len(cols)
    out['max_mu_on_master_cols'] = max(wsum(c) for c in cols)
    cone = FG.FastCone(C, G=np.eye(3))
    t0 = time.time()
    bad = [hex(c) for c in cols if not cone.feasible(FG.col_elig(cone, c))]
    out['master_cols_not_cone_feasible'] = len(bad)
    out['t_cols'] = round(time.time() - t0, 1)
    print(json.dumps(out), flush=True)
    for tol in (1e-6, 1e-4):
        R.ConsCone.tol = tol
        R.ConsCone.unclear = 0
        R.ConsCone.near = 0
        cc = R.ConsCone(C, G=np.eye(3))
        t1 = time.time()
        best, bestT, U, nodes, exact = FG.price_deadline(C, mu, cc, 10 ** 9, deadline=time.time() + 600)
        rec = {'tol_dist': tol, 'U_conservative': float(U), 'best': float(best), 'exact': bool(exact), 'nodes': nodes,
               'nsolve': cc.nsolve, 'unclear_counted_feasible': R.ConsCone.unclear,
               'farley_lb_conservative': float(mu.sum() / max(1.0, U)), 'time': round(time.time() - t1, 1)}
        out['conservative_tol_%g' % tol] = rec
        print(json.dumps(rec), flush=True)
    out['label'] = 'numerical'
    json.dump(out, open(os.path.join(HERE, 'check_final_mu_10-11-13-14-16-18-19.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
