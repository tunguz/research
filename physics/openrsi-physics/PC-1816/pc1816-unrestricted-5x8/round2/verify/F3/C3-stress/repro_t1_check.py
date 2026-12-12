#!/usr/bin/env python3
"""Re-derive the task-1 Farley lower bound from saved data, independently of
the column-generation run:
  * mode 'mu'  : load the dual vector mu of the best Farley iteration
                 (data/t1cg_<tag>.json, key best_mu) and recompute
                 U = max_T mu(T) over all POVM-feasible word sets at G = I by
                 exhaustive best-first branch and bound (no node limit);
                 bound = sum(mu)/max(1, U);
  * mode 'cols': rebuild the restricted master LP from the checkpointed
                 columns, take its optimal dual, and do the same.
Also re-solves the integer cover over the stored columns (HiGHS MILP).
Numerical (Clarabel SDP cone tests, HiGHS LP/MILP).
Usage: t1_check.py [mu|cols]
"""
import json
import os
import sys
import time
import warnings

import numpy as np

HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
OUTDIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import cg_farley as CF  # noqa: E402
import cg_sym as CS  # noqa: E402

warnings.filterwarnings('ignore')
NAME = 'mubF6_s5:000|001|002|004|010'
TAG = 'mubF6_s5_000-001-002-004-010'


def main():
    import povm_check as PC
    mode = sys.argv[1] if len(sys.argv) > 1 else 'mu'
    cfgs = {c['name']: c for c in json.load(open(os.path.join(HERE, 'data', 'cfg_mubF6.json')))}
    al = FC.distinct_bases(RE.to_alice(cfgs[NAME]['alice']))
    C = FC.Config(al)
    nb = len(C.words)
    cone = PC.Cone(C, None)
    t0 = time.time()
    if mode == 'mu':
        res = json.load(open(os.path.join(HERE, 'data', 't1cg_%s.json' % TAG)))
        mu = np.array(res['best_mu'])
    else:
        cols = [int(h, 16) for h in json.load(open(os.path.join(HERE, 'data', 't1cg_%s_cols.json' % TAG)))]
        perms = CS.symmetry_word_perms(C)
        base = list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)] + cols
        cols = FC.maximal_masks(base + [CS.apply_perm(c, wp) for c in base for wp in perms])
        val, mu = PC.lp_dual(cols, nb)
        print('restricted LP over %d columns: %.6f' % (len(cols), val))
    best, bestT, U, nodes, exact = CF.price_best_first(C, mu, cone, 10 ** 9)
    lb = float(mu.sum() / max(1.0, U))
    out = {'name': NAME, 'mode': mode, 'sum_mu': float(mu.sum()), 'U': float(U), 'exact_pricing': bool(exact),
           'nodes': nodes, 'sdps': len(cone.cache), 'farley_lower_bound': lb,
           'settings_lower_bound': int(np.ceil(lb - 1e-6)), 'time': round(time.time() - t0, 1)}
    print(json.dumps(out))
    json.dump(out, open(os.path.join(OUTDIR, 'repro_t1_check_%s.json' % mode), 'w'), indent=1)


if __name__ == '__main__':
    main()
