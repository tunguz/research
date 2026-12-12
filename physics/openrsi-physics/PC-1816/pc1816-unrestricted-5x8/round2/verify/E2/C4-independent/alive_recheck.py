"""Verifier C4: robust re-check of I/3 in W (all words) for orbits whose first-pass max distance
at I/3 exceeded 1e-9 (re-solve with tight settings, keep the smaller upper bound).  Numerical."""
import json, sys, os, itertools, numpy as np, clarabel
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlib
from witness_recheck import robust_maxdist
st2 = clarabel.DefaultSettings(); st2.verbose = False; st2.max_iter = 1000
st2.tol_gap_abs = 1e-12; st2.tol_gap_rel = 1e-12; st2.tol_feas = 1e-12; st2.tol_ktratio = 1e-10
st2.equilibrate_enable = False
M = [json.loads(l) for l in open('w143_tol1e-8.jsonl')]
out = []
for d in M:
    if d['maxdist_at_I3_allwords'] > 1e-9:
        cfg = wlib.Config(d['idx'])
        (wd, ww), nre = robust_maxdist(cfg, wlib.h2x(np.eye(3) / 3), st2)
        out.append({'idx': d['idx'], 'first_pass': d['maxdist_at_I3_allwords'], 'robust_maxdist': wd, 'worst_word': ww})
        print(out[-1], flush=True)
json.dump({'n_rechecked': len(out), 'max_robust': max([o['robust_maxdist'] for o in out], default=0.0),
           'n_first_pass_le_1e-9': sum(1 for d in M if d['maxdist_at_I3_allwords'] <= 1e-9), 'records': out},
          open('alive_recheck.json', 'w'), indent=1)
