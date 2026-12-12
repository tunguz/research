#!/usr/bin/env python3
"""Positive controls for the C3 pipeline (read-only on the families folder):
re-run run_eval.evaluate on Cabello (eis3_0:S5 and its Fourier twin
mubF6_s4:000|003|012|015) and the real analogue (real3_0:S5); run the W SDP
(wset.max_lmin) on Cabello, which must be feasible with tmax ~ 1/3.
Also checks the overlap pattern of mubF6_s4:000|001|002|004 vs Cabello."""
import sys, os, json, time
sys.dont_write_bytecode = True
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
import warnings; warnings.filterwarnings('ignore')
import numpy as np
import fam_common as FC
import run_eval as RE
import wset
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'positive_controls.json')
cf = {}
for f in ['cfg_eis.json', 'cfg_mubF6.json', 'cfg_real_S5.json']:
    for c in json.load(open(os.path.join(FAM, 'data', f))):
        cf[c['name']] = c
res = {}
for nm in ['eis3_0:S5', 'mubF6_s4:000|003|012|015', 'real3_0:S5']:
    t = time.time()
    r = RE.evaluate((nm, cf[nm]['alice'], {}))
    res[nm] = {k: r.get(k) for k in ('m', 'target', 'unexcludable_words', 'proj_lp_cons', 'proj_milp_cons', 'povm_lp', 'povm_lp_complete',
                                      'povm_lower', 'povm_int_upper', 'povm_int_sizes', 'error')}
    res[nm]['wall'] = round(time.time() - t, 1)
    print(nm, res[nm], flush=True)
al = FC.distinct_bases(RE.to_alice(cf['eis3_0:S5']['alice']))
w = wset.max_lmin(al)
res['W_cabello'] = {k: w.get(k) for k in ('status', 'tmax', 'eig')}
print('W cabello', res['W_cabello'], flush=True)


def overlaps(al):
    pats = []
    for i in range(1, len(al)):
        for j in range(i + 1, len(al)):
            O = np.array([[abs(np.vdot(a, b)) ** 2 for b in al[j]] for a in al[i]])
            pats.append(tuple(sorted(np.round(O.ravel(), 4))))
    return sorted(set(pats))


res['overlap_patterns'] = {}
for nm in ['eis3_0:S5', 'mubF6_s4:000|003|012|015', 'mubF6_s4:000|001|002|004']:
    al = FC.distinct_bases(RE.to_alice(cf[nm]['alice']))
    res['overlap_patterns'][nm] = [list(p) for p in overlaps(al)]
    print(nm, 'copy-copy overlap patterns', overlaps(al))
json.dump(res, open(OUT, 'w'), indent=1, default=str)
