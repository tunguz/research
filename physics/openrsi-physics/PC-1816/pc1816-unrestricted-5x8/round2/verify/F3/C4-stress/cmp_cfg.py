"""Compare bases rebuilt from orbit names with the track's stored configs (ray sets up to phase / conjugation)."""
import os, sys, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_w as IW
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
specs = {}
for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
    for c in json.load(open(os.path.join(FAM, 'data', f))):
        specs[c['name']] = [[np.array([complex(*z) for z in v]) for v in B] for B in c['alice']]
wc = json.load(open(os.path.join(FAM, 'data', 'wclass.json')))
names = sorted(n for n, r in wc.items() if r['W_type'] != 'empty')
def rayset_match(A, B):
    # every basis of A matches some basis of B as a set of rays up to phase
    def bmatch(b1, b2):
        return all(any(abs(abs(np.vdot(u, v)) - 1) < 1e-9 for v in b2) for u in b1)
    return all(any(bmatch(b1, b2) for b2 in B) for b1 in A) and all(any(bmatch(b2, b1) for b1 in A) for b2 in B)
res = {}
for nm in names:
    mine = [[B[:, k] for k in range(3)] for B in IW.bases(nm)]
    st = specs[nm]
    direct = rayset_match(mine, st)
    conj = rayset_match([[u.conj() for u in b] for b in mine], st)
    res[nm] = {'m_mine': len(mine), 'm_stored': len(st), 'match_direct': direct, 'match_conj': conj}
    print(nm, len(mine), len(st), direct, conj)
print('all match (direct):', all(r['match_direct'] for r in res.values()), ' count', len(res))
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'cmp_cfg.json'), 'w'), indent=1)
