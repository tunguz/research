import sys, json, time
import numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/E2/C6-independent')
import indep as I
t=time.time()
R=I.library(); B=I.bases_of(R)
print('rays',len(R),'bases',len(B), '%.2fs'%(time.time()-t))
# compare with the archived library (read-only input)
sys.path.insert(0,'/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import library_sweep as LS
LS.init('e57')
ok = len(LS.RAYS)==len(R) and all(abs(abs(np.vdot(I.tocplx(R[i]), LS.RAYS[i]/np.linalg.norm(LS.RAYS[i])))-1)<1e-9 for i in range(len(R)))
print('ray order matches archive:', ok, ' bases match:', [tuple(b) for b in LS.BASES]==B)
recs=[json.loads(l) for l in open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/lb7_pass1.jsonl')]
mism=0
for r in recs[:12]:
    o=I.Orbit(R,B,r['idx'])
    if (o.nl,o.ng)!=(r['n_lines'],r['n_generators']): mism+=1
    print(r['idx'], 'mine', o.nl, o.ng, 'theirs', r['n_lines'], r['n_generators'], 'distinct rays', len(o.dr))
print('mismatch', mism)
