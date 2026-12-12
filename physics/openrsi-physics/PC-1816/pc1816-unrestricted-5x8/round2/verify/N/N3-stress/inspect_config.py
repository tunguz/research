import os, sys, json
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT,'search'))
import numpy as np
import library_sweep as LS
rays = LS.library('e57'); bases = LS.bases_of(rays)
print('rays', len(rays), 'bases', len(bases))
idx=[10,11,12,14,16,19]
w6 = np.exp(2j*np.pi/6)
def exact(v):
    # entries 0 or 6th roots of unity times 1/sqrt(nnz), up to a global phase: express v/v[first nz] in powers of w6
    nz=[i for i in range(3) if abs(v[i])>1e-9]
    ph=v[nz[0]]/abs(v[nz[0]])
    out=[]
    for i in range(3):
        if abs(v[i])<1e-9: out.append(None); continue
        z=v[i]/ph*np.sqrt(len(nz))
        k=int(round(np.angle(z)/(2*np.pi/6)))%6
        assert abs(z-w6**k)<1e-9
        out.append(k)
    return out
for b in idx:
    print(b, bases[b], [exact(rays[i]) for i in bases[b]])
d=json.load(open(os.path.join(ROOT,'round2/anystate/results/unresolved_cg2.json')))
mu=np.array(d['final_mu'])
print('sum mu', mu.sum(), 'nnz', int((mu>1e-9).sum()), 'max', mu.max())
vals,counts=np.unique(np.round(mu[mu>1e-9],6),return_counts=True)
print('weight values', list(zip(vals.tolist(),counts.tolist())))
cols=[int(c,16) for c in d['final_columns_hex']]
sz=[bin(c).count('1') for c in cols]
from collections import Counter
print('ncols', len(cols), 'size hist', sorted(Counter(sz).items()))
