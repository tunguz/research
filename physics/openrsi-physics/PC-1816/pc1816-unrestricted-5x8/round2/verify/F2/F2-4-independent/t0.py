import time, json, collections
import numpy as np
from indep import Model, hm, bb_max
t=time.time()
M=Model()
print('def_match', M.def_match, 'lines', M.nl, 'gens', M.ng, 'words', M.nw, '%.1fs'%(time.time()-t))
print('incidence hist', collections.Counter(len(i) for i in M.line_inc))
print('line mask sizes', collections.Counter(int(M.gen_mask[g].sum()) for g in range(M.nl)))
U='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data/'
d=json.load(open(U+'fixed_I.json'))
G=hm(d['G_hvec'])
mu=np.zeros(M.nw)
for k,v in d['mu'].items(): mu[int(k)]=v
sup=[int(k) for k in d['mu'] if d['mu'][k]>1e-9]
t=time.time()
best,bs,nodes,comp=bb_max(M,G,mu,sup)
print('I: sum mu',mu.sum(),'support',len(sup),'max mu(T)',best,'set',bs,'nodes',nodes,comp,'%.1fs'%(time.time()-t))
