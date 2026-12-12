import time, numpy as np
from fl_common import *
t=time.time()
S=Setup()
print('rays',len(S.C.rays),'lines',S.nl,'planes',len(S.planes),'gens',S.ng,'%.1fs'%(time.time()-t))
# incidence of special lines
from collections import Counter
inc=[S.C.incidence(v) for v in S.lines]
print('incidence size hist', Counter(len(i) for i in inc))
# settings hit
print('settings-hit hist', Counter(len(set(S.C.slot[s][0] for s in i)) for i in inc))
print('mask sizes lines', sorted(Counter(popcount(m) for m in S.masks[:S.nl]).items()))
print('mask sizes planes', sorted(Counter(popcount(m) for m in S.masks[S.nl:]).items()))
t=time.time()
sym=S.symmetries()
print('symmetries',len(sym),'%.1fs'%(time.time()-t))
# word orbits
seen=np.zeros(NW,bool); orbits=[]
for i in range(NW):
    if seen[i]: continue
    orb=set(int(s['word_perm'][i]) for s in sym)
    for j in orb: seen[j]=True
    orbits.append(sorted(orb))
print('word orbits',len(orbits), Counter(len(o) for o in orbits))
# generator orbits
seen=set(); gorb=[]
for g in range(S.ng):
    if g in seen: continue
    o=set(s['gen_perm'][g] for s in sym); seen|=o; gorb.append(sorted(o))
print('gen orbits',len(gorb),[ (len(o), len(inc[o[0]]) if o[0]<S.nl else 'plane', popcount(S.masks[o[0]])) for o in gorb])
for o in gorb:
    g=o[0]
    if g<S.nl:
        v=S.lines[g]; v=v/v[np.argmax(np.abs(v)>1e-9)]
        print(g, np.round(v,4), sorted(S.C.slot[s] for s in inc[g]))
# timing cone test
G=np.eye(3)
fc=FastCone(S,G)
import random
t=time.time(); cnt=0
for w in range(0,NW,50):
    fc.feasible(S.elig_word[w]); cnt+=1
print('cone tests',cnt,'%.4fs each'%((time.time()-t)/cnt), 'all feasible', all(fc.cache.values()))
