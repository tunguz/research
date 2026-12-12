"""Map the track's 108 active words (W_A) to my indexing via ray matching and count orbits under my group;
also check W_A's relaxation status (W subset W_A trivially) and which orbits are the critical words."""
import os, sys, json
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import numpy as np, itertools
from ind import *
Fq=Fourier()
sys.path.insert(0,'/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape')
import fl_common as FL
S=FL.Setup()
C=S.C
# their rays per (x,o)
def same(u,v): return abs(abs(np.vdot(u,v))-1)<1e-8
mp={}
for s,(x,o) in enumerate(C.slot):
    a=C.rays[s]
    hits=[(x2,o2) for x2,B in enumerate(Fq.rays) for o2,b in enumerate(B) if same(a,b)]
    assert len(hits)==1, hits
    mp[(x,o)]=hits[0]
xs=set((x,hits[0]) for (x,o),hits in [((k[0],k[1]),[v[0]]) for k,v in mp.items()])
print('their setting -> my setting:', sorted(set((k[0],v[0]) for k,v in mp.items())))
def to_mine(i):
    w=S.words[i]; w2=[None]*7
    for x,o in enumerate(w):
        x2,o2=mp[(x,o)]; w2[x2]=o2
    return Fq.words.index(tuple(w2))
A=json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape/w_map.jsonl.active.json'))
Am=sorted(to_mine(i) for i in A)
grp=monomial_group(Fq.rays)
def wperm(U,cj,w):
    w2=[None]*7
    for x,o in enumerate(w):
        a=Fq.rays[x][o]; im=U@(np.conj(a) if cj else a)
        hit=[(x2,o2) for x2,B in enumerate(Fq.rays) for o2,b in enumerate(B) if same(im,b)]
        x2,o2=hit[0]; w2[x2]=o2
    return Fq.words.index(tuple(w2))
Aset=set(Am); orbits=[]; seen=set()
for i in Am:
    if i in seen: continue
    orb=set(wperm(U,cj,Fq.words[i]) for U,cj,P,ph in grp)
    seen|=orb; orbits.append(sorted(orb))
closed=all(set(o)<=Aset for o in orbits)
print('active words',len(A),'distinct mapped',len(set(Am)),'orbits',len(orbits),'sizes',[len(o) for o in orbits],'closed under group',closed)
json.dump({'n_active':len(A),'orbit_sizes':[len(o) for o in orbits],'closed':closed,'active_my_index':Am},open('t_orbits.json','w'))
