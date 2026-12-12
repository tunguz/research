# Orbit sizes of the three weighted-word representatives under the 48 signed permutations
# (exact; standalone, reuses no checker code).
import itertools, json
from math import gcd
def canon(v):
    g=0
    for c in v: g=gcd(g,abs(c))
    v=tuple(c//g for c in v)
    for c in v:
        if c: return v if c>0 else tuple(-x for x in v)
cols=[(1,2,2),(2,1,-2),(2,-2,1)]
fb=[((1,0,0),(0,1,0),(0,0,1))]
for s,t in itertools.product((-1,1),repeat=2):
    fb.append(tuple(canon((c[0],s*c[1],t*c[2])) for c in cols))
G=[]
for p in itertools.permutations(range(3)):
    for sg in itertools.product((1,-1),repeat=3):
        G.append(lambda v,p=p,sg=sg: canon(tuple(sg[i]*v[p[i]] for i in range(3))))
out={}
allw=set()
for idx,w in [((0,0,0,0,0),2),((0,0,1,2,1),1),((0,1,1,2,2),1)]:
    word=frozenset(fb[x][i] for x,i in enumerate(idx))
    orb={frozenset(g(a) for a in word) for g in G}
    out[str(idx)]=dict(weight=w,orbit_size=len(orb))
    assert not (orb & allw)
    allw|=orb
out['total_words']=len(allw)
print(json.dumps(out))
