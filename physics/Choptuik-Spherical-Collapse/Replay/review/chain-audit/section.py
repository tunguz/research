"""Additional checks for stage3.md."""
if not __debug__:
    raise RuntimeError("run without -O")
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import json
R=Path('review/retention-independent')
axis=json.loads((R/'axis.json').read_bytes())
d=json.loads((R/'coefficients.json').read_bytes())
m=d['phases']
assert len(d['rows'])==m==2048 and d['scale']==10**18
Q=2**160
def ceil(x): return -(-x//1)
def up(x,k): return (x+k-1)//k
def atan(n):
    s=sum(F((-1)**i,n**(2*i+1)*(2*i+1)) for i in range(40))
    return s,s+F(1,81*n**81)
a,b=atan(2); c,e=atan(3)
low=F('3.141592653589793'); high=F('3.141592653589794')
assert low<4*(a+c)<4*(b+e)<high
start=F(axis['phi'][0])*m//(2*high)
def end(dt): return m+ceil((F(axis['phi'][1])+F(dt)/F('0.24709'))*m/(2*low))
stop1=end('1e-4'); stop2=end('.08')
def mv(A,x):
    return [up(sum(a*b for a,b in zip(row,x)),Q) for row in A]
x=[isqrt(Q*Q//45)+1,up(Q,3),Q,Q,Q]
price=F(0)
for j in range(start,stop2):
    i,*v=d['rows'][j%m]
    assert i==j%m and min(v)>0
    c,k,z,y,p,q,r,s,a,b,u,w,g,h=[F(t,10**18) for t in v]
    assert 1-h>F('.06324') and F(axis['windows']['clock'])>F('.24709')
    rows=[[z],[y,k],[p,q,max(0,2*k-1)],[r,0,s,max(0,3*k-2)],
          [u,0,w,g,max(0,4*k-3)]]
    A=[[ceil(y*2*high*c*Q/(m*2**22)) for y in row] for row in rows]
    V=[]
    for i,row in enumerate(A):
        assert row[i]<Q
        V.append([up(int(i==l)*Q**2+sum(a*v[l] for a,v in zip(row,V)),Q-row[i])
                  for l in range(5)])
    for _ in range(22):
        V=list(zip(*(mv(V,col) for col in zip(*V))))
    x=mv(V,x)
    price=max(price,(x[2]+x[3]+a*b*x[0])/(2*Q))
    if j+1 in (stop1,stop2):
        eps=F('4e-10')
        gain=[t*eps/Q for t in x]
        slope=min(F(axis['windows'][k]) for k in ('departure','arrival'))-price*eps
        dt=gain[2]/(2*slope)
        print(start,j+1,[float(t) for t in gain],float(slope),float(dt))
        assert slope>F('15.451') and gain[2]<F('.001977') and gain[4]<F('27.03')
        if j+1==stop1:
            assert dt<F('.000038768') and gain[2]<F('.001203') and slope>F('15.51149')
        else:
            assert dt<F('.000063972')
            for key in ('before','after','interior'):
                assert F(axis['windows'][key])>gain[2]/2

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
def fetch(name):
    return json.loads(Path(name).read_bytes())
R=Path('review/retention-independent')
axis=fetch(R/'axis.json')
stage3=fetch(R/'certificate.json')
stage2=fetch('review/spectral-independent/certificate.json')
stage4=fetch('review/escape-independent/window/certificate.json')
edge=fetch('review/escape-independent/boundary/edge.json')
for path,digest in fetch(R/'receipt.json')['inputs'].items():
    assert sha256(Path(path).read_bytes()).hexdigest()==digest
for path,digest in fetch(R/'receipt.json')['reports'].items():
    assert sha256((R/path).read_bytes()).hexdigest()==digest
for item in ('nu','T','phi'):
    assert edge[item]==axis[item]
    lo,hi=map(F,axis[item])
    x,y=map(F,stage2[item])
    assert x<=lo<hi<=y
assert stage3['section']['jets']==axis['jets']
mode=fetch('plan/centre_cone/results/bondi_stage4_refined_mode.json')
A,B=0,0
for j,z in enumerate(mode['n_chebyshev']):
    A+=2*(-1)**j*z
    B-=6*(-1)**j*j*j*z
for key,num in [('W0',A),('W1',B)]:
    a,b=map(F,axis['jets'][key])
    assert a<=F(num,2**160)<=b
eta=F(stage2['dominant']['left'])*F(stage2['dominant']['tangent'])
assert eta<=F(stage3['section']['eta_error'])<F('1.12e-15')
ml,mh=map(F,stage2['dominant']['mu'])
for sign,p,u,a,b in [('positive','3.11e-90','.0003322',F(7,32),22),
                     ('negative','3.39e-90','.0003624',F(15,64),24)]:
    assert abs(F(stage4[sign]['parameter']))==F(p)
    D=F(p)*(1+eta)*mh**43
    assert D<=F(stage4[sign]['step43'])<F(u)
    assert F(u)-D>F('1.55e-9' if sign=='positive' else '2.93e-7')
    e=F('.0000151')
    assert a<=F(u)/(e*mh)<F(u)/e==b
    assert F(u)/(e*mh)>F('.21966' if sign=='positive' else '.23963')
    v=F('5e10')
    for j in range(16):
        v=(53+1412*v)/ml**2
    assert v<F('.007338') and v<F(stage4[sign]['seed'])<F('.00734')
    print(sign,float(F(u)-D),float(F(u)/(e*mh)),float(v))
print('eta',float(eta))
