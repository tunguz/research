"""Reprice every step with a shifted series and independently check all gains."""
import argparse
from fractions import Fraction as R
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

S=1<<224


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def up(a,b=S):
    require(b>0,'denominator')
    return -((-a)//b)


def damping(x):
    # Consecutive alternating sums of degree 27,28.
    require(0<=x<=S,'attenuation')
    l,h=0,S
    for j in range(28,0,-1):
        l,h=S-up(x*h,S*j),S-x*l//(S*j)
    return l,h


def step(X,r,d,lo,hi):
    # H dominates the signed matrix after adding a scalar multiple of I.
    require(0<=lo<=hi and 3*hi<=1,'strip time')
    z=(3*hi*S).__ceil__()
    def item(v):
        t=hi if v>=0 else lo
        return up(S*t.numerator*v,d*t.denominator)
    k=r[1]
    diag=[item(rate) for rate in [r[2],k,k+(k-d),k+2*(k-d),k+3*(k-d)]]
    rows=[[],[r[3]],[r[4],r[5]],[r[6],0,r[7]],[r[10],0,r[11],r[12]]]
    H=[[item(x) for x in row]+[z+diag[i]] for i,row in enumerate(rows)]
    require(all(min(row)>=0 for row in H),'positive shifted matrix')
    def apply(Y):
        a,b,c,d_,e=Y
        return [H[0][0]*a,H[1][0]*a+H[1][1]*b,
                H[2][0]*a+H[2][1]*b+H[2][2]*c,
                H[3][0]*a+H[3][2]*c+H[3][3]*d_,
                H[4][0]*a+H[4][2]*c+H[4][3]*d_+H[4][4]*e]
    terms=X
    total=X
    for j in range(1,25):
        terms=[up(v,j*S) for v in apply(terms)]
        total=[x+y for x,y in zip(total,terms,strict=True)]
    # Tiny coordinates can round to one lattice unit, spoiling a naive
    # componentwise ratio test. Enlarge the last term by forward substitution.
    tail=[]
    for h,v in zip(H,terms,strict=True):
        other=sum(a*b for a,b in zip(h[:-1],tail,strict=True))
        tail.append(max(v,up(2*other,25*S-2*h[-1])))
    require(all(2*v<=25*S*w for v,w in zip(apply(tail),tail,strict=True)),'geometric tail')
    den=damping(z)[1]
    end=[up((x+y)*den) for x,y in zip(total,tail,strict=True)]
    peak=[v+(up(x*(S-damping(-a)[0])) if a<0 else 0) for x,a,v in zip(X,diag,end,strict=True)]
    return end,peak


def raw(path,pin=None):
    data=path.read_bytes()
    if pin is not None:
        require(sha256(data).hexdigest()==pin,path.name)
    return json.loads(data)


def run(slabs,axis,directory):
    report=raw(directory/'certificate.json')
    dig=report['sha256']
    mesh=raw(slabs,dig['slabs'])
    stars=raw(axis,dig['axis'])
    plan=raw(directory/'plan.json',dig['plan'])
    traces=raw(directory/'trace.json',dig['trace'])
    n=mesh['nt']
    d=mesh['units']
    q=report['units']
    unit=stars['units']
    windows=stars['windows']
    c_min=R(windows['clock'],unit)
    a,b=[R(x,unit) for x in stars['parameters']['phi']]
    h,j=[R(2*x,n*unit) for x in stars['parameters']['pi']]
    first=int(a/j)
    require(first==int(b/h) and n+1==len(plan['full']),'phase start or count')
    x=[isqrt(S*S//45)+1,up(S,3),S,S,S]
    final=None
    total_steps=0
    for group,stop in [('full',None),('near',R(1,10000)),('far',R(2,25))]:
        if stop:
            x=final
        running_lo=running_hi=R(0)
        for t,(segment,log) in enumerate(zip(plan[group],traces[group],strict=True)):
            k=(first+t)%n
            r=mesh['rows'][k]
            require(segment[0]==log[0]==k and len(log)==11,'visit index')
            low,high=map(R,segment[1:])
            l,m=([(first+1)*h-b,(first+1)*j-a] if t==0 else
                 [a-first*j,b-first*h] if t==n else [h,j])
            l*=max(c_min,R(mesh['clock_lower'][k],d))
            m*=R(r[0],d)
            u,v=l,m
            if stop:
                u=max(0,min(u,stop-running_hi))
                v=max(0,min(v,stop-running_lo))
            require((low,high)==(u,v),'physical width mismatch')
            running_lo+=l
            running_hi+=m
            x,y=step(x,r,d,u,v)
            require(all(i*q<=S*w for i,w in zip(x+y,log[1:],strict=True)),
                    (group,t,'simplex price'))
            total_steps+=1
        if stop:
            require(running_lo>=stop,'extension ends too early')
        else:
            final=x
    print('PASS independent shifted series,',total_steps,'steps,',10*total_steps,'endpoint and peak values')


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    for k in ['slabs','axis','proof']:
        a.add_argument('--'+k,type=Path,required=True)
    opts=a.parse_args()
    run(opts.slabs,opts.axis,opts.proof)
