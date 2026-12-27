"""Build a checked directed-integer grid from the full RT reference."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import sys
import argparse
import struct
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0,str(ROOT/'review/trial-reconstruction/rays'))
import build as rt

S = 1 << 148
P = 1 << 60
D = 1 << 34
M,N = 116, 199


def check(p,reason):
    if not p:
        raise ArithmeticError(reason)


def ceil(x):
    return x.__ceil__()


def rounded(x,scale):
    return (x*scale+F(1,2)).__floor__()


def strip(t,scale):
    lo,hi = [F(x,rt.Q) for x in t]
    m = rounded((lo+hi)/2,scale)
    check(max(hi*scale-m,m-lo*scale)<=1,'grid resolution')
    return m


def radial(a):
    # Twice the coefficients of (x-1) d/dx in the unshifted Chebyshev basis.
    v = [0]*len(a)
    for i in range(len(a)-1,0,-1):
        v[i-1] = 2*i*a[i]+(v[i+1] if i+1<len(a) else 0)
    v[0] //= 2
    r = [-2*c for c in v]
    for i,t in enumerate(v[:-1]):
        r[abs(i-1)] += t
        r[i+1] += t
    return r


def prepare(field, l, log2):
    jets=[[] for _ in range(7)]
    masses=[[0]*3 for _ in jets]
    loss=[0]*7
    for m,raw in field.items():
        rem=[(j,abs(a)+abs(b)) for j,(a,b) in enumerate(raw) if (m>M or j>N) and (a or b)]
        for k in range(7):
            loss[k]+=ceil(F(S*sum(h*(3*m+2*j*j)**k for j,h in rem),rt.D*factorial(k)))
        if m>M:
            continue
        a,b=([rounded(F(x,rt.D),S) for x in col] for col in zip(*raw[:N+1]))
        err=2*(N+1)
        for k in range(7):
            jets[k].append((m,a,b))
            loss[k]+=err
            mass=sum(map(abs,a))+sum(map(abs,b))
            for i in range(3):
                masses[k][i]+=mass*m**i
            if k==6:
                break
            d=2*(k+1)*S
            da,db=radial(a),radial(b)
            a,b=([(log2*x-m*l*y+d//2)//d for x,y in zip(da,b)],
                 [(log2*x+m*l*y+d//2)//d for x,y in zip(db,a)])
            err=2*(N+1)+ceil(F((2*N*N+3*m)*err,k+1))+ceil(F((2*N*N+m)*mass,S))
    for k in range(7):
        correction=1 if k==0 else (1<<(k-1))*(195**k+50**k*factorial(2*k)//factorial(k))
        loss[k]+=ceil(rt.EPS*S*correction)
    return jets,[[F(x,S*2**i) for i,x in enumerate(t)] for t in masses],[F(x,S) for x in loss]


def phase_speed(f):
    a=[(sum(x for x,y in row),sum(y for x,y in row)) for m,row in f.items() if m<=M]
    rem=sum(abs(x)+abs(y) for m,row in f.items() if m>M for x,y in row)
    return a,F(rem,rt.D)+2*rt.EPS


def params():
    nu0,fields=rt.read()
    nu=rt.box(nu0-rt.EPS,nu0+rt.EPS)
    lg=rt.log_one_plus(rt.ONE)
    l=rt.mul(lg,rt.inv(nu))
    return fields,nu,lg,l



C=1<<44


def encode_grid(out,nr,nt):
    check(128<=nr<=8192 and 128<=nt<=8192,'grid bounds')
    fields,nu,lg,l=params()
    coords=[nu,lg,l,rt.pi()]
    out.mkdir(parents=True,exist_ok=True)
    with (out/'synthesis.bin').open('wb') as fp:
        def emit(*values):
            fp.write(struct.pack('<'+'q'*len(values),*values))
        emit(nr,nt,N,M)
        for primal in coords[:3]:
            emit(strip(primal,D))
        s=(1<<34)**2//2
        from math import isqrt
        emit(isqrt(s))
        # Nodes in angle and shifted radial phase.
        def basis(angle):
            for c,d in rt.harmonics(angle)[:M+1]:
                emit(strip(c,P),strip(d,P))
        for i in range(nt+1):
            basis(rt.divn(rt.times(coords[3],i),nt))
        for j in range(nr+1):
            z=rt.divn(rt.times(l,j-nr),2*nr)
            basis(z)
            b=rt.exponential(rt.divn(rt.times(lg,j),nr))
            emit(*(strip(x,P) for x in rt.expand(rt.sub(rt.ONE,b),N+1)))
            t=rt.exponential(rt.divn(rt.times(lg,nr-j),nr))
            emit(strip(t,D))
        g,r=phase_speed(fields[2])
        for a,b in g:
            emit(rounded(F(a,rt.D),C),rounded(F(b,rt.D),C))
        mu=F(sum((abs(a)+abs(b))*i*i for i,(a,b) in enumerate(g)),rt.D)
        ht=F(44,7*nt)
        emit(ceil(D*(r+ht*ht*mu/8+F(1,10**8))))
        report={}
        for index in [2,4]:
            jets,masses,e=prepare(fields[index],strip(l,S),strip(lg,S))
            check(max(m[0] for m in masses)<9000,'maximum row mass')
            errors=[]
            for k,row in enumerate(jets[:5]):
                for m,a,b in row:
                    emit(m)
                    emit(*(rounded(F(v,S),C) for v in a+b))
                # Bilinear interpolation from corners, including uniform synthesis fee.
                radius=ceil(D*(e[k]+ht**2*(masses[k][2]+(M//2)**2*e[k])/8+
                             (k+1)*(k+2)*(masses[k+2][0]+e[k+2])/(8*nr**2)+F(1,10**8)))
                emit(radius)
                errors.append(radius)
            report[index]={'angular_second_moments':[ceil(t[2]) for t in masses[:5]],
                           'ray_masses':[ceil(t[0]) for t in masses],
                           'coefficient_costs_upper_2^-96':[ceil(t*(1<<96)) for t in e],
                           'bilinear_errors':errors}
    (out/'coefficients.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--nt',type=int,default=2048)
    p.add_argument('--nr',type=int,default=1024)
    encode_grid(**vars(p.parse_args()))

