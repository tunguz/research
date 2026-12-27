"""Exact compatibility layer for raw stencil inputs. Newton is only a proposal."""
import argparse
import gzip
import json
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
from itertools import zip_longest
from math import factorial, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
TRIAL = ROOT/'tmp/turn-reconstruction/trial/rays/rays.json'
MULT = F('100.15346556405219474910905')
A = F('3.63e-6')*16384
CAP = {'predecessor': A,'positive': F(1),'negative': F(1)}
WINDOW = {'predecessor': (F('.513137'),F('.5131432')),
          'positive': (F('.51284'),F('.513151')),
          'negative': (F('.51313'),F('.51344'))}
D = lcm(factorial(8) << 320, (MULT.denominator**2) << (54+28),
        MULT.denominator << (160+14))


def check(ok, name):
    if not ok:
        raise ValueError(name)


def write(path,obj):
    raw = (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
    path.write_bytes(raw)
    return sha256(raw).hexdigest()


def basis(nodes):
    """Return rows of the inverse evaluation matrix."""
    columns=[]
    for x in nodes:
        a=[F(1)]
        for y in nodes:
            if y!=x:
                a=[(p-y*q)/(x-y) for p,q in zip([0]+a,a+[0],strict=True)]
        columns.append(a)
    result=list(zip(*columns,strict=True))
    for i,x in enumerate(nodes):
        for j,c in enumerate(columns):
            check(sum(q*x**r for r,q in enumerate(c))==int(i==j),'inverse Vandermonde')
    return result


def interpolate(W,rows,scale):
    result=[]
    for weights in W:
        mult=[x*D/scale for x in weights]
        check(all(x.denominator==1 for x in mult),'inexact scaling')
        w=[int(x) for x in mult]
        result.append([sum(t*a for t,a in zip(w,c,strict=True))
                       for c in zip_longest(*rows,fillvalue=0)])
    return result


def wave(row,scale):
    """Multiply n by (2+y d/dy), scaled to common denominator."""
    a=[2*x for x in row]
    for j,c in enumerate(row[1:],1):
        a[0]+=j*c
        for k in range(1,j):
            a[k]+=2*j*c
        a[j]+=j*c
    check(scale.denominator==1,'wave scale')
    return [x*int(scale) for x in a]


def propose(L,T):
    # Derivative of (E - exp(a-T)) w.r.t. the varying coefficient of a
    # has constant diagonal. Solve the resulting triangular equations.
    with localcontext() as ctx:
        ctx.prec=110
        target=Decimal(T)/(1 << 320)
        b=[[sum(Decimal(x)/(1-i*i) for i,x in enumerate(row) if i%2==0)/D
            for row in amp] for amp in L]

        def value(a):
            n=len(a)
            z=[x*500 for x in a]
            z[0]-=257
            y=[Decimal(0)]*n
            for j in range(len(b[0])-1,-1,-1):
                y=[sum(z[k]*y[i-k] for k in range(i+1))+
                   (b[i][j] if i<len(b) else 0) for i in range(n)]
            e=[(a[0]-target).exp()]
            for i in range(1,n):
                e.append(sum(k*a[k]*e[i-k] for k in range(1,i+1))/i)
            return y[-1]-e[-1]

        a=[Decimal('.51314')]
        for _ in range(8):
            slope=value(a+[1])-value(a+[0])
            a[0]-=value(a)/slope
        for _ in range(9):
            a.append(-value(a+[0])/slope)
        return [int(x*D) for x in a]


def prepare(out,trial):
    inputs={}

    def take(name):
        raw=(ROOT/name).read_bytes()
        if name.endswith('.gz'):
            raw=gzip.decompress(raw)
        inputs[name]=sha256(raw).hexdigest()
        return json.loads(raw)

    def field(name):
        return take('plan/centre_cone/results/bondi_stage4_'+name+'.json')

    T,radius=json.loads(trial.read_bytes())['T']
    check(type(T)==type(radius)==int and 0<=radius<2**60 and
          F('1.72')<(T-radius)*F(1,2**320)<(T+radius+1)*F(1,2**320)<F('1.73'),'T')
    anchors=take('review/escape-independent/weight.json')
    check(len(anchors)==129 and min(anchors)*41>10000 and max(anchors)<5300,'weight')
    P=field('ray_initial')
    g1=field('refined_mode')
    g2=field('quadratic_profile')
    check((P['bits'],g1['denominator'],g2['bits'])==(200,1<<160,54),'wave data')
    G=[[x*(D>>200) for x in P['rt_w']],
       wave(g1['n_chebyshev'],D*MULT/(1<<174)),
       wave(g2['n_chebyshev'],D*MULT**2/(1<<82))]
    cuts={i:take(f'tmp/stage4-late/{i*151000000}/cut.json')
          for i in range(-24,25) if i>=0 or i%3==0}
    result={}
    for key in CAP:
        pred=key=='predecessor'
        m=2 if pred else 4
        W=basis([F(i,8192 if pred else 4) for i in range(-m,m+1)])
        if pred:
            nodes=[take(f'tmp/stage4-shape/lin/{i}/128.gz') for i in range(-2,3)]
        else:
            ids=[(3 if key=='positive' else -3)*i for i in range(9)]
            nodes=[take(f'tmp/stage4-late/{i*151000000}/0/0128.gz') for i in ids]
            a=[row[0] for row in interpolate(W,[[cuts[i][0]] for i in ids],1<<88)]
            G=interpolate(W,[cuts[i][1] for i in ids],1<<104)
        size=24 if pred else 17
        for node in nodes:
            check(len(node)==7 and all(len(field)==size for field in node),'field count')
            for field in node[:2]:
                check(all(all(type(x)==int for x in row) for row in field),'integer')
        def interpolate_field(k):
            c=[interpolate(W,[p[k][i] for p in nodes],1<<(164 if pred else 104))
               for i in range(size)]
            return list(zip(*c,strict=True))
        L=interpolate_field(0)
        M=interpolate_field(1)
        if pred:
            a=propose(L,T)
        result[key]=dict(a=a,L=L,M=M,G=G,denominator=D)
    out.mkdir(parents=True,exist_ok=True)
    inputs['data.json']=write(out/'data.json',result)
    write(out/'pins.json',inputs)
    return result,inputs,anchors,cuts,(T,radius)


def time_window(a,key):
    q=CAP[key]
    low=high=F(a[0],D)
    for i,x in enumerate(a[1:],1):
        y=q**i*F(x,D)
        low-=abs(y) if i%2 else max(0,-y)
        high+=abs(y) if i%2 else max(0,y)
    return low,high


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--trial',type=Path,default=TRIAL)
    data,inputs,*_=prepare(**vars(p.parse_args()))
    print(inputs['data.json'])
    for key,r in data.items():
        lo,hi=time_window(r['a'],key)
        print(key,float(lo),float(hi),[float(F(x,D)) for x in r['a']])
