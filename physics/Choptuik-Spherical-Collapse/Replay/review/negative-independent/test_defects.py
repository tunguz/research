"""Small exact Chebyshev controls for the negative nodal and phase computations."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import json
import subprocess

import defects as d


class Exact(dict):
    """Sparse Chebyshev products in Q[z,x] by direct pair summation."""
    def accumulate(self,i,j,v):
        if v:
            self[i,j]=self.get((i,j),0)+v

    def __add__(self,other):
        v=Exact(self)
        for (i,j),x in other.items():
            v.accumulate(i,j,x)
        return v

    def __mul__(self,b):
        t=Exact()
        if not isinstance(b,Exact):
            return Exact((k,b*x) for k,x in self.items())
        for (i,j),v in self.items():
            for (m,n),w in b.items():
                a=Q(v*w,2)
                t.accumulate(i+m,n+j,a)
                t.accumulate(i+m,abs(n-j),a)
        return t

    def __sub__(self,b):
        return self+b*(-1)

    def dy(self):
        a=Exact()
        for (i,j),x in self.items():
            for n in range(j-1,-1,-2):
                a.accumulate(i,n,(4 if n else 2)*j*x)
        return a

    def dt(self,h):
        return Exact(((i-1,j),2*i*h*x) for (i,j),x in self.items() if i>0)

    def axis(self):
        a=Exact()
        for (i,j),x in self.items():
            a.accumulate(i,0,x*(-1)**j)
        return a

    def mass(self):
        return sum(map(abs,self.values()))


def reference(rows,h,beta,shape):
    L,M,W,K,N,G,D = [Exact(((i,j),Q(a,1<<(164 if shape else 104)))
                          for i,r in enumerate(p) for j,a in enumerate(r) if a)
                     for p in rows]
    y=Exact({(0,0):Q(1,2),(0,1):Q(1,2)})
    one=Exact({(0,0):Q(1)})
    C=L.axis()
    F=(y*K).dy()
    H=y*K*L*G*N*N*2
    return [(F-L).mass(),(L*W-M).mass(),Q((K*(N*F*2+K*y*N.dy()-W)).mass(),2),
            (G.axis()-one).mass()+(G.dy()-H).mass(),
            Q((K*(D*F*2+K*y*D.dy()-H)).mass(),2),
            (L.dt(h)+(L.dy()*(y-one)+C*L*D)*beta).mass(),
            (M.dt(h)+(M.dy()*(y-one)+M-C*L*N*(H-L*D*3))*beta).mass()]


def probe(path):
    r=Random(9135)
    count=0
    with subprocess.Popen([str(path.resolve())],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
        for h,beta,shape in [(250,1,1),(500,4,0),(500,1,0),(250,1,0)]:
            bits=164 if shape else 104
            one=1<<bits
            for mode in range(7):
                def value():
                    if mode==0:return 0
                    if mode==1:return one
                    if mode==2:return -one
                    if mode==3:return r.choice([-1,0,1])
                    if mode==4:return r.randrange(-400,401)<<r.randrange(bits-3)
                    if mode==5:return (1<<r.randrange(bits+4))*r.choice([-1,1])
                    return r.randrange(-4*one,4*one)
                fields=[[[value() for _ in range(r.randrange(1,6))]
                         for _ in range(r.randrange(1,4))] for _ in range(7)]
                body=json.dumps(fields).encode()
                p.stdin.write(f"{len(body)} {h} {beta} {shape}\n".encode()+body)
                p.stdin.flush()
                prec,*answer=map(int,p.stdout.readline().split())
                expected=reference(fields,h,beta,shape)
                for k,(x,exact) in enumerate(zip(answer,expected,strict=True)):
                    error=Q(x,1<<prec)-exact
                    d.require(0<=error<=Q(1,1<<(prec-56)),(count,k,error))
                count+=1
        p.stdin.close()
        d.require(p.wait()==0,"nodal program")
    print(f"{count} exact rational test polynomials, all seven bounds enclosed")


def phase():
    aliases=d.constants()
    matrix,D=d.ORD
    for q in [Q(-1),Q(-19,20),Q(0),Q(4,7),Q(1)]:
        powers=[q**j for j in range(9)]
        ell=[d.dot(v,powers)/D for v in zip(*matrix)]
        d.require(sum(map(abs,ell))<=Q("10.976"),"Lebesgue")
        for k in range(9,65):
            err=abs(q**k-d.dot(ell,[x**k for x in d.NODES]))
            d.require(err<=aliases[k-9],"remainder")
    r=[1,-3,0,5,0,1]
    w=d.wave({"bits":0,"n_chebyshev":r})
    Y=Exact({(0,0):Q(1,2),(0,1):Q(1,2)})
    N=Exact(((0,j),c) for j,c in enumerate(r))
    W=Y*N.dy()+N*2
    d.require(w==[W.get((0,j),0) for j in range(len(r))],"2N+yN'")
    for c in ([Q(0)],[Q(3,4)],w):
        for j,bd in enumerate(d.radial_bound(c,32)):
            x=Q(2*j+1,32)-1
            v=[1,x]
            while len(v)<len(c):
                v.append(2*x*v[-1]-v[-2])
            d.require(abs(d.dot(v[:len(c)],c))<=bd,"chord")
    print("Cardinals, alias factors, initial wave conversion and chord controls passed")


def compare_fable(candidate,references):
    # Private audit outputs are only optional comparison data.
    computed=d.read([candidate])
    count=equal=0
    largest=relative=Q(0)
    keys=set(computed)
    for path in references:
        with path.open() as file:
            for line in file:
                name,h,a,b,digest,bounds,*_=json.loads(line)
                if name not in keys:
                    continue
                d.require(name in computed,"duplicate reference")
                fresh=computed.pop(name)
                d.require([h,a,b,digest]==fresh[:4] and len(bounds)==7,"node metadata")
                for x,y in zip(fresh[4],bounds,strict=True):
                    value=Q(*x)
                    ref=Q(*y)
                    d.require(value>=ref>0,("enclosure",name))
                    count+=1
                    equal+=value==ref
                    largest=max(largest,value-ref)
                    relative=max(relative,(value-ref)/ref)
    d.require(not computed and count==245742,"coverage")
    print(count,"enclosures,",equal,"exact equalities")
    print("Maximum absolute and relative differences <=",d.dec(largest),d.dec(relative))


if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("producer",type=Path)
    ap.add_argument("--compare",nargs=3,type=Path,metavar=("FRESH","FLOW","STENCIL"))
    args=ap.parse_args()
    probe(args.producer)
    phase()
    if args.compare:
        compare_fable(args.compare[0],args.compare[1:])
