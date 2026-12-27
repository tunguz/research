"""Check individual signed columns through the original triangular equations."""
from collections import defaultdict
from fractions import Fraction as F
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

import build as B
import compare as C


# Derivatives by sector, row and background. Entries are four times
# the coefficients. These are independent of the symbolic product loop.
DIFF = {
    'a': ({'b':4,'d':-4},{'a':2,'c':-4},{'a':-2,'c':4},{}),
    'b': ({'a':4,'e':-8},{'b':16},{'b':-8},{'f':8}),
    'c': ({},{'a':-4,'c':-8},{'a':4},{'g':-8}),
    'd': ({'a':-4},{},{},{}),
    'e': ({'b':-8},{},{},{}),
    'f': ({'g':8},{},{'f':8},{'b':8}),
    'g': ({'f':8},{},{'g':-8},{'c':-8}),
    'z': ({'b':4,'d':-4},{'a':2,'c':-4}),
    'h': ({'a':-2,'e':-4},{'a':-2,'b':8,'c':-4}),
    'o': ({'b':4,'d':4},{'a':-2,'b':8,'c':-4})
}
DIV = {'a':(0,1,-1,0),'c':(0,2,0,0),'g':(0,0,0,2),'z':(0,1)}
WEIGHTS = [20,60,60,6,6,25,25,1,1,1]
P=176
NU=722873400


def raw():
    fields={x:{} for x in 'abcdefg'}
    for f,seq in enumerate(re.findall(r'^\(\(\(.+$',B.RAW.read_text(),re.M)):
        cells=re.findall(r'\((-?\d+),(-?\d+)\)',seq)
        B.check(len(cells)==4141,'coefficient count')
        for l,(a,b) in enumerate(cells):
            x,y=divmod(l,101)
            tag=['aa','bc','de','fg'][f][y%2]
            if int(a) or int(b):
                fields[tag][x,y]=(int(a),int(b))
    B.check(fields==B.table(),'second parser')
    for s,label in enumerate(B.NAMES):
        for j,jac,gamma,_ in B.rows(fields,s):
            B.check(jac==DIFF[label][j] and gamma==DIV.get(label,[0]*4)[j],'stencil')
    return fields


def point(fields,i,m,n,imag):
    # Unscaled forcing, both time partners, both radial partners,
    # all reflected overlaps, and no truncation of the division sum.
    x=B.NAMES[i]
    H=[20,60,6,25] if i<7 else [1,1]
    B.check(not imag or m>0,'zero frequency')
    highest_m=m+40
    highest_n=n+100
    wt=[(1+(k>0))*65**k*64**(highest_m-k) for k in range(highest_m+1)]
    wr=[(1+(j>0))*5**j*4**(highest_n-j) for j in range(highest_n+1)]
    value=loss=0
    for row,kernel in enumerate(DIFF[x]):
        source=defaultdict(dict)
        def add(k,j,a,b):
            r,s=source[k].get(j,(0,0))
            source[k][j]=r+a,s+b
        for letter,c in kernel.items():
            for (u,v),(r,s) in fields[letter].items():
                for f in ((u,-u) if u else (0,)):
                    a,b=c*r,c*(s if f>=0 else -s)
                    for mode in ((m,-m) if m else (0,)):
                        k=f+mode
                        if k<0:
                            continue
                        if imag:
                            z,w=(-b,a) if mode>0 else (b,-a)
                        else:
                            z,w=a,b
                        for d in ((v,-v) if v else (0,)):
                            for t in ((n,-n) if n else (0,)):
                                if d+t>=0:
                                    add(k,d+t,z,w)
        g=DIV.get(x,(0,0,0,0))[row]
        if g:
            t=2*NU*g<<40
            for j in range(n-1,-1,-2):
                add(m,j,0 if imag else t,t if imag else 0)
                t=-t
        for k,line in source.items():
            B.check(row or all(j%2 for j in line),'odd radial degree')
            B.check(k or all(not b for a,b in line.values()),'zero time')
            # J contains 2 nu times every higher k*v_k in the same line.
            sx=sy=term=err=0
            b=k<<31
            for j in range(max(line),-1,-1 if row else -2):
                a=NU*(j+1)
                y,z=line.get(j,(0,0))
                y=(y<<(P+32-72))-2*NU*sx
                z=(z<<(P+32-72))-2*NU*sy
                r=(a*y+b*z)//(a*a+b*b)
                s=(a*z-b*y)//(a*a+b*b)
                sx+=j*r
                sy+=j*s
                term+=(abs(r)+abs(s))*wr[j]
                err+=(abs(y-a*r+b*s)+abs(z-a*s-b*r))*wr[j]
            value+=term*wt[k]*H[row]
            loss+=err*wt[k]*H[row]
    den=wt[m]*wr[n]*WEIGHTS[i]*(1<<P)
    # 17/12 * 9 / nu < 76 for the unscaled inverse estimate.
    value=F(value,den)
    fee=F(76*loss,den<<32)
    B.check(0<=fee<F(1,1<<70),'direct residual')
    return value-fee,value+fee


def reject(fn):
    try:
        fn()
    except ArithmeticError:
        return
    raise AssertionError('negative control not rejected')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--from-dir',type=Path,default=B.HERE)
    ap.add_argument('--output',type=Path,default=B.WORK)
    ap.add_argument('--workers',type=int,default=4)
    args=ap.parse_args()
    fields=raw()
    stream,tails=B.pack()
    recs=[list(map(int,s.split())) for s in (args.from_dir/'boxes.txt').read_text().splitlines()]
    B.cover(recs)
    points=set()
    for i in range(10):
        a,b,_,M,N=B.params(i)
        s,l,r,p,q,_=max((v for v in recs if v[0]==i),key=lambda v:v[-1])
        points.update([(i,l,p),(i,r,q),(i,M+a,b),(i,a,N+b),(i,798+a,2398+b)])
        for n in (100+b,120+b,122+b,124+b):
            points.add((i,M+a,n))
    singles=B.native(stream,[(i,m,m,n,n) for i,m,n in sorted(points)],args.workers,False,False)
    point_costs={(i,l,p):F(v,B.U) for i,l,r,p,q,v in singles}
    extreme=0
    tags=defaultdict(int)
    samples=defaultdict(list)
    for i in range(10):
        a,b,*_=B.params(i)
        points.update([(i,800+a,100+b),(i,4+a,2400+b)])
    for i,m,n in sorted(points):
        far,omitted=tails[i]
        inside=m<800 and n<2400
        if inside:
            parent,=[v for s,l,r,p,q,v in recs if s==i and l<=m<=r and p<=n<=q]
            ceiling=min(F(parent,B.U),point_costs[i,m,n])+omitted
        else:
            ceiling=far+omitted
        for imag in range(1+(m>0)):
            low,high=point(fields,i,m,n,imag)
            B.check(high<=ceiling,'column undercharge',i,m,n,imag,high,ceiling)
            if low>0:
                extreme=max(extreme,high/ceiling)
            tags['finite' if inside else 'far']+=1
            tags['imaginary' if imag else 'real']+=1
            samples[B.NAMES[i]].append([m,n,imag,int(low*(1<<60)),-((-high*(1<<60))//1)])
    # Corrupt cover and price records independently of any historical file.
    reject(lambda:B.cover(recs[:-1]))
    reject(lambda:B.cover(recs+[recs[0]]))
    wrong=[x.copy() for x in recs]
    wrong[0][2]+=1
    reject(lambda:B.cover(wrong))
    bad=[[0,58,58,1,3,0]]+recs
    reject(lambda:B.cover(bad))
    # Positive scale, exact maxima and supremum mistakes should not pass.
    broken=[v.copy() for v in recs]
    broken[0][-1]=B.U
    reject(lambda:B.summarize(broken,tails))
    archive=json.loads(C.ARCHIVE.read_bytes())
    old=[[s,*row] for s,g in enumerate(archive['primary']+archive['sharp']) for row in g]
    rechecked=[list(map(int,s.split())) for s in (args.from_dir/'rechecked.txt').read_text().splitlines()]
    C.compare(old,rechecked,tails)
    old[1][-1]=0
    reject(lambda:C.compare(old,rechecked,tails))
    report=dict(status='PASS_CONTROL_COLUMNS',tests=dict(tags),rejections=6,
                max_fraction_up=str(B.ceil_grid(extreme,60)),
                controls_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                units=1<<60,point_enclosures=samples)
    args.output.mkdir(exist_ok=True,parents=True)
    (args.output/'controls.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(report['status'],dict(tags),report['rejections'])


if __name__=='__main__':
    main()
