"""Independent high-column enclosure, using only the coarse raw RT table."""
from __future__ import annotations

import argparse
import ast
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RAW = ROOT/'output/verification/inputs/rt/RefA.dat'
INPUT = '5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b'
WORK = ROOT/'tmp/rt-reconstruction/exterior'
T, R, MU = F(65,64), F(5,4), F(722873400,1<<32)
Q, W, U = 1<<48, 1<<34, 1<<42
L, K, A = 121, 100, 40
X, Y = 800, 2400
NAMES = 'abcdefgzho'
FIELDS = (0,1,1,2,2,3,3,0,1,1)
HN = ((20,60,6,25),(1,1))
# Terms in the selected quadratic and in the linear constraint product.
# The coefficients are four times the mathematical coefficients.
PRIMARY = (
    ((4,'ba'),(-4,'da'),(-8,'be'),(8,'fg')),
    ((1,'aa'),(-4,'ac'),(8,'bb'),(-4,'cc')),
    ((4,'ff'),(-4,'gg'),(-4,'bb'),(-1,'aa'),(4,'ac')),
    ((8,'bf'),(-8,'cg')))
SHARP = (
    ((4,'bz'),(-4,'dz'),(-2,'ah'),(-4,'eh'),(4,'bo'),(4,'do')),
    ((2,'az'),(-4,'cz'))+tuple((coeff,key+h) for h in 'ho'
                                 for coeff,key in ((8,'b'),(-4,'c'),(-2,'a'))))
DIV = (({}, {'a':1,'c':2},{'a':-1},{'g':2}),({}, {'z':1}))


def check(ok,*why):
    if not ok:
        raise ArithmeticError(*why)


def params(i):
    sharp = i>=7
    field = FIELDS[i]
    M,N = (26,78) if sharp else (58,174)
    return int(field==3),int(NAMES[i] in 'acegzo'),HN[sharp][field],M,N


def table():
    raw = RAW.read_bytes()
    check(sha256(raw).hexdigest()==INPUT,'RefA hash')
    lines = raw.decode('ascii').splitlines()
    check(len(lines)==34 and lines[:6]==['mu_MultiField','DyadicQ','TwoExp -32',
        'coeff 722873400','MultiField','num_comp 4'],'header')
    data = {k:{} for k in NAMES[:7]}
    for i in range(4):
        j = 6+7*i
        check(lines[j:j+6]==['Field','TwoExp -70','off_m 0','off_n 0',
                              'num_m 41','num_n 101'],'table shape')
        coeff = ast.literal_eval(lines[j+6])
        check(len(coeff)==41 and all(len(v)==101 for v in coeff),'coarse dimensions')
        for m,row in enumerate(coeff):
            for n,(u,v) in enumerate(row):
                check(type(u)==type(v)==int and (m or v==0),'coefficient')
                if u or v:
                    check(m%2==(i==3) and (i or n%2),'parity')
                    key = 'a' if i==0 else NAMES[2*i-1+n%2]
                    data[key][m,n] = (u,v)
    return data


def jacobian(var,terms):
    stencil = defaultdict(int)
    for c,pair in terms:
        for j,letter in enumerate(pair):
            if letter==var:
                stencil[pair[1-j]] += c
    return dict(stencil)


def rows(data,i):
    sharp = i>=7
    label = NAMES[i]
    for a,terms in enumerate(SHARP if sharp else PRIMARY):
        stencil = jacobian(label,terms)
        gamma = DIV[sharp][a].get(label,0)
        kernel = {}
        for k,c in stencil.items():
            for (x,y),(u,v) in data[k].items():
                r,s = kernel.get((x,y),(0,0))
                kernel[x,y]=(r+c*u,s+c*v)
        yield a,stencil,gamma,kernel


def ceil_grid(x,bits):
    scale=1<<bits
    return F(-((-x*scale)//1),scale)


def pack():
    data = table()
    pow_r = {j:Q*R**j/(1<<72) for j in range(-L,K+1)}
    pow_t = {j:T**j for j in range(-A,A+1)}
    norm = {(x,y):(1+(x>0))*(1+(y>0))*pow_t[x]*R**y/(1<<72)
            for x in range(A+1) for y in range(K+1)}
    stream=[' '.join(str(-((-W*pow_t[j])//1)) for j in range(-A,A+1)),
            ' '.join(str(round((1<<55)*R**(-2*n))) for n in range(K+1))]
    tails = []
    for i,label in enumerate(NAMES):
        m0,n0,H,_,_ = params(i)
        far=omit=F(0)
        lines=[]
        for row,stencil,gamma,kernel in rows(data,i):
            if not stencil and not gamma:
                continue
            weight = HN[i>=7][row]
            stride = 1 if row else 2
            sigma = R**(-stride)
            mass = sum(norm[m,n]*(abs(u)+abs(v)) for (m,n),(u,v) in kernel.items())
            div = 2*MU*abs(gamma)/(1-R**-2)
            factor = F(17,12)*(1+sigma)/(1-sigma)*weight/H
            # The lowest supported diagonal is at k = Y-L-stride after differencing.
            g = min(F(X-A,2),MU*(Y-L-stride+1))
            far += factor*(mass+div/R)/g
            omit += factor*div*R**(-L-2)/MU
            active = {m for m,n in kernel}
            if gamma:
                active.add(0)
            for offset in sorted(active|{-m for m in active}):
                check((m0+offset)%2==(row==3),'frequency parity')
                ints=[offset,row]
                for j in range(-L,K+1):
                    u,v=kernel.get((abs(offset),abs(j)),(0,0))
                    if offset<0:
                        v=-v
                    if offset==0 and j<0 and j%2:
                        u += (2*722873400*gamma<<40)*(-1)**((-j-1)//2)
                    check(row or not (u or v) or (j+n0)%2,'first-row parity')
                    p,q=round(u*pow_r[j]),round(v*pow_r[j])
                    check(max(abs(p),abs(q)) < 1<<51,'source size')
                    ints.extend([p,q])
                lines.append(' '.join(map(str,ints)))
        stream.append(' '.join(map(str,(m0,n0,H,len(lines)))))
        stream.extend(lines)
        tails.append((ceil_grid(far,50),ceil_grid(omit,65)))
    return '\n'.join(stream)+'\n',tails


def roots():
    # Slice at all low-radial indices and by time strips in the bulk.
    for i in range(10):
        a,b,_,M,N=params(i)
        for n in range(b,L+2,2):
            yield (i,(M if n<N else 0)+a,X-2+a,n,n)
        p=L+2+((b-L-2)%2)
        for lo,hi,n in [(0,M,max(p,N+b)),(M,X,p)]:
            for m in range(lo,hi,40):
                yield (i,m+a,min(hi,m+40)-2+a,n,Y-2+b)


def cover(records):
    counts=[]
    check(all(len(v)==6 and all(type(x)==int for x in v) and 0<=v[0]<10
              for v in records),'record')
    for i in range(10):
        a,b,H,M,N=params(i)
        mask = [0]*(X//2)
        count=0
        for s,l,r,p,q,v in records:
            if s!=i:
                continue
            check(0<=l<=r<X and l%2==r%2==a,'frequency',s,l,r)
            check(0<=p<=q<Y and p%2==q%2==b and (p==q or p>L+1),'radius',s,p,q)
            check(v>=0,'negative bound')
            width=(q-p)//2+1
            interval=((1<<width)-1)<<(p//2)
            for x in range(l,r+1,2):
                check(mask[x//2]&interval==0,'overlap',i,x,p,q)
                mask[x//2]|=interval
                count+=width*(1+(x>0))
        for z,word in enumerate(mask):
            expected=(1<<(Y//2))-(1<<(N//2 if 2*z+a<M else 0))
            check(word==expected,'wrong cover',i,2*z+a)
        check(count==(X-1+a)*(Y//2)-(M-1+a)*(N//2),'axis count')
        counts.append(count)
    check(sum(counts[:7])==6679113 and sum(counts[7:])==2873475,'total counts')
    return counts


def native(stream,jobs,workers,subdivide,sanitize):
    check(1<=workers<=64 and len(jobs)>0,'workers/tasks')
    WORK.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        dst=Path(tmp)
        exe=dst/'runner'
        options=['-std=c++20','-O3','-pthread','-Wall','-Wextra']
        if sanitize:
            options+=['-fsanitize=undefined','-fno-sanitize-recover=all']
        subprocess.run([os.environ.get('CXX','clang++'),*options,HERE/'enclose.cpp','-o',exe],check=True)
        src=dst/'input.txt'
        out=dst/'bounds.txt'
        src.write_text(stream+str(len(jobs))+'\n'+''.join(' '.join(map(str,t))+'\n' for t in jobs))
        subprocess.run([exe,src,out,str(workers),str(int(subdivide))],check=True)
        records=[list(map(int,row.split())) for row in out.read_text().splitlines()]
        check(len(records)>=len(jobs),'incomplete native output')
        if not subdivide:
            check([v[:5] for v in records]==[list(j) for j in jobs],'box identity')
        return records


def summarize(records,tails):
    counts=cover(records)
    result={'primary':[], 'sharp':[]}
    for i in range(10):
        group=[r for r in records if r[0]==i]
        winner=max(group,key=lambda v:v[-1])
        inside=F(winner[-1],U)
        far,omitted=tails[i]
        upper=max(inside,far)+omitted
        check(upper<(F('.924048') if i<7 else F('.794832')),'exterior failure',i,upper)
        result['primary' if i<7 else 'sharp'].append(dict(
            sector=NAMES[i], count=counts[i], boxes=len(group), extremal=winner[1:5],
            inside=str(inside),far=str(far),omitted=str(omitted),upper=str(upper)))
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--sanitize',action='store_true')
    parser.add_argument('--output',type=Path,default=WORK)
    args=parser.parse_args()
    stream,tails=pack()
    jobs=list(roots())
    cover([list(j)+[0] for j in jobs])
    records=native(stream,jobs,args.workers,True,args.sanitize)
    cert=summarize(records,tails)
    text=''.join(' '.join(map(str,j))+'\n' for j in records)
    cert.update(status='PASS_EXTERIOR',input_sha256=INPUT,
                forcing_sha256=sha256(stream.encode()).hexdigest(), roots=len(jobs),
                source_sha256={p.name:sha256(p.read_bytes()).hexdigest()
                               for p in [HERE/'build.py',HERE/'enclose.cpp']},
                boxes=len(records),units=U,boxes_sha256=sha256(text.encode()).hexdigest())
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'boxes.txt').write_text(text)
    (args.output/'certificate.json').write_text(json.dumps(cert,sort_keys=True,indent=2)+'\n')
    for s in ['primary','sharp']:
        print(s,sum(q['boxes'] for q in cert[s]),max(F(q['upper']) for q in cert[s]))
    print(cert['status'],cert['boxes'],flush=True)


if __name__=='__main__':
    main()
