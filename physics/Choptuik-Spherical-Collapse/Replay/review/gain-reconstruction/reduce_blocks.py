"""Weighted prefix covariance scan with a separate backward endpoint product."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
import json
from pathlib import Path
import time

from flint import arb, arb_mat, fmpz_mat, fmpz_poly, ctx

from basis import (N,B,BITS,GRID,BLOCKS,DIRECTION,RT,ball,ceil,floor,interval,cap,check,
                   complement,parameters,eye,write,read,digest)

SIZE=N*N
ROW=52*(6*SIZE+6)


def decode(data):
    check(len(data)==ROW,'short block')
    for k in range(0,ROW,52):
        yield (int.from_bytes(data[k:k+26],'little',signed=True),
               int.from_bytes(data[k+26:k+52],'little',signed=True))


def read_block(data,weight):
    rows=decode(data)
    matrices=[arb_mat(N,N,[ball(next(rows),192) for _ in range(SIZE)]) for _ in range(6)]
    h=list(rows)
    check(len(h)==6 and all(lo==0 and hi>0 for lo,hi in h),'causal upper bounds')
    for A in matrices[1:]:
        check(A.overlaps(A.transpose()),'inconsistent Gram symmetry')
    return matrices[0]*weight,matrices[1:4],matrices[4:],[v for _,v in h]


def combine(a,b):
    """Only compose propagators and input covariances, with earlier segment first."""
    A,C=a
    B,D=b
    Bt=B.transpose()
    return B*A,[d+B*c*Bt for c,d in zip(C,D,strict=True)]


def scan(leaves,n=N):
    # Each node has its full control covariance. Traverse it again to
    # collect all exclusive prefixes and inclusive suffix transitions.
    m=len(leaves)
    check(m>=1 and m&(m-1)==0,'binary tree length')
    tree=[None]*m+[(A,C) for A,O,C in leaves]
    for j in range(m-1,0,-1):
        tree[j]=combine(tree[2*j],tree[2*j+1])

    def visit(j,prefix,post):
        if j>=m:
            yield j-m,prefix,post*tree[j][0]
        else:
            yield from visit(2*j,prefix,post*tree[2*j+1][0])
            yield from visit(2*j+1,combine(prefix,tree[2*j]),post)

    z=arb_mat(n,n)
    return tree[1],visit(1,(eye(n),[z,z]),eye(n))


def reduction(leaves,twisted,n=N):
    (Fend,C),steps=scan(leaves,n)
    O=[arb_mat(n,n) for _ in range(3)]
    H=[arb(0) for _ in range(6)]
    X=[arb_mat(n,n) for _ in range(6)] if twisted else []
    for i,(A,P),S in steps:
        check((S*A).overlaps(Fend),'independent endpoint products')
        if i and twisted:
            R=[S*p for p in P]
        for j,U in enumerate(leaves[i][1]):
            V=U*A
            O[j]+=A.transpose()*V
            if i:
                for k in range(2):
                    idx=2*j+k
                    H[idx]+=(U*P[k]).trace()
                    if twisted:
                        X[idx]+=R[k]*V
    return Fend,C,O,H,X


def psd_norm(A,scale=112):
    """Bound sqrt(lambda_max(A)) for a symmetric PSD matrix via a shifted integer polynomial."""
    n=A.nrows()
    check(A.overlaps(A.transpose()),'PSD target')
    T=[[0]*n for _ in range(n)]
    errors=[0]*n
    for i in range(n):
        for j in range(i+1):
            lo=max(floor(A[i,j],scale),floor(A[j,i],scale))
            hi=min(ceil(A[i,j],scale),ceil(A[j,i],scale))
            check(lo<=hi,'symmetrization')
            T[i][j]=T[j][i]=a=(lo+hi)//2
            r=hi-a
            errors[i]+=r
            if i!=j:
                errors[j]+=r
    for i in range(n):
        T[i][i]+=errors[i]
    # Start above the spectrum. Newton's step P/P' is no larger than
    # the distance to the largest root. Keep a strict integer upper bound.
    P=fmpz_mat(T).charpoly()
    Q=P.derivative()
    t=1+max(sum(map(abs,row)) for row in T)
    for _ in range(8192):
        s=int((P(t)-1)//Q(t))
        if s==0:
            break
        check(0<s<t,'Newton direction')
        t-=s
    coeffs=P(fmpz_poly([t,1])).coeffs()
    check(len(coeffs)==n+1 and min(coeffs)>0,'no positive majorant')
    return arb((t,-scale)).sqrt(),t


def forward_limits(Fend,C,O,H,h):
    targets=list(O)
    for J in (eye(),complement()):
        P=J*Fend
        targets.append(P*P.transpose())
        targets.extend(J*v*J.transpose() for v in C)
    roots,shifts=zip(*(psd_norm(a) for a in targets))
    gains=[cap(x.sqrt()+arb((v,-192)).sqrt()) for x,v in zip(H,h,strict=True)]
    norms=list(map(cap,roots))
    return dict(causal=[gains[i:i+2] for i in range(0,6,2)],observation=norms[:3],
                endpoint=[norms[3:6],norms[6:]],shifts_112=shifts)


def export(m):
    return list(map(interval,m.entries()))


def weighted(args):
    blocks,out,mode=args
    ctx.prec=BITS
    ctx.threads=1
    start=time.monotonic()
    inner=mode=='inner'
    p=parameters()
    decay=(-p['L']*(9 if inner else 143)/(200*B)).exp()
    h=[0]*6
    at=[0]*6
    leaves=[]
    with blocks.open('rb') as src:
        for i in range(B):
            A,O,C,b=read_block(src.read(ROW),decay)
            leaves.append((A,O,C))
            for j,v in enumerate(b):
                if v>h[j]:
                    h[j],at[j]=v,i
        check(src.read(1)==b'','extra block bytes')
    print(mode,'decoded',time.monotonic()-start,flush=True)
    Fend,C,O,H,X=reduction(leaves,inner)
    print(mode,'reduced',time.monotonic()-start,flush=True)
    check(all(v>0 for v in H),'strictly positive causal sums')
    data=dict(F=export(Fend),C=list(map(export,C)),O=list(map(export,O)),
              X=list(map(export,X)),H=list(map(interval,H)),direct_192=h)
    path=out/(mode+'.json')
    path.write_text(json.dumps(data,separators=(',',':'))+'\n')
    result=dict(sha256=digest(path),max_local_192=h,max_blocks=at,
                F_radius=cap(max(v.rad().upper() for v in Fend.entries())),H=data['H'])
    if not inner:
        result.update(forward_limits(Fend,C,O,H,h))
    print(mode,'done',result['F_radius'],time.monotonic()-start,flush=True)
    return result


def fetch(entries,n=N):
    check(len(entries)==n*n,'matrix size')
    return arb_mat(n,n,[ball(v) for v in entries])


def run(blocks,out,jobs):
    ctx.prec=BITS
    check(digest(blocks)==BLOCKS,'wrong upstream block stream')
    out.mkdir(parents=True,exist_ok=False)
    items=[(blocks,out,k) for k in ['inner','forward']]
    if jobs>=2:
        with ProcessPoolExecutor(max_workers=2) as pool:
            inner,forward=pool.map(weighted,items)
    else:
        inner,forward=map(weighted,items)
    check(digest(blocks)==BLOCKS,'blocks changed')
    p=parameters()
    check(p['q_inner']<arb(9)/10,'inner twist')
    matrices=[fetch(read(out/(k+'.json'))['F'])*p['q_'+k] for k in ['inner','forward']]
    check(matrices[0].overlaps(matrices[1]),'weight cancellation')
    scalars={k:[str(F(t,1<<GRID)) for t in interval(v)] for k,v in p.items()}
    result=dict(blocks=BLOCKS,reference=RT,anchor=DIRECTION,bits=BITS,grid=GRID,
                scalars=scalars,inner=inner,forward=forward)
    write(out/'reduction.json',result)
    print('forward',forward['observation'],forward['endpoint'],forward['causal'])


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--blocks',required=True,type=Path)
    parser.add_argument('--out',required=True,type=Path)
    parser.add_argument('--jobs',default=2,type=int)
    run(**vars(parser.parse_args()))
