"""Weighted control and observation estimates and a polynomial contour certificate."""
from dataclasses import dataclass
from pathlib import Path
import json
from flint import arb as R, acb as C, arb_mat as Mat, acb_mat as CMat, ctx
from strip import phase, require, up
from temporal import TMP, HERE, digest
import evolution

def down(x, places=15):
    require(x>0,'nonpositive floor')
    return up(-x,places).removeprefix('-')

def scalar(x):
    return up(x,15)

def matrix(a):
    return [[scalar(x) for x in row] for row in a]

def norm(a):
    # trace((a^T a)^16)^(1/32)
    b=a.transpose()*a
    for _ in range(4):
        b=b*b
    return b.trace().abs_upper().root(32).upper()

def sqrt(x):
    require(x.upper()>=0 and x.is_finite(),'invalid squared norm')
    return x.upper().sqrt().upper()

@dataclass
class Interval:
    F: Mat
    O: tuple
    C: tuple
    H: tuple
    L: tuple
    X: tuple | None

def table(n,m,fn):
    return tuple(tuple(fn(i,j) for j in range(m)) for i in range(n))

def leaf(a,weight,twisted):
    F,O,K,h=a
    n=len(O)
    m=len(K)
    return Interval(F*weight,O,K,table(n,m,lambda i,j:R(0)),
                    table(n,m,lambda i,j:h[i][j].upper()),
                    table(n,m,lambda i,j:Mat(F.nrows(),F.nrows())) if twisted else None)

def join(a,b):
    n=len(a.O)
    m=len(a.C)
    F,G=a.F,b.F
    cross=table(n,m,lambda i,j:a.C[j]*b.O[i])
    X=None
    if a.X is not None:
        X=table(n,m,lambda i,j:G*(a.X[i][j]+cross[i][j]*F)+b.X[i][j]*F)
    return Interval(G*F,tuple(o+F.transpose()*p*F for o,p in zip(a.O,b.O,strict=True)),
                    tuple(d+G*c*G.transpose() for c,d in zip(a.C,b.C,strict=True)),
                    table(n,m,lambda i,j:a.H[i][j]+b.H[i][j]+cross[i][j].trace()),
                    table(n,m,lambda i,j:max(a.L[i][j],b.L[i][j])),X)

def combine(source):
    # Streaming balanced product, no persistent intermediate Grams.
    pending=[]
    for i,x in enumerate(source):
        while i&1:
            x=join(pending.pop(),x)
            i//=2
        pending.append(x)
    require(len(pending)==1,'not a nonempty power of two')
    return pending[0]

def forward(a,d):
    M=evolution.eye(d.nrows())-d*d.transpose()/(d.transpose()*d)[0,0]
    masks=(evolution.eye(d.nrows()),M)
    return dict(initial=[scalar(norm(m*a.F)) for m in masks],
                controls=matrix([[sqrt(norm(m*c*m)) for c in a.C] for m in masks]),
                observation=[scalar(sqrt(norm(o))) for o in a.O],
                causal=matrix([[sqrt(h)+sqrt(l) for h,l in zip(row,t,strict=True)]
                               for row,t in zip(a.H,a.L,strict=True)]))

def schur(poly):
    """Unit disk count by strict Schur transforms of the real determinant."""
    choices=[]
    gap=R(1)
    p=poly[:]
    while len(p)>1:
        require(abs(p[-1])>0,'lost leading term')
        a,b=abs(p[0]),abs(p[-1])
        v=p[::-1]
        if b>a:
            t=p[0]/p[-1]
            p=[x-t*y for x,y in zip(p[1:],v[1:])]
            choices.append('z')
        elif a>b:
            t=p[-1]/p[0]
            p=[x-t*y for x,y in zip(p[:-1],v[:-1])]
            choices.append('r')
        else:
            raise ArithmeticError('inconclusive Schur step')
        gap=min(gap,(1-abs(t)).lower())
        # Remove an identically zero leading coefficient only if exact.
        while len(p)>1 and p[-1].is_zero():
            p.pop()
    require(abs(p[0])>0 and gap>0,'inconclusive Schur terminal')
    return choices.count('z'),''.join(choices),gap

def at_root(a,q,radius,root):
    # det((q/radius)F + root I), keeping the inverse in the original units.
    n=a.F.nrows()
    B=CMat(a.F*(q/radius))
    for j in range(n):
        B[j,j]+=root
    det=B.det()
    require(abs(det)>0,'singular sampled matrix')
    V=B.inv()*(q/radius)
    cov=[V*CMat(K)*V.conjugate().transpose() for K in a.C]
    scale=abs(det)**2
    squares=[]
    for i,O in enumerate(a.O):
        for j,U in enumerate(cov):
            value=a.H[i][j]-2*(CMat(a.X[i][j])*V).trace().real+(CMat(O)*U).trace().real
            require(value.upper()>=0,'negative signed Gram')
            squares.append(scale*value)
    return det,scale,*squares

def interpolate(values,n,grid=8192):
    # Real trigonometric polynomial of degree <=n. Grid has negative orientation.
    require(len(values)>2*n and grid>2*n,'aliasing')
    f=[z/len(values) for z in C.dft(values)]
    require(all(z.contains(0) for z in f[n+1:-n]),'unexpected trigonometric modes')
    bound=sum(k*k*(abs(f[k])+abs(f[-k])) for k in range(1,n+1))
    fee=(R.pi()**2/(2*grid**2)*bound).upper()
    vals=C.dft(f[:n+1]+[0]*(grid-2*n-1)+f[-n:])
    require(all(z.imag.contains(0) for z in vals),'nonreal trigonometric sample')
    return [z.real for z in vals],fee

def contour(a,q,radius):
    # 192 roots determine each cross-multiplied signed gain by a DFT identity.
    n=a.F.nrows()
    N=192
    require(N>2*n,'insufficient samples')
    data=[]
    for j in range(N//2+1):
        row=at_root(a,q,radius,C(R(2*j)/N).exp_pi_i())
        data.append(row)
    data.extend((row[0].conjugate(),*row[1:]) for row in data[-2:0:-1])
    det,den,*nums=zip(*data,strict=True)
    c=[z/N for z in C.dft(det)]
    require(c[n].contains(1) and all(z.imag.contains(0) for z in c) and
            all(z.contains(0) for z in c[n+1:]),'determinant interpolation')
    grid,cost=interpolate(den,n)
    floor=min((v-cost).lower() for v in grid)
    require(floor>0,'denominator too small')
    # Do Schur arithmetic on a nearby dyadic polynomial. Certify the
    # homotopy to it before transforming. This avoids exponential wrapping
    # of tiny, highly uncertain low coefficients under divisor iteration.
    approximation=[((z.real.mid()*1024+R(1)/2).floor()/1024) for z in c[:n]]+[R(1)]
    distance=sum(abs(z.real-u) for z,u in zip(c[:n+1],approximation,strict=True))
    require(distance<floor.sqrt(),'determinant homotopy')
    inside,steps,gap=schur(approximation)
    gains=[]
    for num in nums:
        top,e=interpolate(num,n)
        ratio=max(((t+e)/(s-cost)).upper() for t,s in zip(top,grid,strict=True))
        gains.append(sqrt(ratio))
    m=len(a.C)
    return dict(inside=inside,outside=n-inside,steps=steps,schur_gap_floor=down(gap),
                det_square_floor=down(floor),sample_count=N,det_change=up(distance),
                model_1024=[int((1024*z).unique_fmpz()) for z in approximation],
                gains=matrix([[gains[i*m+j]+sqrt(z) for j,z in enumerate(row)]
                              for i,row in enumerate(a.L)]))

def packet(path,nu,temporal):
    meta=json.loads(path.with_suffix('.json').read_text())
    require(meta['temporal_sha256']==temporal['sha256']['temporal'] and
            meta['shape']==[2048,6,81,81] and meta['blocks']==256,'evolution data')
    center,rad=meta['nu']
    require(R(tuple(center),tuple(rad)).contains(nu),'dilation parameter')
    return meta

def run(folder=TMP,directory=HERE):
    ctx.prec=352
    nu,T,_=phase.run()
    meta=packet(folder/'blocks.bin',nu,json.loads((directory/'temporal.json').read_text()))
    ctx.prec=192
    L=2*R.pi()
    q0=(T-2*nu*L).exp()
    anchor=HERE.parent/'trial-independent/anchor.json'
    d=Mat(81,1,json.loads(anchor.read_text()))
    result=dict(blocks_sha256=meta['blocks_sha256'],anchor_sha256=digest(anchor))
    for twisted,s in [(False,'0.715'),(True,'0.045')]:
        q=q0*(L*R(s)).exp()
        weight=(-L*R(s)/meta['blocks']).exp()
        a=combine(leaf(rec,weight,twisted) for rec in evolution.read_blocks(folder/'blocks.bin'))
        maxrad=max(x.rad() for x in a.F.entries())
        require(maxrad<R('1e-12'),'excess endpoint width')
        print('lambda',s,'endpoint maximum radius',maxrad,flush=True)
        if twisted:
            require((q*a.F).overlaps(reference),'weight mismatch')
            part=contour(a,q,R('0.9'))
            require(part['inside']==78,'exterior count')
            result['inner']=part
        else:
            part=forward(a,d)
            reference=q*a.F
            result['forward']=part
        part.update(weight=s,q=up(q),F_radius=up(maxrad,32))
        print(json.dumps(part,indent=2),flush=True)
    (directory/'finite.json').write_text(json.dumps(result,indent=2)+'\n')
    return result

if __name__=='__main__':
    run()
