"""Holomorphic majorant for the real optical source. No comparison samples."""
from pathlib import Path
import sys
from math import comb
from flint import arb as R, acb, arb_mat, ctx
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'trial-independent'))
import phase

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def up(x, places=18):
    a,b=map(int,R(x).upper().man_exp())
    n=-((-(a << max(b,0))*10**places)//(1<<max(-b,0)))
    return str(n)+'e-'+str(places)

def product(*args):
    """Nonnegative ordinary derivative majorants, available through common order."""
    out = (R(1), R(0), R(0), R(0))
    for a in args:
        if not isinstance(a, tuple):
            a = (a,0,0,0)
        out = tuple(sum(comb(k,j)*out[j]*a[k-j] for j in range(k+1))
                    for k in range(min(len(out),len(a))))
    return out

def inv(x, base):
    y = [R(1)/base]
    for k in range(1,len(x)):
        y.append(sum(comb(k,j)*x[j]*y[k-j] for j in range(1,k+1))/base)
    return tuple(y)

def add(*terms):
    return tuple(map(sum,zip(*terms)))

def avg(k,a):
    return tuple(x/(k+j+1) for j,x in enumerate(a))

def max_moment(j, w, u):
    # max_n n^j (u/w)^n, including n=0
    i=0
    while (i+1)**j*u>i**j*w:
        i+=1
    return R(i**j*u**i)/w**i

def moments(raw,i,wt,eta):
    # Accumulate the exact integer moment majorants before scaling.
    orders=[(a,b) for a in range(4) for b in range(4-a)]
    sums=[[0]*len(orders) for _ in wt]
    for (field,m,n),(a,b) in raw.items():
        if field!=i:
            continue
        size=(abs(a)+abs(b))*(2 if n else 1)*(2 if m else 1)
        row=sums[m]
        for j,(r,s) in enumerate(orders):
            row[j]+=size*m**r*n**(2*s)
    v={}
    for j,(a,b) in enumerate(orders):
        v[a,b]=(sum(w*row[j] for row,w in zip(sums,wt))/phase.DEN+
                 eta*max_moment(a,65,64)*max_moment(2*b,5,4))/2**a
    return v

def radial(raw,i,wt,eta,N,M=80,K=88):
    # Enclose the radial sum for each Fourier mode on an entire angular cell.
    # Each row is the complex coefficient before the time rotation.
    coefficients=[]
    omitted=[0]*len(wt)
    for (field,m,n),(a,b) in raw.items():
        if field==i and (m>=M or n>=K):
            omitted[m]+=(abs(a)+abs(b))*(2 if n else 1)*(2 if m else 1)
    loss=eta+sum(w*a for w,a in zip(wt,omitted))/phase.DEN
    parity=int(i==4)
    modes=range(parity,M,2)
    for m in modes:
        row=[acb(*raw.get((i,m,n),(0,0)))*(2 if n else 1)/phase.DEN for n in range(K)]
        coefficients.extend([[x.real for x in row],[x.imag for x in row]])
    theta=[R(2*j+1)/(4*N)+R(1)/2 for j in range(N)]
    values=arb_mat(coefficients)*arb_mat([[(n*t).cos_pi() for t in theta] for n in range(K)])
    # Componentwise Lipschitz constants for angular variation
    change=[sum(n*abs(a) for n,a in enumerate(row))*R.pi()/(4*N) for row in coefficients]
    for j in range(N):
        center=R(0)
        radius=loss
        for l,m in enumerate(modes):
            if m==0:
                center=values[0,j]
                radius+=change[0]
            else:
                a,b=[abs(values[k,j])+change[k] for k in (2*l,2*l+1)]
                radius+=2*wt[m]*(a*a+b*b).sqrt()
        yield (center-radius).lower(),(abs(center)+radius).upper()

def bound(raw,nu,cells=512):
    width=R(3)/5
    eta=R(1)/1000
    wt=[(width*m/2).cosh() for m in range(450)]
    cone=phase.traces(raw)[1]
    c0=nu-R(cone[0][0])/phase.DEN
    spill=eta+sum(wt[m]*abs(acb(a,b))/phase.DEN for m,(a,b) in cone.items() if m)
    cmin,cmax=(c0-spill).lower(),(c0+spill).upper()
    require(cmin>0,"clock")
    q2,q4=[list(radial(raw,i,wt,eta,cells)) for i in (2,4)]
    edges=[(R(j)/(2*cells)).sin_pi() for j in range(cells+1)]
    hmin=R(1)
    P=negI=posI=R(0)
    for (low,a),(_,b),l,r in zip(q2,q4,edges,edges[1:]):
        floor=(1+r*min(low,R(0))/nu).lower()
        require(floor>0,"optical Jacobian")
        hmin=min(hmin,floor)
        d=((1+r)/(1+l)).log()
        negI+=d*max(-low,R(0))/nu
        posI+=d*a/nu
        P+=(r-l-d)*b*b/(nu*nu*floor)
    g0=nu/cmin*(P+negI).exp()
    q=[]
    for i,rows in zip((2,4),(q2,q4)):
        a=moments(raw,i,wt,eta)
        # First, second and third chain rule with absolute derivatives.
        d=1/nu
        q.append((max(x[1] for x in rows),
                  a[1,0]*d+2*a[0,1],
                  a[2,0]*d*d+4*a[1,1]*d+4*a[0,2]+a[1,0]*d+4*a[0,1],
                  a[3,0]*d**3+6*a[2,1]*d*d+12*a[1,2]*d+8*a[0,3]+
                  3*(a[2,0]*d*d+6*a[1,1]*d+8*a[0,2])+2*a[1,0]*d+12*a[0,1]))
    q2,q4=q
    den=(R(1),R(1),R(2),R(6))
    dist=(R(1),R(1),R(0),R(0))
    h=product(q2,d,den)
    H=add(product(dist,h),(R(1),R(0),R(0),R(0)))
    E=[negI.exp()]
    for k in range(3):
        E.append(sum(comb(k,j)*E[j]*h[k-j] for j in range(k+1)))
    E=tuple(E)
    Einv=inv(E,(-posI).exp())
    Hinv=inv(H,hmin)
    J=product(E,H)
    Ji=product(Einv,Hinv)
    y=product(dist,E)
    n=product(q4,d/R(2).sqrt(),den,Ji)
    w=add(product(2,n),product(dist,Hinv,n[1:]))
    wy=product(w[1:],Ji)
    G=(g0,g0*(q4[0]/nu)**2/hmin)
    factor=product(2,dist,Einv,Einv)
    common=product(E,E,J)
    by=product(factor,avg(2,product(common,n,n,G)))
    f=(R(2).sqrt(),R(80))
    e=product(Einv,Einv,avg(1,product(E,f,Ji)))
    lp=product(4,y,n,J,e)[0]
    ell=(lp/2,lp)
    D=product(G,add(ell,(product(J,G,ell)[0],R(0))))
    B=product(Einv,avg(0,product(J,D)))
    U=product(factor,avg(2,product(common,add(product(2,n,G,e),product(n,n,D)))))
    src=product(cmax,J,J,add(product(wy,B),product(add(product(2,w),product(3,n)),U),
                             product(add(product(6,y,n,n,G),product(3,by)),e),
                             product(2,y,n,n,n,D)))
    M=sum(t*t for t in src).sqrt().upper()
    eps=R(1)/2**277
    return dict(width=width,M=M,D=(M*eps/(eta-eps)).upper(),P=P,negI=negI,posI=posI,
                G=g0,clock_floor=cmin,H_floor=hmin)

def run():
    ctx.prec=352
    raw=phase.read()
    nu,_,_=phase.run(raw)
    ctx.prec=160
    return bound(raw,nu)

if __name__=='__main__':
    print(run())
