"""Exterior propagation in xi. All arithmetic through endpoint correction rounds outwards."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from math import factorial, isqrt

from mesh import Q, roots, ceil
from laurent import require


def upper(q):
    v=F(q)*Q
    return ceil(v.numerator,v.denominator)


def mul(x,y):
    require(x>=0 and y>=0,'nonnegative product')
    return ceil(x*y,Q)


def exp_grid(x,n=4):
    require(0<=x<=(Q<<n),'positive exponential')
    lo=hi=Q
    for k in range(32,0,-1):
        d=k*Q<<n
        lo=Q+x*lo//d
        hi=Q+ceil(x*hi,d)
    hi+=ceil(2*Q,factorial(33))
    for _ in range(n):
        lo=lo*lo//Q
        hi=mul(hi,hi)
    return lo,hi


def exp_bound(x,up=True):
    v=upper(x) if up else -upper(-x)
    return F(exp_grid(v,8)[int(up)],Q)


def travel(T,nu,pi):
    t0,t1=T
    growth=12*(2*pi[0]*nu[0]-F('1.1e-6')*t1)
    require(growth>F('12.6900') and
            exp_bound(F('12.6900'),False)*(exp_bound(F('6e-6'),False)-1)>exp_bound(1)-1,
            'twelve returns')
    extra=F('.21')
    require(exp_bound(growth+F('.49')*extra,False)*(exp_bound(F('4.8e-6'),False)-1)>
            exp_bound(1)-1,'narrow strip')
    # Exponentiate 3 times the travel inequality to eliminate the two logarithms.
    ub=F('68.677')
    tail=1-F('1.23')/exp_bound(F('.75'),False)
    require(tail>0 and (3000*(2*10**17))**3 <
            exp_bound(3*(ub+1-12*t1),False)*tail**4 and ub+extra<40*t0,
            'harmonic range not reached')
    return dict(growth_lower=str(growth),upper='68.677',narrow_upper='68.887',
                periods=40,maximum_label=2*10**17)


def partition(n,strip='6e-6'):
    # Exact quartic mesh with n a power of two.
    require(512<=n<=65536 and n&(n-1)==0,'radial panel count')
    require(strip in ('6e-6','4.8e-6'),'unpriced start')
    start=upper(strip)
    step,r=divmod(8*Q-start,n**4)
    require(r==0,'inexact panel')
    return [start+j**4*step for j in range(n+1)]


def comparison(rows,n,r0,r1,strip='6e-6'):
    require(0<r0<=upper('1.02e-11') and 0<r1<=upper('5.1e-12'),'residual allowances')
    vertices=roots(len(rows))
    ends=[4*(Q-lo) for lo,hi in vertices[1:]]
    starts=[4*(Q-hi) for lo,hi in vertices[:-1]]
    require(ends==sorted(ends) and starts==sorted(starts),'incident mesh')
    panels=partition(n,strip)
    h=panels[0]
    r0e=mul(r0,Q+exp_grid(h)[1])
    w=upper('1.7e-7')+upper('2e-14')+mul(upper('1.901'),h)
    z=upper('8.5e-8')+upper('2e-14')+mul(h,w+r0)
    edge=F('1.1e-6')+F('2e-14')
    if strip=='4.8e-6':
        require(F('.26958')-edge>F('.2695'),'metric floor')
        edge/=F('1.2695')
    p=upper(edge+F('2e-14'))+mul(h,mul(upper('1.4'),z)+r0e)
    prefixes=[(w,z,p)]
    losses=[]
    faces=[]
    for l,r in zip(panels,panels[1:]):
        i,j=bisect_left(ends,l),bisect_right(starts,r)
        require(0<=i<j<=len(rows),'uncovered radius')
        t,q,k,d=map(max,zip(*rows[i:j]))
        h=r-l
        q=min(upper('.35'),q+upper('.001'))
        k=min(upper('.51'),k+upper('.002'))
        A=max(0,2*k-Q)
        B=max(6*mul(Q+k,mul(q,q)),3*k)
        G=max(mul(Q+k,2*t+3*q),
              ceil(11*(t+d+2*mul(Q+k,mul(q,mul(q,q)))+3*mul(k,q)),10))
        D=max(exp_grid(49*l//100)[0],100*exp_grid(3*l//4)[0]//123)-Q
        require(D>0,'characteristic speed')
        E=exp_grid(r)[1]
        base_z=z+mul(h,r0)
        base_p=p+mul(h,mul(4*q,base_z)+mul(r0,Q+E))
        cost=mul(B,base_z)+mul(G,base_p)+mul(r1,E)
        loss=ceil(h*(A+mul(h,B+mul(4*q,mul(h,G)))),D)
        require(5000*loss<Q,'loaded prefix')
        w=ceil((w+ceil(h*cost,D))*Q,Q-loss)
        zc=base_z+mul(h,w)
        p=base_p+mul(h,mul(4*q,mul(h,w)))
        elo,ehi=exp_grid(h)
        z=ceil(z*Q,elo)+ceil((ehi-Q)*(w+r0),ehi)
        prefixes.append((w,zc,p))
        losses.append(loss)
        faces.append((i,j-1,w,z,p,loss,zc))
    caps=list(map(max,zip(*prefixes)))
    require(max(caps)<upper('.00035'),'bootstrap')
    require(w<upper('.000298'),'endpoint wave')
    return dict(panels=n,strip=strip,maximum_loss=max(losses),prefix_maximum=caps,
                order=['w','z','P'],end=[w,z,p]),faces


def amplitudes(f):
    a=[sum((-1)**j*x for j,x in enumerate(col)) for col in zip(*f,strict=True)]
    amp=[abs(a[0])*Q//(1<<64)]
    for k in range(1,35):
        u=(a[k]**2+a[k+34]**2)*(Q//(1<<64))**2
        amp.append(isqrt(u)+int(isqrt(u)**2<u))
    return amp


def endpoint(raw,frequency,propagation):
    q0,q1,q2,q3=map(amplitudes,raw)
    w,z,p=propagation['end']
    slope=mul(q0[1],upper(frequency[1]))
    other=sum(q0)-q0[1]
    q=sum(q1)+z
    k=mul(Q+sum(q2),exp_grid(p)[1])-Q
    a=ceil(sum(q3)*10*Q,10*Q-11*p)
    require(q<upper('.002') and k<upper('.00032') and a<upper('.00055'),'outer field caps')
    require(q0[1]<upper('.00253') and slope<upper('.0047') and other<upper('3.7e-8'),
            'harmonic caps')
    F0=F('.003')
    K0=F('.00032')
    rhs=F0+2*(1+K0)*F0**3+3*K0*F0
    require(rhs<F('.0031') and 2*F0**2<K0 and exp_bound(8)<3000,'source and cylinder')
    delay=F(a,Q)/((1-K0)*(1-F(a,Q)))
    defect=F(w+other,Q)+(rhs+F(slope,Q))*delay
    Qcap=defect+F(q0[1],Q)
    require(defect<F('.00031') and Qcap<F('.00284')<F0,'incident wave')
    h=F(k,Q)*exp_bound(8)/3000+2*F0**2
    require(0<h<1,'cylinder d')
    energy=F0**2+h/(2*(1-h))
    require(energy<F('.00018'),'cylinder energy')
    return dict(q=q,k=k,a=a,harmonic=q0[1],harmonic_slope=slope,other=other,
                delay=upper(delay),incident_defect=upper(defect),Q_abs=upper(Qcap),
                energy=upper(energy))
