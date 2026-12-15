"""Volume comparison on a geodesic slab, with arbitrary shifts."""
import csv
from pathlib import Path
import sys
import numpy as np
from numpy.polynomial import legendre as L
from scipy.integrate import simpson
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from audit import Projection, SIG
from audit_cut import warm
from hunt import DEPTH,load
from deturck import metric, christoffel
from solve import PARITY, transform
from gram import einstein
from match import cut

E=np.einsum


def slab(p,state,Lmax=0.10,nang=32,steps=12):
    """Follow parallel outward spacelike unit normals of the timelike wall."""
    y,a,w=state
    x,wt=L.leggauss(nang)
    weights=4.5*wt*L.legval(x,[0,0,0,0,1])
    V=L.legvander(x,nang-1)
    D=E('ij,jk->ik',V[:,:-1],L.legder(np.linalg.inv(V)))
    def physical(r):
        # r[:,0] measures log(x-s) relative to the initial cut.
        z=1/(1+(1/p.z[0]-1)*np.exp(-r[:,0]))
        mu=r[:,1]
        jets=np.empty((nang,6,9))
        for parity in (1,-1):
            ids=np.nonzero(PARITY==parity)[0]
            A,B=transform(p.z,p.u,z,mu,parity)
            for k,(i,j) in enumerate(((0,0),(1,0),(0,1),(2,0),(1,1),(0,2))):
                jets[:,k,ids]=E('ri,rj,ijd->rd',A[i],B[j],y[:,:,ids])
        return metric(p.s,z,mu,jets)[:2]

    def rhs(point):
        r,v=point
        h=physical(r)[1]
        ga=christoffel(h)[2]
        return np.array([v,-E('pijk,pi,pj->pk',ga,v,v)])

    def intrinsic(point):
        # Reconstruct the parallel wall entirely from its pullback metric.
        r,v=point
        G,H=physical(r)
        g,dg,ddg=G
        h,dh,_=H
        t=D@r
        tt=D@t
        assert np.min(t[:,1])>0 and np.max(abs(r[:,1]))<1
        b=E('pij,pi,pj->p',h,t,t)
        bx=E('pkij,pk,pi,pj->p',dh,t,t,t)+2*E('pij,pi,pj->p',h,tt,t)
        g1=E('pi,pijk->pjk',t,dg)
        g2=E('pi,pj,pijkl->pkl',t,t,ddg)+E('pi,pijk->pjk',tt,dg)
        J=np.linalg.solve(g,g1)
        tr=lambda a: np.trace(a,axis1=1,axis2=2)
        sx=tr(J)/2
        sxx=tr(np.linalg.solve(g,g2)-J@J)/2
        R=(-2*sxx+sx*bx/b-sx**2-tr(J@J)/4)/b
        density=np.sqrt(-np.linalg.det(g)*b)
        # Electric shear is the entire shift-dependent intrinsic source.
        m=g[:,1:,1:]
        l=g[:,1:,:1]
        omega=np.linalg.solve(m,l)
        dn=np.linalg.solve(m,g1[:,1:,:1]-g1[:,1:,1:]@omega)
        N2=(omega*l).sum(axis=(1,2))-g[:,0,0]
        electric=((m@dn)*dn).sum(axis=(1,2))/(2*N2*b)
        # Independent scalar curvature with both shifts zero. In local
        # proper meridian length, R_stat = R_spatial - 2 Delta N / N.
        t0=np.concatenate([np.ones((len(x),1,1)),-omega],axis=1)
        N2x=-(t0.swapaxes(1,2)@g1@t0)[:,0,0]
        N2xx=-(t0.swapaxes(1,2)@g2@t0)[:,0,0] + 4*N2*b*electric
        A=np.linalg.solve(m,g1[:,1:,1:])
        ux=tr(A)/2
        uxx=tr(np.linalg.solve(m,g2[:,1:,1:])-A@A)/2
        Rsp=(-2*uxx+ux*bx/b-ux**2-tr(A@A)/4)/b
        nx=N2x/(2*N2)
        lap=(N2xx/(2*N2)-nx**2+(ux-bx/(2*b))*nx)/b
        Rstat=Rsp-2*lap
        assert np.max(abs(Rstat+electric-R)) < 2.e-7
        # For off-shell diagnostics U''=(R+16+RicErr_nn-tr RicErr) U.
        eg,eh=einstein(*G,*H)
        defect=E('pij,pi,pj->p',eh,v,v)-tr(np.linalg.solve(h,eh))-tr(np.linalg.solve(g,eg))
        normal=np.max(abs(E('pij,pi,pj->p',h,v,t))/np.sqrt(b))
        unit=np.max(abs(E('pij,pi,pj->p',h,v,v)-1))
        return density,Rstat,electric,defect,max(normal,unit)

    r=np.column_stack([0*x,x])
    G,h=physical(r)
    hi=np.linalg.inv(h[0])
    v=hi[:,:,0]/np.sqrt(hi[:,0,0])[:,None]
    point=np.array([r,v])
    s=np.linspace(0,Lmax,steps+1)
    dl=Lmax/steps
    records=[intrinsic(point)]
    for _ in range(steps):
        k1=rhs(point)
        k2=rhs(point+dl*k1/2)
        k3=rhs(point+dl*k2/2)
        k4=rhs(point+dl*k3)
        point+=dl*(k1+2*k2+2*k3+k4)/6
        records.append(intrinsic(point))

    density,Rstat,W,err,norm=(np.array(z) for z in zip(*records))
    U=density/density[0]
    def trace(G,h,*args):
        g,_,K,k=cut(G,h,*args)
        return np.trace(np.linalg.solve(g,K),axis1=1,axis2=2)+k
    inner=p.inside(x)
    Kin=trace(*inner)
    Kout=trace(G,h,0*x,0*x)
    k=np.sqrt(14.)
    S=lambda t: np.sinh(t*k)/k
    C=np.cosh(Lmax*k)
    weight=S(Lmax-s[:,None])/S(Lmax)
    def integral(A):
        return simpson(weight*U*A,x=s,axis=0)
    # For the homogeneous control use the -6 weight.
    lam=7/3 if p.tau==4 else -1
    w=(wt+lam*weights/4.5)/2
    T=(U[-1]-C)/S(Lmax)-Kin
    m=U@w
    meanR=((Rstat*U)@w)/m
    I=integral(Rstat+2)
    elec=integral(W)
    errphi=integral(err)
    field=T-I-elec
    exact=Kout-Kin
    signed=weights@exact
    bound=w@T
    return dict(tau=p.tau,depth=p.depth,n=p.n,m=p.m,ng=nang,steps=steps,width=Lmax,
                lam=lam,kin=w@Kin,minimum=C+S(Lmax)*(w@Kin),observed=m[-1],
                Rlow=min(meanR),Rhigh=max(meanR),bound=bound,
                spatial=w@I,electric=w@elec,defect=w@errphi,
                mean_jump=.5*wt@exact,c4=signed,weighted_jump=w@exact,
                predicted_c4=weights@field,check=np.max(abs(field-errphi-exact)),normal=max(norm))


def thresholds():
    """Positive Taylor sums suffice for strict rational inequalities."""
    from fractions import Fraction as Q
    from math import factorial
    C=sum(Q(14,100)**j/factorial(2*j) for j in range(4))
    S=sum(Q(14,100)**j/(10*factorial(2*j+1)) for j in range(4))
    for m,A,delta in [('1.462','3.84','.018'),('1.457','3.83','.056')]:
        assert Q(m)<C+S*(Q(A)-Q(delta))
    for k2,m,A in [('13.75','1.462402','3.84'),('13','1.457059','3.83')]:
        C=sum((Q(k2)/100)**j/factorial(2*j) for j in range(4))
        S=sum((Q(k2)/100)**j/(10*factorial(2*j+1)) for j in range(4))
        assert Q(m)<C+S*Q(A)
    assert 9*Q('.018')==Q('.162') and 27*Q('.056')/7==Q('.216')
    print('PASS  rational volume and fourth-moment thresholds')


def run(mean=False):
    rows=[]
    for tau,depth in DEPTH.items():
        for i,state in enumerate(load(tau)):
            p=Projection(tau,22,6,depth,ref_power=3)
            if mean:
                p.projection[:]=SIG
                state=p.balance(state)
            for n,m in ((32,8),(44,10),(52,12)):
                q=Projection(tau,n,m,depth,ref_power=3)
                if mean:
                    q.projection[:]=SIG
                state=warm(p,q,state)
                p=q
                r=slab(p,state,nang=40,steps=16)
                if mean:
                    r.update(clock=p.factor,**p.stats(state[0]))
                    assert abs(r['mean_jump'])<2.e-8 and abs(r['dJ'])<1.e-8
                    if n==52:
                        print('reference-3 physical checks',r['ein'],r['metric'],flush=True)
                        assert r['ein']<3.e-4 and r['metric']<1.e-8
                assert r['kin']>=(3.84 if tau==-6 else 3.83)
                assert r['observed']<=(1.462 if tau==-6 else 1.457)
                rows.append(dict(root=i,**r))
                print(tau,i,n,'minimum %.8f observed %.8f min R %.5f bound %.6f '
                      'electric %.4g defect %.3g check %.3g normal %.3g'%(
                      r['minimum'],r['observed'],r['Rlow'],r['bound'],r['electric'],
                      r['defect'],r['check'],r['normal']),flush=True)
                assert r['Rlow']>-2 and r['bound']<-.025
                assert r['check']<2.e-6 and r['normal']<1.e-6
                assert abs(r['predicted_c4']-r['c4'])<1.e-4
                if n==52:
                    coarse=slab(p,state,nang=32,steps=12)
                    for k in ('minimum','observed','Rlow','bound','c4'):
                        assert abs(r[k]-coarse[k])<2.e-5
                        assert abs(r[k]-rows[-2][k])<2.e-5
    for d in ([] if mean else DEPTH.values()):
        p=Projection(0,32,8,d,ref_power=3)
        r=slab(p,(np.zeros_like(p.initial),0.,0.),nang=40,steps=16)
        rows.append(dict(root=-1,**r))
        print('Kerr control',d,'bound',r['bound'],'c4',r['c4'],'check',r['check'],flush=True)
        assert r['bound']>0 and abs(r['c4'])<1.e-8 and r['check']<1.e-7
    with (HERE/('flux.mean.csv' if mean else 'flux.csv')).open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        for row in rows:
            writer.writerow({k:format(v,'.13g') for k,v in row.items()})


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Please enable assertions.')
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mean',action='store_true',help='use zero mean trace jump closure')
    parser.add_argument('--exact',action='store_true',help='only check the rational inequalities')
    args=parser.parse_args()
    thresholds()
    if not args.exact:
        run(args.mean)
