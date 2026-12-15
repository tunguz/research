"""Replay geometry, physical Einstein, off-node matching and source tests."""
from pathlib import Path
import csv
from scipy.special import roots_legendre
import numpy as np
from refine import load_solution
from diagnostics import end
from drive import HERE, sample, metric, axes
from solve import mesh
from shoot_wall import wall, quotient
from gram import einstein, normalized, spin_density

FILES=('a','fine10','test25','fine25','cut25','test50','fine50')


def surface(p,y,c,mu):
    # Use the actual interpolated metric, including H*V alias at the boundary.
    fields=sample(p.z,p.u,np.array([1.]),mu,y)
    j,b,l,h,w,v=fields[:,0,[1,4,5,6,7,8]].T
    q=1-mu**2
    U=mu+2*q*h
    dU=1-4*mu*h+2*q*fields[:,2,6]
    Om=np.sqrt((1+2*p.s)/(2*p.s))
    N=np.exp(-b/2)
    V=v*Om
    Q=(1+w)*Om+V*U/2
    E=np.exp(j-b)*(1-U**2)/(q*dU**2)
    F=np.exp(j-b+q*l)*q/(1-U**2)
    alias=np.max(abs(fields[:,0]-end(mu,c)))
    assert dU.min()>0 and min(E.min(),F.min(),N.min())>0
    return dict(U=U,dU=dU,N=N,q=Q,V=V,E=E,F=F),alias


def invariant(p,y,c,n=112):
    x,w=roots_legendre(n)
    f,alias=surface(p,y,c,x)
    weights=w*f['dU']/2
    assert abs(sum(weights)-1)<1e-10
    clock=sum(weights*f['N'])
    omega=sum(weights*f['q'])
    f['q']-=omega
    for k in ('N','q','V'):
        f[k]/=clock
    return f,weights,clock,omega,alias


def compare(p,y,c,clock,omega,file):
    a=np.genfromtxt(file,delimiter=',',names=True)
    mu=a['U'].copy()
    for _ in range(9):
        f,_=surface(p,y,c,mu)
        mu-=(f['U']-a['U'])/f['dU']
    assert abs(f['U']-a['U']).max()<1.e-11
    f['q']-=omega
    for k in ('N','q','V'):
        f[k]/=clock
    return {k:np.max(abs(f[k]-a[k])) for k in ['N','q','V','E','F']}


def check_inner(p):
    # Direct orthonormal evaluation of full nonlinear Gram and spin over the interior.
    x,w=roots_legendre(54)
    h=axes.horizon(p.tau,x)
    C=2*np.sqrt(2*p.s*(1+p.s))*(2/p.s-1/(1+p.s))
    from scipy.integrate import quad
    s=p.s
    R=C*quad(lambda t:.5/np.sqrt(t+s*s*(1+2*s)/t),s,s/(1-p.z[0]))[0]
    R*=h['G']*(1+3*s)/s
    J=2*axes._source()[p.tau][1]['j_left']
    err=drift=0.
    for rho in np.r_[np.geomspace(.002,.9,12)*min(R),max(R)]:
        G,h=quotient(*wall(p.tau,x,rho,N=p.N))
        e=normalized(G[0],h[0],*einstein(*G,*h))
        err=max(err,*(np.max(np.abs(r)) for r in e))
        j=spin_density(G[0],G[1],h[0])[:,0]
        drift=max(drift,abs((w*j).sum()/J-1))
    return err,drift


def audit(name):
    p,y,c=load_solution(name+'.npz')
    assert np.all(np.isfinite(y))
    bc=abs(p.operator(p.jet(y))[0]).max()
    t=(np.arange(2*p.n)+.5)/(2*p.n)
    z=np.exp(-p.depth*((1+np.cos(np.pi*t))/2)**p.power)
    # Exclude the last few ulps of 1. They magnify roundoff in physical checks.
    z=np.unique(np.r_[p.z[0],z[z<1-1.e-8],1-10.**np.arange(-8.,-1.)])
    u=roots_legendre(4*p.m+1)[0][2*p.m:]
    e,xi,det=p.check(y,z,u)
    zz,uu=mesh(z,u)
    G,h,v=metric(p.s,zz,uu,sample(p.z,p.u,z,u,y))
    assert np.min(np.linalg.det(h[0]))>0 and np.min(v[4])>0
    assert min(np.linalg.det(G[0][:,1:,1:]))>0
    f,b,k,l=p.gap(y,u)
    J=2*axes._source()[p.tau][1]['j_left']
    j=p.spin(y,np.linspace(p.z[0],.94,16),48)
    inner,inner_spin=check_inner(p)
    g,w,clock,omega,alias=invariant(p,y,c)
    from scipy.special import eval_legendre
    q={f'q{j}':(2*j+1)*sum(w*g['q']*eval_legendre(j,g['U'])) for j in [2,4,6,8]}
    row=dict(file=name,tau=p.tau,n=p.n,m=p.m,L=p.L,N=p.N,power=p.power,zc=p.z[0],
             bulk=bc,inner=inner,outer=e.max(),xi=xi.max(),det=det.max(),
             metric=max(abs(f).max(),abs(b).max()),jump=max(abs(k).max(),abs(l).max()),
             inner_spin=inner_spin,spin=max(abs(j/J-1)),alias=alias,clock=clock,
             omega=omega,dU=g['dU'].min(),**q)
    if name.startswith('fine'):
        write(name+'_source.csv',[dict(zip(g,line)) for line in zip(*g.values())])
    print(name,'inner %.2g outer %.2g xi %.2g jump %.2g spin %.2g alias %.2g q4 %.11g'
          %(inner,e.max(),xi.max(),row['jump'],row['spin'],alias,q['q4']),flush=True)
    return row


def write(name,rows):
    with (HERE/name).open('w') as stream:
        wr=csv.DictWriter(stream,rows[0].keys(),lineterminator='\n')
        wr.writeheader()
        wr.writerows(rows)


if __name__=='__main__':
    result=[audit(name) for name in FILES]
    write('results.csv',result)
    comparisons=[]
    for name,num in [('fine10',28),('fine25',16)]:
        p,y,c=load_solution(name+'.npz')
        _,_,clock,omega,_=invariant(p,y,c)
        path=HERE.parent/'outward'/f'boundary_{p.tau}_{num}.csv'
        errors=compare(p,y,c,clock,omega,path)
        print(name,'absolute discrepancies',errors)
        comparisons.append(dict(elliptic=name,radial=path.name,**errors))
    write('comparison.csv',comparisons)
