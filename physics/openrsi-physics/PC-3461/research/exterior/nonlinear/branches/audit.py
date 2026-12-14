"""Audit the finite-wall matching projections and two-parameter sensitivity."""
import csv
from pathlib import Path
import sys

import numpy as np
from scipy import linalg
from numpy.polynomial.legendre import legval

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from balanced import Balanced
from deturck import metric, christoffel, PARITY
from gram import normalized, spin_density
from match import cut
from solve import sample

# The seven nonzero K components in the wall's orthonormal frame, in
# addition to the Komar spin density. Here time is normal to the torus.
SPIN, TT, PSI, PHI, TPSI, TPHI, CROSS, MER = range(8)
WEIGHT = np.array([0.,1.,1.,1.,2.,2.,2.,1.])


def components(K, mer):
    return np.column_stack([K[:,0,0],K[:,1,1],K[:,2,2],K[:,0,1],
                            K[:,0,2],K[:,1,2],mer])


def observables(s,z,u,jets):
    """Analytic in jets for complex-step differentiation."""
    G,h,values=metric(s,z,u,jets)
    _,_,_,q,N2,b,F,H,_,W,V=values
    g,dg,_=G
    I,_,gamma,_=christoffel(h)
    root=np.sqrt(I[:,0,0])
    normal=I[:,:,0]/root[:,None]
    K=.5*np.einsum('pi,piab->pab',normal,dg)
    L=np.zeros_like(g)
    L[:,0,0]=1/np.sqrt(N2)
    L[:,1,0]=-W*L[:,0,0]
    L[:,2,0]=-V*L[:,0,0]
    L[:,1,1]=1/np.sqrt(b)
    L[:,2,2]=1/np.sqrt(F*q)
    L[:,1,2]=-H*L[:,2,2]
    mer=-gamma[:,1,1,0]/(root*h[0][:,1,1])
    spin=spin_density(g,dg,h[0])[:,0]
    return np.column_stack([spin,components(L.swapaxes(1,2)@K@L,mer)])


class Projection(Balanced):
    def __init__(self,tau,n=22,m=6,depth=6,ref_power=4):
        super().__init__(tau,n,m,depth,ref_power=ref_power)
        gi,b,ki,li=cut(*self.inside(self.quad))
        base=np.broadcast_to(np.eye(2),(len(gi),2,2))
        kin=normalized(gi,base,ki,0*base)[0]
        self.inner=np.column_stack([0*self.quad,components(kin,li)])
        self.inner[:,SPIN]=.5*self.target[0]
        self.offset=0.
        self.projection=np.zeros((len(gi),8))
        self.projection[:,TT]=1
        self.weights=self.wt[:,None]*WEIGHT[None,:]/2

    def observed(self,y):
        f=sample(self.z,self.u,self.z[:1],self.quad,y)
        return observables(self.s,self.z[0]+0*self.quad,self.quad,f)-self.inner

    def constraints(self,y,gradient=False):
        f=sample(self.z,self.u,self.z[:1],self.quad,y)
        def evaluate(t):
            fields=observables(self.s,self.z[0]+0*self.quad,self.quad,t)-self.inner
            return np.column_stack([fields[:,SPIN],(fields*self.projection).sum(1)])
        value=self.wt@evaluate(f)-[0.,2*self.offset]
        if not gradient:
            return value
        g=f.astype(complex)
        grad=np.zeros((2,)+y.shape)
        for i in range(3):
            for j,p in enumerate(PARITY):
                g[:,i,j]+=1.e-24j
                v=evaluate(g).imag*1.e24
                g[:,i,j]-=1.e-24j
                grad[:,:,:,j]+=(np.einsum('ij,jk->ik',v.T*self.wt,self.matrix[p][i])).reshape(2,-1,self.m)
        return value,grad.reshape(2,-1)

    def response(self,data):
        """Variations in alpha and relative omega solving all interior/gauge rows."""
        y,a,w=data
        f=self.jet(y)
        r,I=self.operator(f)
        assert abs(r).max()<2.e-7
        mat=self.jac(f,I)
        rhs=np.empty((len(self.index),2))
        delta=[]
        for i in (0,1):
            trial=y.astype(complex)
            self.correct(trial,a+1.e-24j*(i==0),w+1.e-24j*(i==1))
            delta.append(trial.imag*1.e24)
            rhs[:,i]=-self.operator(self.jet(trial))[0].ravel()[self.index].imag*1.e24
        d=linalg.solve(mat,rhs,overwrite_a=True)
        cols=[]
        for i,dy in enumerate(delta):
            dy[self.part][self.active]=d[:,i]
            trial=y+1.e-24j*dy
            resid=self.operator(self.jet(trial))[0].imag*1.e24
            err=abs(resid).max()/max(1.,abs(rhs[:,i]).max())
            assert err<1.e-6,err
            cols.append(self.observed(trial).imag*1.e24)
        return np.stack(cols,axis=-1)

    def tangent(self,data):
        R=self.observed(data[0])
        S=self.response(data)
        J=self.wt@S[:,SPIN]
        q=np.sqrt(self.weights)
        X=(q[:,:,None]*S).reshape(-1,2)
        f=(q*R).ravel()
        free=np.linalg.lstsq(X,-f,rcond=None)[0]
        c=np.array([1.,-J[0]/J[1]])
        fixed=-(X@c)@f/np.linalg.norm(X@c)**2*c
        unit=(S[:,:,0]+c[1]*S[:,:,1])/np.linalg.norm(X@c)
        norm=lambda t:np.linalg.norm(f+X@t)
        return unit, dict(rms=np.linalg.norm(f),unconstrained=norm(free),
                          fixed_spin=norm(fixed),dalpha=fixed[0],domega=fixed[1])

    def guess(self):
        tag='minus6' if self.tau==-6 else 'plus4'
        with np.load(HERE.parent/('outer_'+tag+'.npz'),allow_pickle=False) as f:
            y=sample(f['z'],f['mu'],self.z,self.u,f['fields'])[:,0].reshape(self.initial.shape)
            a=float(f['log_clock'])
            w=float(f['omega_relative'])
        return self.balance((y,a,w))


def report(p,data):
    y,a,w=data
    residual=p.observed(y)
    rms=np.linalg.norm(np.sqrt(p.weights)*residual)
    rows=p.stats(y)
    diff=p.gap(y,p.quad)
    assert np.max(abs(components(*diff[2:])-residual[:,1:]))<1.e-4
    return dict(clock=np.exp(a),omega=w,rms=rms,mean_tt=.5*p.wt@residual[:,TT],
                P4_tt=4.5*p.wt@(residual[:,TT]*legval(p.quad,[0,0,0,0,1])),
                **{key:rows[key] for key in ('jump','equator','metric','ein','xi','drift','dJ')})

SIG=np.array([0.,-1.,1.,1.,0.,0.,0.,1.])
SIG2=np.array([0.,1.,1.,1.,-2.,-2.,2.,1.])


def gauss_rhs(k):
    """Gauss contraction, K^2 - K_ab K^ab, for a spacelike normal."""
    return (k@SIG)**2-(k*k)@SIG2


def gauss_lhs(inner):
    """Intrinsic scalar plus 12 of the four-dimensional Lorentzian wall.

    Eliminating angular cross terms leaves metric B dmu² + G_ab dxi^a dxi^b.
    Use differentiation along the graph and its proper distance.
    """
    (g,dg,ddg),(h,dh,_),m,l=inner
    tangent=np.column_stack([m,np.ones_like(m)])
    B=np.einsum('pij,pi,pj->p',h,tangent,tangent)
    B1=np.einsum('pkij,pk,pi,pj->p',dh,tangent,tangent,tangent)
    B1+=2*l*np.einsum('pi,pi->p',h[:,0],tangent)
    g1=np.einsum('pijk,pi->pjk',dg,tangent)
    g2=np.einsum('pijkl,pi,pj->pkl',ddg,tangent,tangent)+l[:,None,None]*dg[:,0]
    I=np.linalg.inv(g)
    A=I@g1
    tr=lambda z:z.trace(axis1=1,axis2=2)
    rho1=.5*tr(A)
    rho2=.5*tr(I@g2-A@A)
    return 12+(-2*rho2+rho1*B1/B-rho1**2-.25*tr(A@A))/B


def details(p,data):
    r=report(p,data)
    y=data[0]
    residual=p.observed(y)
    t=residual@SIG
    # The unit outward normals fix the sign. This scalar is independent
    # of boosts or arbitrary mixing of the Killing fields at the cut.
    tr4=4.5*p.wt@(t*legval(p.quad,[0,0,0,0,1]))
    rin=gauss_lhs(p.inside(p.quad))
    gauss_in=abs(rin-gauss_rhs(p.inner)).max()
    outer=p.outside(y,p.z[:1],p.quad)
    rout=gauss_lhs((*outer,p.quad*0,p.quad*0))
    gauss_out=abs(rout-gauss_rhs(p.inner+residual)).max()
    teq=p.gap(y,np.array([0.]))
    tr_eq=components(teq[2],teq[3])[0]@SIG[1:]
    return dict(**r,trace_P4=tr4,trace_max=abs(t).max(),trace_eq=tr_eq,
                tt_eq=teq[2][0,0,0],gauss_inner=gauss_in,gauss_outer=gauss_out)


def conditions(p,unit):
    p4=legval(p.quad,[0,0,0,0,1])
    tt=np.zeros(8)
    tt[TT]=1
    full=np.ones_like(p.quad)
    for mode,w in [('baseline',full),('polar',full+1.5*p4),('central',full-p4)]:
        yield mode,w[:,None]*tt
    # Evaluation at zero of the Gauss interpolant. Compare the direct
    # equatorial timelike jump as an independent check.
    v=sum((2*k+1)*legval(0.,[0]*k+[1])*legval(p.quad,[0]*k+[1])
          for k in range(len(p.quad)))
    yield 'equatorial',v[:,None]*tt
    yield 'mean_trace',full[:,None]*SIG
    yield 'tangent',unit*WEIGHT


def save(name,rows):
    with (HERE/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n')
        w.writeheader()
        for r in rows:
            w.writerow({k:format(v,'.12g') if isinstance(v,(np.floating,float)) else v
                        for k,v in r.items()})


def run():
    rows=[]
    slopes=[]
    for tau in (-6,4):
        for n,m in ((22,6),(32,8),(44,10)):
            p=Projection(tau,n,m)
            data=p.guess()
            unit,summary=p.tangent(data)
            slopes.append(dict(tau=tau,n=n,m=m,**summary))
            for tag,proj in conditions(p,unit):
                p.projection=proj
                result=p.balance(data)
                r=details(p,result)
                print(tau,n,m,tag,'rms %.8f jump %.7f P4 %.7f eq %.8f Gauss %.2g %.2g'%(
                    r['rms'],r['jump'],r['trace_P4'],r['equator'],r['gauss_inner'],r['gauss_outer']),flush=True)
                assert abs(r['dJ'])<1.e-8
                assert r['gauss_inner']<1.e-7
                if n>=32:
                    assert r['gauss_outer']<.001
                    assert r['ein']<.001
                    if tag=='equatorial':
                        assert abs(r['tt_eq'])<1.e-7
                rows.append(dict(tau=tau,n=n,m=m,projection=tag,**r))
    save('audit_projections.csv',rows)
    save('audit_tangent.csv',slopes)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    run()
