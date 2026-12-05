"""Numerical trajectory segments connecting the two section saddles exchanged by time reversal."""
import numpy as np
import scipy.optimize as so
import scipy.linalg as la
from hh import Map
R=np.array([1.,-1.])
def unit(w):
    return w/np.linalg.norm(w)
def eigs(A):
    vals,vs=np.linalg.eig(A)
    if not np.all(np.isreal(vals)) or max(vals)<1+1e-6:raise ValueError('not a saddle')
    return float(np.max(vals)),unit(vs[:,np.argmax(vals)]),unit(vs[:,np.argmin(vals)])

def find_saddles(P):
    B=P.fixed([2.6*P.E,1.1*np.sqrt(P.E)])
    if B is None or B[1]<.01:raise ValueError('wrong root')
    return B,B*R

def connection(P,f,seed=1e-7,offset=0):
    """Shoot unstable branch to the symmetry axis. Use coarse shooting for initialization,
    then solve all matching equations to avoid the conditioning of long forward iteration."""
    lam,u,s=eigs(P(f,True)[1]); sgn=np.sign(f[1])
    def shoot(sign):
        w=f+seed*sign*u
        chain=[w]
        for i in range(800):
            w=P(w)
            chain.append(w)
            if w[1]*sgn<0:
                return chain

            if i>5 and np.linalg.norm(w-f)<.05*seed:break
        return None
    p,m=shoot(1),shoot(-1)
    opts=[(len(x),j,x) for j,x in [(1,p),(-1,m)] if x is not None]
    if not opts:raise ValueError('no branch')
    _,sign,chain=min(opts,key=lambda z:z[0])
    u=sign*u
    n=len(chain)-1
    def coord(fr):
        z=f+u*(seed*fr)
        for i in range(n):z=P(z)
        return z[1]
    a=so.brentq(coord,1/(lam*lam),1.,xtol=1e-14)
    w=f+seed*a*u; points=[w]
    for i in range(n):points.append(P(points[-1]))
    points=np.array(points)
    def correct(points):
        # Border equations are scalar and the internal blocks are two dimensional.
        mat=np.zeros((2*n+2,2*n+2))
        vnormal=np.array([-u[1],u[0]])
        mat[0,:2]=vnormal
        res=[vnormal@(points[0]-f)]
        for i in range(n):
            w,A=P(points[i],True)
            mat[1+2*i:3+2*i,2*i:2*i+2]=A
            mat[1+2*i:3+2*i,2*i+2:2*i+4]=-np.eye(2)
            res.extend(w-points[i+1])
        mat[-1,-1]=1;res.append(points[-1,1])
        return la.solve(mat,-np.array(res)).reshape(-1,2)
    for it in range(4):
        points+=correct(points)
    points[-1,1]=0.
    whole=np.concatenate([points,R*points[-2::-1,:]])
    jac=np.array([P(z,True)[1] for z in whole])
    U=[u]
    for A in jac[:-1]:U.append(unit(A@U[-1]))
    U=np.array(U)
    S=R*U[::-1]
    ang=np.linalg.det(np.stack([U,S],axis=2))
    return dict(points=whole, U=U,S=S,J=jac,angle=ang,mid=n,lam=lam,
                residual=max(np.linalg.norm(P(a)-b) for a,b in zip(whole,whole[1:])))
if __name__=='__main__':
    import sys
    for en in sys.argv[1:]:
        P=Map(float(en))
        for f in find_saddles(P):
            res=connection(P,f)
            m=res['mid']; w=res['points'][m]
            print(en,'start',f,'mid',w, 'px',np.sqrt(2*P.E-w[0]**2+2*w[0]**3/3),'n',m,'mult',res['lam'],'split',res['angle'][m],'residual',res['residual'])
