"""Two-sided transfer on the physical phase space."""
import numpy as np
from transfer import IN,OUT,change,operator,system
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def orth(A):
    Q,R=np.linalg.qr(A)
    return Q*np.sign(np.diag(R))[None,:]


def move(sigma,chart,B,start,end,tol,s,step=.6):
    def f(t,v):
        return operator(t,sigma,chart,s).dot(v.reshape(10,5)).ravel()
    grid=np.linspace(start,end,1+int(np.ceil(abs(end-start)/step)))
    for a,b in zip(grid[:-1],grid[1:]):
        sol=solve_ivp(f,(a,b),B.ravel(),method='DOP853',rtol=tol,atol=tol*.03)
        if not sol.success:
            raise ArithmeticError(sol.message)
        B=orth(sol.y[:,-1].reshape(10,5))
    return B


def evans(sigma,tol=1.e-9,w=19,U=11,transition=-6.7,match=-2,
          s=7/5,wall=False,details=False):
    a=1+3*s
    H=2*s*s*(1+s)
    h=sigma*np.sqrt(s*H)/(2*a)
    start=np.log(h/w)
    z=system(start,sigma,s)[1]
    inner=np.eye(10)[:,5:] if wall else orth(np.vstack((np.eye(5),np.eye(5)*z/2)))
    # The difference from the infinite limit is O(exp(-45)).
    outer=orth(operator(45,sigma,OUT,s)[:,5:])
    left=move(sigma,IN,inner,start,transition,tol,s)
    left=orth(change(transition,sigma,IN,OUT,s).dot(left))
    left=move(sigma,OUT,left,transition,match,tol,s)
    right=move(sigma,OUT,outer,U,match,tol,s)
    block=np.column_stack((left,right))
    if details:
        return np.linalg.svd(block,compute_uv=False)[-2:]
    return np.linalg.det(block)


def table():
    print("tol,w,U,transition,match,inner,sigma,D_0028,D_00284,second_sv,last_sv")
    runs=[(1.e-8,14,8,-6.7,-2,True),(1.e-10,18,10,-6.7,-2,True),
          (1.e-11,24,12,-6.2,-1,False),(1.e-12,27,14,-7,-3,False),
          (1.e-13,30,16,-6.7,-2,False),(3.e-14,37,17,-6.3,-1.5,True)]
    for tol,w,U,transition,match,wall in runs:
        def f(sigma,details=False):
            return evans(sigma,tol,w,U,transition,match,wall=wall,details=details)
        d0,d1=f(.0028),f(.00284)
        assert d0>0>d1
        root=brentq(f,.0028,.00284,xtol=5.e-17)
        a,b=f(root,True)
        assert a>.01 and b<1.e-10
        print(tol,w,U,transition,match,'wall' if wall else 'ingoing',
              root,d0,d1,a,b,sep=',',flush=True)


if __name__=='__main__':
    table()
