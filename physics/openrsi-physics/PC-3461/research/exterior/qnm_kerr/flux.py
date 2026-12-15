"""Cross-check the EF pencil with the independent static flux Riccati problem."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root

def shoot(w,s=1.4,k=2.,left=.005,right=.001,tol=1.e-11,join=.4):
    d=s**2*(1+2*s)
    e=2*s*(1+s)**2*d
    def xmap(t):
        u=1-t+1j*k*t*(1-t)**3
        return s/u**2,2*s*(1-1j*k*(1-t)**2*(1-4*t))/u**3
    def metric(x):
        return (x-s)**2*(x+1+2*s),np.sqrt(x*(x*x+d))
    def rhs(t,v):
        x,dx=xmap(t)
        B,phi=metric(x)
        b=(x*x+d)/x
        Bp=2*(x-s)*(x+1+2*s)+(x-s)**2
        H=16*d*d/(3*x*(x*x+d)*(3*x*x+d))
        Hp=-H*(1/x+2*x/(x*x+d)+6*x/(3*x*x+d))
        W=-4/3+16*b/(3*x)+16*e/(3*x*b*b)+B*Hp+Bp*H
        return dx*(W-(w*w*phi*phi+v*v)/(2*B))
    def side(t,v):
        sol=solve_ivp(rhs,[t,join],[v],method='DOP853',first_step=.04*min(t*t/(1+abs(w)),1-t),rtol=tol,atol=tol)
        assert sol.success
        return sol.y[0,-1]
    x=xmap(left)[0]
    y=xmap(1-right)[0]
    a=side(left,-1j*w*metric(x)[1])
    b=side(1-right,-4*metric(y)[0]/y)
    return a-b


def refine(w,**params):
    def f(a):
        t=shoot(complex(*a),**params)
        return [t.real,t.imag]
    sol=root(f,[w.real,w.imag],tol=1e-11)
    return complex(*sol.x),np.linalg.norm(sol.fun)

if __name__=='__main__':
    from squashing import modes
    for n,w in enumerate(modes(60,k=1.8)[:5]):
        print(n,w,shoot(w))
        y,r=refine(w)
        print(' refined',y,r,abs(w-y))
