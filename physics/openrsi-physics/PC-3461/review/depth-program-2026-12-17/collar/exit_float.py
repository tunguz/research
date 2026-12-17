"""FLOATING POINT: the exit chart.  On the exit face {l = -L, |x| <= Xb, |xi| <= Xi} (w slaved by K) compute
the required angle theta_req(x, xi): the regular right-axis direction (1, h_R/32) at the cut r = -32 (UNIFORM_SHOT
(7)), transported back to the face by the mode equation, as an angle in the xi = S^{-1}(u,v) frame.
Reports max |d theta/dx| and max |grad_xi theta| over a sample grid (central differences).
Usage: python exit_float.py LIB OUT.json K1 K2 ...   (LIB = compiled exp1_shoot library, for h_R only)"""
import sys, json, ctypes, numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp
from fcore import *
L,Xb,Xi=1e-3,1e-3,5e-3
def work(args):
    lib_path,K=args
    lib=ctypes.CDLL(lib_path); lib.right_end.argtypes=[ctypes.c_double]*3+[ctypes.POINTER(ctypes.c_double)]
    M,P,Pi,S,(m,gam,om)=eigbasis(K); Ep=np.array([2*gam,m,0,0,0.]); Si=np.linalg.inv(S)
    def solve_w(c):
        c=np.array(c,float)
        for it in range(60):
            f=Kof(Ep+P@c)-K; e=1e-7; c2=c.copy(); c2[4]+=e; df=(Kof(Ep+P@c2)-K-f)/e; c[4]-=f/df
            if abs(f)<1e-17: break
        return c
    def rhs_full(t,y):
        X=y[:5]; r,G=X[0],X[1]; Nm=np.array([[r,-G],[10,-1.5*r]])
        return np.concatenate([rhs(X),(Nm@y[5:9].reshape(2,2)).ravel()])
    def cut(t,y): return y[0]+32
    cut.terminal=True; cut.direction=-1
    def th(p):
        c=solve_w([-L,p[0],p[1],p[2],0.0]); y0=np.concatenate([Ep+P@c,np.eye(2).ravel()])
        sol=solve_ivp(rhs_full,(0,400),y0,method='DOP853',rtol=1e-12,atol=1e-14,events=cut)
        if sol.status!=1: return np.nan
        X=sol.y[:5,-1]; Ph=sol.y[5:9,-1].reshape(2,2); out=(ctypes.c_double*5)()
        lib.right_end(X[1],X[0]*X[2],X[0]**2*X[3],out)
        chi=Si@np.linalg.solve(Ph,np.array([1.0,out[1]/32])); return np.arctan2(chi[1],chi[0])
    e=1e-6; gx=[]; gxi=[]
    pts=[(x,0,0) for x in (-Xb,0,Xb)]
    for x in (-Xb,0,Xb):
        for rr in (Xi/4,Xi/2,3*Xi/4,Xi):
            for a in np.linspace(0,2*np.pi,24,endpoint=False): pts.append((x,rr*np.cos(a),rr*np.sin(a)))
    for p in pts:
        p=np.array(p); d=[]
        for k in range(3):
            q1=p.copy(); q2=p.copy(); q1[k]+=e; q2[k]-=e
            t1,t2=th(q1),th(q2); dt=(t1-t2+np.pi/2)%np.pi-np.pi/2; d.append(dt/(2*e))
        gx.append(abs(d[0])); gxi.append(np.hypot(d[1],d[2]))
    return dict(K=K,Lx=float(np.max(gx)),Lxi=float(np.max(gxi)),npts=len(pts))
if __name__=='__main__':
    lib=sys.argv[1]; out=sys.argv[2]; Ks=[float(k) for k in sys.argv[3:]]
    with Pool(4) as pool: res=pool.map(work,[(lib,K) for K in Ks])
    for r in res: print(r)
    json.dump(res,open(out,'w'),indent=1)
