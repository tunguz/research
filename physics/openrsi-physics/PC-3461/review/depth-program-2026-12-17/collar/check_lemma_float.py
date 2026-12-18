"""FLOATING POINT sanity check of the block lemma on actual deep shots (K = 0.02, one point of the '+' arc):
compare pi dI_mid/dd (finite differences of the exit-section phase) with the lemma's lower bound Q |dl(T)|."""
import sys, ctypes, numpy as np
from scipy.integrate import solve_ivp
from fcore import *
K=0.02; L=1e-3; row=50
lib=ctypes.CDLL(sys.argv[1]); lib.right_end.argtypes=[ctypes.c_double]*3+[ctypes.POINTER(ctypes.c_double)]
tr=np.load(sys.argv[2]+f'/trace_K{K:g}_b+1.npz'); A0=tr['A'][row]; nu=tr['nu'][row]
M,P,Pi,S,(m,gam,om)=eigbasis(K); Ep=np.array([2*gam,m,0,0,0.]); Si=np.linalg.inv(S)
def rhs_full(t,y):
    X=y[:5]; r,G=X[0],X[1]; Nm=np.array([[r,-G],[10,-1.5*r]])
    return np.concatenate([rhs(X),(Nm@y[5:9].reshape(2,2)).ravel()])
def cut(t,y): return y[0]+32
cut.terminal=True; cut.direction=-1
def theta_req(X0):
    y0=np.concatenate([X0,np.eye(2).ravel()])
    sol=solve_ivp(rhs_full,(0,400),y0,method='DOP853',rtol=1e-12,atol=1e-14,events=cut)
    X=sol.y[:5,-1]; Ph=sol.y[5:9,-1].reshape(2,2); out=(ctypes.c_double*5)()
    lib.right_end(X[1],X[0]*X[2],X[0]**2*X[3],out)
    chi=Si@np.linalg.solve(Ph,np.array([1.0,out[1]/32])); return np.arctan2(chi[1],chi[0])
T_IN=16.1   # entrance time t0 of this normal family into B (entrance_float.py)
def exitl(t,y): return (Pi@(y[:5]-Ep))[0]+L if t>T_IN else 1.0
exitl.terminal=False; exitl.direction=-1
def run(d):
    A=A0+d*nu; X0,d0=germ(np.exp(A[0]),np.exp(A[1]),K); sg=np.sign(d0)
    sol=solve_ivp(lambda t,y: rhs(y),(0,80),X0,method='DOP853',rtol=1e-13,atol=1e-16,events=exitl,dense_output=True)
    T=[t for t in sol.t_events[0] if t>T_IN][0]; ts=np.linspace(0,T,20001); Y=sol.sol(ts)
    ch=Si@(sg*Y[3:5]); ph=np.unwrap(np.arctan2(ch[1],ch[0]))
    XT=sol.sol(T); tq=theta_req(XT)
    I=(ph[-1]-tq)/np.pi
    return I,T,sol
for d in (-1e-9,-1e-8,-1e-7):
    h=abs(d)*1e-5
    Ip,Tp,sp=run(d+h); Im,Tm,sm=run(d-h); I0,T0,s0=run(d)
    dI=((Ip-Im+0.5)%1-0.5)/(2*h)                       # lift-safe for the small difference
    lT=lambda s: (Pi@(s.sol(T0)-Ep))[0]
    ul=abs(lT(sp)-lT(sm))/(2*h)
    print(f'd={d:.0e} T={T0:.2f} I_mid={I0:.4f}  pi*dI/dd={np.pi*dI:.4e}  |dl(T)|={ul:.4e}  ratio={np.pi*abs(dI)/ul:.1f} (lemma lower bound uses Q, about 1.3e3 here)')
