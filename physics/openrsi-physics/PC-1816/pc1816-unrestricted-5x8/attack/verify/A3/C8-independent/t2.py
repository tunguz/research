import sys,time,numpy as np
sys.dont_write_bytecode=True
from full342 import *
from red342 import full_check, polar
# jacobian check
rng=np.random.default_rng(1); z=random_start(rng,0.01); r,J=resid_jac(z,0.01)
Jn=np.zeros_like(J); h=1e-7
for k in range(91):
    e=np.zeros(91); e[k]=h; Jn[:,k]=(resid_jac(z+e,0.01,False)-resid_jac(z-e,0.01,False))/(2*h)
print('jac err',np.max(np.abs(J-Jn)), J.shape)
for delta in (-0.05,0.0,1e-2):
    t=time.time(); best=(np.inf,None)
    for sd in range(12):
        c,x=solve(delta,1000+sd,nfev=2000)
        if c<best[0]: best=(c,x)
    c,x=best; V=(x[:45]+1j*x[45:90]).reshape(15,3); g,_=gvec(x[90],delta)
    U=[polar(V[3*k:3*k+3].T) for k in range(5)]
    print(f'delta={delta:+.2e} best res2={c:.3e} s3={x[90]:.6f} s2={1-x[90]+delta:.6f} fullcheck={full_check(U,g)} {time.time()-t:.1f}s',flush=True)
