"""Extreme eigenvalues over W (not just sampled points): max_u h_W(uu^dag) and min_u min_W u^dag G u,
Nelder-Mead over u in CP^2, full 2187-word SDP per evaluation."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import time, json, numpy as np
from scipy.optimize import minimize
from ind import *
Fq = Fourier()
def u_of(p):
    a,b,c,d=p
    return np.array([np.cos(a),np.sin(a)*np.cos(b)*np.exp(1j*c),np.sin(a)*np.sin(b)*np.exp(1j*d)])
def p_of(u):
    u=u/np.linalg.norm(u); u=u*np.exp(-1j*np.angle(u[0])) if abs(u[0])>1e-9 else u
    a=np.arccos(min(1,abs(u[0]))); r=np.sqrt(abs(u[1])**2+abs(u[2])**2)
    b=np.arctan2(abs(u[2]),abs(u[1])) if r>1e-12 else 0.0
    return np.array([a,b,np.angle(u[1]),np.angle(u[2])])
log=[]
def hmax(p):
    u=u_of(p); D=np.outer(u,u.conj())
    st,G,obj=Fq.support(-D); v=-obj
    log.append(('max',p.tolist(),v,st)); return -v
def hmin(p):
    u=u_of(p); D=np.outer(u,u.conj())
    st,G,obj=Fq.support(D); v=obj
    log.append(('min',p.tolist(),v,st)); return v
t0=time.time()
res={}
starts_max=[np.array([0.4795,0.2397-0.4152j,-0.735]), np.array([0,0,1.0+0j])]
starts_min=[np.array([1,1,0])/np.sqrt(2)+0j, np.array([0.7071,-0.3536+0.6124j,0.0])]
best_max=-1; best_min=9
for k,u0 in enumerate(starts_max):
    r=minimize(hmax,p_of(u0)+0.01,method='Nelder-Mead',options={'maxfev':45,'xatol':1e-5,'fatol':1e-9})
    best_max=max(best_max,-r.fun); print('max start',k,'value',-r.fun,'nfev',r.nfev,'%.0fs'%(time.time()-t0),flush=True)
    res['max_start%d'%k]={'value':float(-r.fun),'u':[[float(z.real),float(z.imag)] for z in u_of(r.x)]}
for k,u0 in enumerate(starts_min):
    r=minimize(hmin,p_of(u0)+0.01,method='Nelder-Mead',options={'maxfev':45,'xatol':1e-5,'fatol':1e-9})
    best_min=min(best_min,r.fun); print('min start',k,'value',r.fun,'nfev',r.nfev,'%.0fs'%(time.time()-t0),flush=True)
    res['min_start%d'%k]={'value':float(r.fun),'u':[[float(z.real),float(z.imag)] for z in u_of(r.x)]}
# random probes
rng=np.random.default_rng(7)
for k in range(30):
    u=rng.normal(size=3)+1j*rng.normal(size=3); u/=np.linalg.norm(u)
    p=p_of(u); a=-hmax(p); b=hmin(p)
    best_max=max(best_max,a); best_min=min(best_min,b)
res['best_max_lambda_over_W']=best_max; res['best_min_lambda_over_W']=best_min
res['log']=log
json.dump(res,open('t_eig.json','w'),indent=1)
print('best max eigen %.6f  best min eigen %.6f  evals %d  %.0fs'%(best_max,best_min,len(log),time.time()-t0))
