"""delta = 0 (triangle edge): polish the track's stored point (input only) with my own trf solver at
its fixed state, in stages, tracking residual and how close E1, B1 are to the G-eigenvector e3."""
import sys,json,time,numpy as np
sys.dont_write_bytecode=True
import full342 as F
from scipy.optimize import least_squares
st=json.load(open('../../../state/cegar5x8/results/state.json')); inf=st['core_info'][342]
z=np.array(inf['z_best'],float); s=inf['state']
V=(z[:45]+1j*z[45:90]).reshape(15,3)
s3=s[2]; delta=s[1]+s[2]-1.0
print('track state',s,'delta',delta)
x=np.concatenate([V.real.ravel(),V.imag.ravel()])
fun=lambda y:F.resid_jac(np.concatenate([y,[s3]]),delta,False,s3)
jac=lambda y:F.resid_jac(np.concatenate([y,[s3]]),delta,True,s3)[1]
log=[]
for stage in range(8):
    t=time.time()
    sol=least_squares(fun,x,jac=jac,method='trf',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=3000)
    x=sol.x; Vx=(x[:45]+1j*x[45:]).reshape(15,3)
    e1=Vx[13]/np.linalg.norm(Vx[13]); b1=Vx[4]/np.linalg.norm(Vx[4])
    sv=np.linalg.svd(jac(x),compute_uv=False)
    row={'stage':stage,'res2':float(np.sum(fun(x)**2)),'1-|E1_3|^2':float(1-abs(e1[2])**2),'1-|B1_3|^2':float(1-abs(b1[2])**2),
         'smallest_sv':sv[-6:].tolist(),'nfev':int(sol.nfev),'t':time.time()-t}
    log.append(row); print(row,flush=True)
json.dump({'state':s,'delta':delta,'log':log},open('edge_polish.json','w'),indent=1)
