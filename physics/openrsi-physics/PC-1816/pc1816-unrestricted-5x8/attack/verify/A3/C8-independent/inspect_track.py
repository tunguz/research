"""Read (only) the track's stored best point z_best for core 342 and inspect its structure
with my own formulas (no track code imported)."""
import sys, json, numpy as np
sys.dont_write_bytecode=True
from red342 import *
st=json.load(open('../../../state/cegar5x8/results/state.json'))
inf=st['core_info'][342]
z=np.array(inf['z_best'],float)
print('stored residual2',inf['residual2'],'state',inf['state'],'settings_used',inf['settings_used'])
# compressed setting labels: core uses settings 0..4 directly (5 settings); nvec=15
nv=15
V=(z[:3*nv]+1j*z[3*nv:6*nv]).reshape(nv,3)
s=inf['state']; g=np.array([1.0,s[1]**2,s[2]**2])
U=[polar(V[3*x:3*x+3].T) for x in range(5)]
print('my full check (edge max, orth defect):',full_check(U,g))
D,E=U[3],U[4]; K=1/g
def par(u,v): # 1-|<u,v>|^2 for unit vectors
    u=unit(u);v=unit(v);return 1-abs(np.vdot(u,v))**2
print('caseX: 1-|<D2,K^2E0>|^2 =',par(D[:,2],K*K*E[:,0]),'  caseY: 1-|<E1,K^2D2>|^2 =',par(E[:,1],K*K*D[:,2]))
r,_,n=reduced(D,E,g); print('reduced |r|',np.abs(r),' norms b,c,a',n)
print('|D|^2=\n',np.abs(D)**2,'\n|E|^2=\n',np.abs(E)**2)
for x in range(3): print('setting',x,'|U|^2=\n',np.abs(U[x])**2)
# coincident rays across settings
for x in range(5):
  for y in range(x+1,5):
    for i in range(3):
      for j in range(3):
        d=1-abs(np.vdot(U[x][:,i],U[y][:,j]))**2
        if d<1e-6: print('coincident ray',(x,i),(y,j),d)
