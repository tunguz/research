"""Radial function of the G33 = 0.4 face: G = diag(.3,.3,.4) + r (e^{i th} E12 + h.c.), max r over W
(full 2187-word SDP), compared with the hexagon through the six reported extreme points."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import time, json, numpy as np
from ind import *
Fq = Fourier()
S2=np.sqrt(2)
def lincons(th):
    cons=[]
    def eq(a,b):
        cons.append((a,b)); cons.append((-a,-b))
    e=np.eye(9)
    eq(e[0],0.3); eq(e[1],0.3)
    eq(e[4],0.0); eq(e[7],0.0); eq(e[5],0.0); eq(e[8],0.0)
    # Im(e^{-i th} G01) = cos th Im G01 - sin th Re G01 = 0 ; coords: e[3] = s Re G01, e[6] = s Im G01
    eq((np.cos(th)*e[6]-np.sin(th)*e[3])/S2,0.0)
    return cons
R0=(np.sqrt(21)-3)/20; M0=(2*np.sqrt(3)-3)/10
V=[R0*np.exp(1j*np.radians(a)) for a in (60,180,300)]
Mp=[M0*np.exp(1j*np.radians(a)) for a in (0,120,240)]
hexpts=[Mp[0],V[0],Mp[1],V[1],Mp[2],V[2]]
def r_hex(th):
    # intersection of ray e^{i th} with hexagon boundary
    d=np.exp(1j*th)
    best=np.inf
    for k in range(6):
        P=hexpts[k]; Q=hexpts[(k+1)%6]
        A=np.array([[d.real,-(Q-P).real],[d.imag,-(Q-P).imag]])
        try:
            t,s=np.linalg.solve(A,[P.real,P.imag])
        except np.linalg.LinAlgError:
            continue
        if t>0 and -1e-12<=s<=1+1e-12: best=min(best,t)
    return best
out=[]
for deg in [0,1,2,3,4,5,6,8,10,15,20,30,40,50,55,58,59,60]:
    th=np.radians(deg)
    D=np.zeros((3,3),complex); D[0,1]=np.exp(1j*th); D[1,0]=np.exp(-1j*th)   # Tr(D G) = 2 Re(e^{-i th} G01)
    st,G,obj=Fq.support(-D,extra=lincons(th))
    r=float((np.exp(-1j*th)*G[0,1]).real)
    rh=r_hex(th)
    out.append({'deg':deg,'r_W':r,'r_hexagon':rh,'excess':r-rh,'status':st,'G12':[float(G[0,1].real),float(G[0,1].imag)]})
    print('arg %4.1f deg  r_W=%.7f  r_hex=%.7f  excess=%+.2e  %s'%(deg,r,rh,r-rh,st),flush=True)
json.dump(out,open('t_face_radial.json','w'),indent=1)
