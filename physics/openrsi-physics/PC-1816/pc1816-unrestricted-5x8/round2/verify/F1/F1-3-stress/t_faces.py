"""Faces of W at min and max G33, with the full 2187-word SDP (independent code)."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[k]='1'
import time, json, numpy as np
from ind import *
Fq = Fourier()
I3=np.eye(3)/3
def E(i,j,ph=1.0):
    M=np.zeros((3,3),complex)
    if i==j: M[i,i]=1
    else: M[i,j]=ph; M[j,i]=np.conj(ph)
    return M
dirs={'G11-G22':np.diag([1,-1,0]).astype(complex),'ReG12':E(0,1),'ImG12':E(0,1,-1j),'ReG13':E(0,2),'ImG13':E(0,2,-1j),'ReG23':E(1,2),'ImG23':E(1,2,-1j)}
# note Tr(E(0,1,-1j) G) = -1j*G10 + 1j*G01 ... use explicit functional values from G instead
def coordvals(G):
    return {'G11-G22':(G[0,0]-G[1,1]).real,'ReG12':G[0,1].real,'ImG12':G[0,1].imag,'ReG13':G[0,2].real,'ImG13':G[0,2].imag,'ReG23':G[1,2].real,'ImG23':G[1,2].imag}
a33=hv(np.diag([0,0,1.0]))
res={'min_face':{},'max_face':{},'max_face_G12_support':{}}
t0=time.time()
# ---- min face
for eps in [1e-3,1e-4,1e-5,1e-6,1e-7,1e-8,1e-9,0.0]:
    row={}
    for nm,D in dirs.items():
        for sg in (1,-1):
            st,G,obj=Fq.support(-sg*D,extra=[(a33,1/3+eps)])
            cv=coordvals(G)[nm]*sg
            row['%s%s'%(nm,'+' if sg>0 else '-')]={'status':st,'value':float(cv),'dist_I3':float(np.linalg.norm(G-I3)),'G33':float(G[2,2].real)}
    mx=max(v['dist_I3'] for v in row.values())
    res['min_face']['%g'%eps]=row
    print('min face eps=%g'%eps,'max dist from I/3 %.3e'%mx,{k:'%.2e'%v['value'] for k,v in row.items()},'%.0fs'%(time.time()-t0),flush=True)
json.dump(res,open('t_faces.json','w'),indent=1)
# ---- max face
for eps in [1e-7,1e-9]:
    row={}
    for nm,D in dirs.items():
        for sg in (1,-1):
            st,G,obj=Fq.support(-sg*D,extra=[(-a33,-(0.4-eps))])
            cv=coordvals(G)[nm]*sg
            row['%s%s'%(nm,'+' if sg>0 else '-')]={'status':st,'value':float(cv),'G12':[float(G[0,1].real),float(G[0,1].imag)],'diag':np.real(np.diag(G)).tolist()}
    res['max_face']['%g'%eps]=row
    print('max face eps=%g'%eps,{k:('%.3e'%v['value'],v['status']) for k,v in row.items()},'%.0fs'%(time.time()-t0),flush=True)
json.dump(res,open('t_faces.json','w'),indent=1)
# ---- G12 support function on the max face (eps=1e-9), 24 directions
for k in range(24):
    th=np.pi*k/12
    D=E(0,1,np.exp(-1j*th))   # Tr(D G) = 2 Re(e^{-i th} ... ) -> use value from G
    st,G,obj=Fq.support(-D,extra=[(-a33,-(0.4-1e-9))])
    val=float((G[0,1]*np.exp(-1j*th)).real)   # support of G12 in direction e^{i th}
    res['max_face_G12_support']['%d'%(15*k)]={'status':st,'h':val,'G12':[float(G[0,1].real),float(G[0,1].imag)],'absG12':float(abs(G[0,1])),'argdeg':float(np.degrees(np.angle(G[0,1]))),'diag':np.real(np.diag(G)).tolist()}
    print('theta %3d'%(15*k),'h=%.6f'%val,'G12=%.6f%+.6fi |G12|=%.6f arg=%.1f'%(G[0,1].real,G[0,1].imag,abs(G[0,1]),np.degrees(np.angle(G[0,1]))),st,flush=True)
json.dump(res,open('t_faces.json','w'),indent=1)
print('done %.0fs'%(time.time()-t0))
