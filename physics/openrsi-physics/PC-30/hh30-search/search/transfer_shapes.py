"""Transfer physical face angles into the new chord frame and retain the new end shapes."""
import argparse,pickle,warnings
import numpy as np
from scipy.optimize import OptimizeWarning
from variant import raw
from transport_cost import Prices,restore,solve
p=argparse.ArgumentParser()
for k in ['oldgeom','olddatum','oldpre','geom','datum','out']:p.add_argument(k)
p.add_argument('--weights',type=float,nargs=4,required=True);p.add_argument('--steps',type=int,default=100)
a=p.parse_args();warnings.filterwarnings('ignore',category=OptimizeWarning)
go,do,po,g,d=[pickle.load(open(f,'rb')) for f in [a.oldgeom,a.olddatum,a.oldpre,a.geom,a.datum]]
pre=raw(g,np.array([[1.15,2.4,-5],[7.2379,1.6893,3]]))
for j in [0,1]:
    old=Prices(go,do,po,j,24,256);C=Prices(g,d,pre,j,24,256)
    rad=C.ids-C.m;assert (rad+old.m>=0).all()
    w=np.clip((23-abs(rad))/5,0,1)[:,None];base=C.base[C.ids]
    candidate=base+w*(old.base[rad+old.m]-base)
    vv=restore(C,candidate.ravel().copy())
    if C.constraints(vv).min()<-1e-7:
        print('using newly fitted end directions across whole arc',j,flush=True)
        vv=base.ravel()
    C.base[C.ids]=vv.reshape(-1,2)
    v=solve(C,np.array(a.weights[2*j:2*j+2]),a.steps,.002)
    C.assign(v,pre,j)
    print('transferred actual margin',j,C.constraints(v).min(),flush=True)
pickle.dump(pre,open(a.out,'wb'))
