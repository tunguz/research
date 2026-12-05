"""Evaluate each invariant manifold from deep saddle samples and match its transverse section."""
import argparse,pickle
import numpy as np
from pathlib import Path
from qmap import QMap,mp,coordinates,cross,fl,normalize
from diagonal_data import Inverse
from scatter import geom,endpoints
from price_phase_solver import phases
from diagonal import chords
from variant import raw

def getdatum(g,base,t):
    P=QMap(g['E']);inv=Inverse(P);rr=[];corners=[]
    for j,arc in enumerate(g['arcs']):
        h=1-j;n=len(base['refs'][j]);target=fl(base['refs'][j][n//2]);mid=np.linalg.norm(fl([s['c'] for s in arc])-target,axis=1).argmin()
        start=mid-n//2;ref=[s['c'] for s in arc[start:start+n]];rr.append(np.array(ref))
        axis=normalize(arc[mid]['p']-arc[mid]['q']);charts=[]
        for end in [0,1]:
            i=(j+end)%2;f=g['fixed'][i];lam=coordinates(f['J']@f['u'],f['u'],f['s'])[0];sg=1-2*end
            inds=range(mid) if not end else reversed(range(mid,len(arc)))
            q=next(k for k in inds if np.linalg.norm(fl(arc[k]['c']-f['c']))>.00010)
            kk=[0]+[lam**(sg*k) for k in range(-6,7)]
            pts=[f['c']]+[arc[q+k]['c'] for k in range(-6,7)]
            wt=[1/mp.fprod(x-y for y in kk if y!=x) for x in kk]
            def at(tt,kk=kk,w=wt,pts=pts,q=q,sg=sg,lam=lam,end=end):
                v=lam**(sg*tt);b=[a/(v-y) for a,y in zip(w,kk)]
                s=sum(a*p for a,p in zip(b,pts))/sum(b)
                deriv=sum(a*(s-p)/(v-y) for a,p,y in zip(b,pts,kk))/sum(b)*v*sg*mp.log(lam)
                if end:
                    z,J=P(s*[1,-1],True,halves=2*abs(mid-q));return z*[1,-1],(J@(deriv*[1,-1]))*[1,-1]
                z,J=P(s,True,halves=2*abs(mid-q));return z,J@deriv
            charts.append(at)
        ss=[]
        for phase in t[j]:
            phase=mp.mpf(float(phase));u,_=charts[0](phase);a=phase
            for _ in range(5):
                s,v=charts[1](a);dl=(axis@(s-u))/(axis@v);a-=dl
                if abs(dl)<mp.mpf('1e-30'):break
            print('arc',j,'phase',float(phase),'gap',fl(u-s),'projection',float(axis@(u-s)),flush=True)
            def both(z):
                left=[z];right=[];w=z
                for _ in range(n//2):left.append(inv(left[-1]))
                for _ in range(n-n//2-1):w=P(w);right.append(w)
                return left[::-1]+right
            ss.append([both(u),both(s)])
        corners.append(np.array(ss))
    return dict(E=g['E'],fixed=g['fixed'],arcs=corners,refs=rr,phase=.20)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('geo');p.add_argument('datum');p.add_argument('out');p.add_argument('--weights',nargs=4,type=float);p.add_argument('--power',type=float,default=2.);p.add_argument('--known');p.add_argument('--phases',nargs=4,type=float);a=p.parse_args()
    g,base=[pickle.load(open(f,'rb')) for f in [a.geo,a.datum]];M=geom(base)
    if a.phases:t=np.array(a.phases).reshape(2,2)
    else:
        # Reuse a measured baseline at this energy when one is available.
        if a.known:M=geom(pickle.load(open(a.known,'rb')))
        elif g['E']!=base['E']:M=geom(getdatum(g,base,np.array([[.18,-.22],[.22,-.18]])))
        t=phases(M,geom(base)[3],np.asarray(a.weights).reshape(2,2),a.power)
    d=getdatum(g,base,t);print('actual phases',geom(d)[3],flush=True);pickle.dump(d,open(a.out+'-datum.pkl','wb'))
    l,C,A,ph,_=geom(d);lo,hi,ds,_=endpoints(l,C,A,ph,[101,98],0);coef=(lo+hi)/(2*ds)+.5
    data=chords(d,-1,(coef[:,0]-coef[:,1])/2,coef.mean(axis=1));pickle.dump(data,open(a.out+'-ch.pkl','wb'));print('available',hi-lo,flush=True)
