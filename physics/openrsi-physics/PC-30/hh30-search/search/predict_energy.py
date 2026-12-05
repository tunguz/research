"""Interpolate the primary-orbit shooting guesses in energy and recompute the four nearby trajectories."""
import argparse,pickle
from pathlib import Path
import numpy as np
from qmap import mp,QMap,eig,fl
from scatter import geom,endpoints
from shoot_phases import getdatum
from price_phase_solver import phases
from diagonal import chords

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('energy');p.add_argument('stem');p.add_argument('--weights',type=float,nargs=4,required=True);p.add_argument('--power',type=float,default=2.5);p.add_argument('--fast',action='store_true');a=p.parse_args()
    pp=mp.mpf(a.energy);anchors=['.0460527','.0460528','.0460529','.046053'];xs=[mp.mpf(x) for x in anchors]
    w=[mp.fprod((pp-xx)/(x-xx) for xx in xs if xx!=x) for x in xs];G=[pickle.load(open('trials/geo'+z+'.pkl','rb')) for z in anchors]
    def node(ns):
        ans={}
        for k in ['c','u','s','p','J','q','K','H','G']:
            ww=w if ns[0][k].dtype==object else list(map(float,w))
            ans[k]=sum(b*z[k] for b,z in zip(ww,ns))
        return ans
    g=dict(E=str(pp),fixed=[node(q) for q in zip(*[z['fixed'] for z in G])],arcs=[[node(q) for q in zip(*[z['arcs'][j] for z in G])] for j in [0,1]])
    P=QMap(pp)
    for f in g['fixed']:
        c=P.fixed(f['c']);_,J=P(c,True);lam,u,s=eig(J);f['u']=u*mp.sign(u@f['u']);f['s']=s*mp.sign(s@f['s']);f['c']=c;f['J']=J
    old=pickle.load(open('trials/short0528-datum.pkl','rb'));orig=geom(old)
    # Calibrate the splitting amplitude near the current energy before choosing phases.
    if a.fast:
        low=geom(pickle.load(open('trials/dia0527.pkl','rb')));t=float((pp-xs[0])/(xs[1]-xs[0]))
        M=tuple((1-t)*low[i]+t*orig[i] for i in range(3))+orig[3:]
    else:
        cal=getdatum(g,old,np.array([[.18,-.22],[.22,-.18]]));M=geom(cal)
    ph=phases(M,orig[3],np.array(a.weights).reshape(2,2),a.power);d=getdatum(g,old,ph)
    l,K,A,t,_=geom(d);lo,hi,ds,_=endpoints(l,K,A,t,np.array([101,98]),0);coef=(lo+hi)/(2*ds)+.5
    ch=chords(d,-1,(coef[:,0]-coef[:,1])/2,coef.mean(axis=1))
    print('action capacity',hi-lo,flush=True)
    for suffix,root in [('-ch.pkl',ch),('-datum.pkl',d)]:pickle.dump(root,open(a.stem+suffix,'wb'))
