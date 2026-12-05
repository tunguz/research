"""Use asymptotic saddle coordinates to screen complete one-circuit windows."""
import argparse
import pickle
from pathlib import Path

import numpy as np
from scipy.optimize import differential_evolution
from chart import chart
from qmap import coordinates, cross, fl


def geom(datum, radius=2.e-5):
    fixed=datum['fixed']
    charts=[chart(f) for f in fixed]
    lam=charts[0].lam
    def xy(j,z):
        return charts[j].inverse(fl(coordinates(z-fixed[j]['c'],fixed[j]['u'],fixed[j]['s'])))
    area=np.array([abs(float(cross(f['u'],f['s']))) for f in fixed])
    points=[]
    for j,(ref,z) in enumerate(zip(datum['refs'],datum['arcs'])):
        m=len(ref)//2;h=(j+1)%2
        p=next(i for i in range(m) if np.linalg.norm(fl(ref[i]-fixed[j]['c']))>radius)
        q=next(i for i in reversed(range(m,len(ref))) if np.linalg.norm(fl(ref[i]-fixed[h]['c']))>radius)
        x0=xy(j,ref[p])[0];y0=xy(h,ref[q])[1]
        X=x0*lam**(m-p);Y=y0*lam**(q-m)
        xs=np.array([xy(j,z[s,0,p])[0] for s in range(2)])
        ys=np.array([xy(h,z[s,1,q])[1] for s in range(2)])
        # Project the displacement through the local chart before converting to binary64.
        # At these reference sections the main trajectory and the gap have very different scales.
        def gap(fidx,idx,s):
            g=fl(coordinates(z[s,0,idx]-z[s,1,idx],fixed[fidx]['u'],fixed[fidx]['s']))
            return np.linalg.solve(charts[fidx].jac(xy(fidx,z[s,1,idx])),g)
        w0=np.array([gap(j,p,s)[1]*xs[s]*area[j] for s in range(2)])
        w1=np.array([gap(h,q,s)[0]*ys[s]*area[h] for s in range(2)])
        points.append(dict(x=X,y=Y,ph=np.log(xs/x0)/np.log(lam),end=-np.log(ys/y0)/np.log(lam),
                           d0=w0,d1=w1,p=p,q=q,m=m))
    C=[];amp=[];ph=[];err=[]
    for j in range(2):
        a=points[j];g=points[1-j]
        s=np.sign(a['x']*g['y']);s1=np.sign(a['y']*g['x'])
        C.append(abs(a['x']*g['y'])*area[j])
        v=a['d0']*s;w=a['d1']*s1
        # The unstable manifold defines zero incoming action for this arc.
        amp.append(np.mean((v+w)/2/np.sin(2*np.pi*a['ph'])))
        ph.append(a['ph'])
        err.append(np.column_stack([a['ph'],a['end'],v,w]))
    return lam,np.array(C),np.array(amp),np.array(ph),err


def endpoints(lam,constants,amplitudes,ph,n,branch):
    """Corner actions admissible on both ends of each of the two global arcs."""
    amp=np.mean(abs(amplitudes));a=amplitudes/amp
    q=constants[:,None]/amp*np.exp(np.log(lam)*(-np.array(n)[:,None]+ph-ph[::-1]))
    qlo=q.copy();qlo[branch]/=lam
    # Incoming unstable coordinate has to reach past the outgoing exit faces at each saddle.
    ds=a[:,None]*np.sin(2*np.pi*ph)
    lo=np.column_stack([q[::-1,0]-ds[:,0],q[:,1]])
    hi=np.column_stack([qlo[:,0],qlo[::-1,1]-ds[:,1]])
    return lo,hi,ds,q


def scan(model,total,branch=0,samples=4096,seed=129,spread=4,flip=False):
    lam,c,a,_,_=model;v=np.random.default_rng(seed)
    # The plus and minus corners occur on opposite sides of a primary crossing.
    # Bound the total phase span so that consecutive h-sets can be disjoint.
    off=(np.pi*(np.sign(a)<0))/(2*np.pi)
    widths=v.uniform(.06,.36,(samples,2))
    mids=v.uniform(-.18,.18,(samples,2))+off
    ph=np.stack((mids+widths,mids-widths),axis=2)
    best=[]
    nc=int(round((total+np.log(c[0]/c[1])/np.log(lam))/2))
    for n0 in range(nc-spread,nc+spread+1):
        n=(n0,total-n0)
        for b in ([branch] if branch in (0,1) else [0,1]):
            # Vectorized version of the corner test.
            ds=(a/np.mean(abs(a)))[None,:,None]*np.sin(2*np.pi*ph)
            q=(c/np.mean(abs(a)))[None,:,None]*np.exp(np.log(lam)*(-np.array(n)[None,:,None]+ph-ph[:,::-1]))
            qlo=q.copy();qlo[:,b]/=lam
            gap=np.minimum(qlo[:,:,0]-q[:,::-1,0]+ds[:,:,0],qlo[:,::-1,1]-ds[:,:,1]-q[:,:,1])
            val=gap.min(axis=1)
            top=np.argmax(val)
            best.append((val[top],b,n,ph[top].copy()))
    return sorted(best,key=lambda x:-x[0])


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('datum');ap.add_argument('--total',type=int,nargs='+');ap.add_argument('--branch',type=int,default=-1);ap.add_argument('--radius',type=float,default=2e-5);ap.add_argument('--samples',type=int,default=6000)
    args=ap.parse_args()
    with open(args.datum,'rb') as f:datum=pickle.load(f)
    res=geom(datum,args.radius)
    print('lambda',res[0],'flight constants',res[1],'splitting amplitudes',res[2])
    for ar in res[-1]:print(ar)
    for n in args.total or []:
        sc=scan(res,n,args.branch,args.samples)[0];mar,b,ns,ph=sc
        print('short cycle',n,'margin',mar,'saddle',b,'lengths',ns,'phases',ph.ravel())
        print('actions',endpoints(*res[:3],ph,ns,b)[:2])
