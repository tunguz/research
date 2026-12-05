"""Generate high-precision reference orbits; no numerical result in this module is used as a proof."""
import argparse
from pathlib import Path
import pickle
import numpy as np
import scipy.linalg as la
from connection import Map, find_saddles, connection
from qmap import QMap, cv, vv, eig, fl, length, normalize, cross, coordinates, mp
R=np.array([1,-1])
def correct_half(P,points,f,u,section=None,its=4):
    """Initial point on a saddle eigendirection and terminal point on a symmetry section."""
    points=points.copy()
    n=len(points)-1
    for it in range(its):
        A=np.zeros((2*n+2,2*n+2)); res=np.zeros(2*n+2)
        normal=vv(-u[1],u[0])
        A[0,:2]=fl(normal); res[0]=float(cross(u,points[0]-f))
        for i in range(n):
            p,D=P(points[i],True)
            A[1+2*i:3+2*i,2*i:2*i+2]=fl(D)
            A[1+2*i:3+2*i,2*i+2:2*i+4]=-np.eye(2)
            res[1+2*i:3+2*i]=fl(p-points[i+1])
        if section is None:
            A[-1,-1]=1.; res[-1]=float(points[-1,1])
        else:
            v,grad=section(points[-1]);A[-1,-2:]=fl(grad);res[-1]=float(v)
        err=np.max(np.abs(res))
        if err<1e-33:break
        delta=la.solve(A,-res).reshape(-1,2)
        points+=np.array([cv(x) for x in delta])
    if section is None:points[-1,1]=mp.mpf(0)
    return points

def primary(energy,rotation=1):
    D=Map(float(energy));P=QMap(energy)
    init=find_saddles(D)[1] # C with negative momentum, whose outer branch avoids the central saddle
    arc=connection(D,init)
    mid=arc['mid'];ps=arc['points'][:mid+1]
    f=P.fixed(init)
    lam,u,s=eig(P(f,True)[1])
    if fl(u)@arc['U'][0]<0:u=-u
    extra=max(1,int(np.ceil(np.log(1e-7/1e-21)/np.log(float(lam)))))
    amp=(cv(ps[0])-f)@u
    guess=np.array([f+u*amp*lam**(-j) for j in range(extra,0,-1)]+[cv(x) for x in ps])
    sph=correct_half(P,guess,f,u)
    first=[]
    for i,z in enumerate(sph):
        first.append(u)
        if i+1<len(sph):u=normalize(P(z,True)[1]@u)
    whole=np.concatenate([sph,R*sph[-2::-1]])
    # Use reversibility to transport the two tangent directions across the symmetry section.
    U=list(first)
    for z in whole[len(sph)-1:-1]:U.append(normalize(P(z,True)[1]@U[-1]))
    U=np.array(U);S=R*U[::-1]
    # Rotate by 120 degrees to put the entire connection into the interior of the section.
    if rotation:
        zf=P(f,rot=rotation);zg=P(R*f,rot=rotation)
        a=P.fixed(fl(zf));b=P.fixed(fl(zg))
        arc0=[]
        for z,u,s in zip(whole,U,S):
            p,M=P(z,True,rot=rotation)
            arc0.append((p,normalize(M@u),normalize(M@s)))
    else:
        a=f;b=P.fixed(fl(R*f));arc0=list(zip(whole,U,S))
    print('saddles',fl(a),fl(b),'multiplier',float(lam), flush=True)
    # F R, with F the half return, is a reversor fixing both saddles.
    arc1=[]
    for z,u,s in reversed(arc0):
        p,M=P(z*R,True,halves=1)
        arc1.append((p,normalize(M@(R*s)),normalize(M@(R*u))))
    arcs=[arc0,arc1]
    data=prepare(P,D,[a,b],arcs)
    return data

def prepare(P,D,fixed,arcs):
    def node(z,u,s):
        p,J=P(z,True)
        r,K=P(z*R,True)
        # Calculate quadratic coefficients of the forward and backward maps by differencing
        # the variational equations. They guide width selection only.
        def hessian(v,inv=False):
            fd=D.inverse if inv else D
            step=2e-6
            out=[]
            for w in np.eye(2):
                Jp=fd(v+w*step,True)[1]
                Jm=fd(v-w*step,True)[1]
                out.append((Jp-Jm)/(2*step))
            return np.array(out).transpose(1,2,0)
        zz=fl(z)
        return dict(c=z,u=u,s=s,p=p,J=J,q=R*r,K=(R[:,None]*K)*R,H=hessian(zz),G=hessian(zz,True))
    fixednodes=[]
    for z in fixed:
        lam,u,s=eig(P(z,True)[1])
        fixednodes.append(node(z,u,s))
    arcs=[[node(*t) for t in arc] for arc in arcs]
    for arc in arcs:
        print('points',len(arc),'max matching error',float(max(length(a['p']-b['c']) for a,b in zip(arc,arc[1:]))),flush=True)
    return dict(fixed=fixednodes,arcs=arcs,E=str(P.E))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('energy')
    ap.add_argument('--cache',default='trials')
    ap.add_argument('--rotate',type=int,default=1);ap.add_argument('--out')
    a=ap.parse_args()
    data=primary(a.energy,a.rotate)
    path=Path(a.cache)/('geo'+a.energy+'.pkl')
    if a.out:path=Path(a.out)
    with path.open('wb') as file:pickle.dump(data,file)
    print(path,flush=True)
