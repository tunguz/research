"""Find reversible excursions from a section saddle back to itself through a neighboring saddle."""
from geometry import *
from connection import eigs,unit
from scipy.optimize import brentq
from boxes import graph,control
import sys

def invol(P,z,hs=1,jac=False):
    if jac:
        w,A=P(R*z,True,halves=hs)
        return w,A*R
    return P(R*z,halves=hs)

def hom_roots(energy,start=0,hs=1,grid=33,seed=1e-7):
    D=Map(float(energy))
    B=find_saddles(D)[0]; A=D.fixed([-1.4*float(energy),0.])
    f,g=(A,B) if start==0 else (B,A)
    lam,u,_=eigs(D(f,True)[1])
    # Choose the branch approaching the specified second saddle.
    nr=max(20,int(np.log(.05/seed)/np.log(lam))+25)
    def dist(sign):
        z=f+sign*seed*u;d=2
        for i in range(nr):
            z=D(z);d=min(d,np.linalg.norm(z-g))
        return d
    if dist(-1)<dist(1):u=-u
    # g is a fixed point of the reversor. Its local fixed curve is represented by
    # the component having the strongest derivative at g.
    row=np.argmax(np.linalg.norm(invol(D,g,hs,True)[1]-np.eye(2),axis=1))
    def fn(z):
        return invol(D,z,hs)[row]-z[row]
    scans=[]
    amplitudes=np.geomspace(seed,seed*lam,grid)
    nmax=nr+max(40,int(32/np.log(lam)))
    for amp in amplitudes:
        z=f+amp*u; vals=[]
        for n in range(nmax):
            vals.append(fn(z) if np.linalg.norm(z-g)<.035 else None)
            z=D(z)
        scans.append(vals)
    def propagate(amp,n,full=False):
        z=f+amp*u;p=[z]
        for _ in range(n):
            z=D(z);p.append(z)
        return np.array(p) if full else fn(z)
    roots=[]
    for n in range(nmax):
        for i in range(grid-1):
            a,b=scans[i][n],scans[i+1][n]
            if a is None or b is None or a*b>=0:continue
            amp=brentq(propagate,amplitudes[i],amplitudes[i+1],args=(n,),xtol=1e-22)
            ps=propagate(amp,n,True)
            w=ps[-1];v=u
            for z in ps[:-1]:v=unit(D(z,True)[1]@v)
            ang=abs(np.linalg.det([v,unit(invol(D,w,hs,True)[1]@v)]))
            roots.append(dict(n=n,amp=amp,ps=ps,ang=ang,dist=np.linalg.norm(w-g),row=row))
    return D,f,g,u,lam,roots

def approximate_data(D,f,ps,u,hs,seed_long=1e-18):
    lam=eigs(D(f,True)[1])[0]
    extra=int(np.ceil(np.log(np.linalg.norm(ps[0]-f)/seed_long)/np.log(lam)))
    amp=(ps[0]-f)@u
    points=[f+u*amp*lam**(-j) for j in range(extra,0,-1)]+list(ps)
    return make_hom(D,D,f,points,u,hs,approx=True)

def make_hom(P,D,f,points,u,hs,approx=False):
    n=len(points)-1
    orig=points
    us=[u]
    norm=unit if approx else normalize
    for z in orig[:-1]:us.append(norm(P(z,True)[1]@us[-1]))
    out=[(z,v) for z,v in zip(orig,us)]
    mats=[]
    for z in orig[-2::-1]:
        w,J=invol(P,z,hs,True)
        out.append((w,norm(P(out[-1][0],True)[1]@out[-1][1])))
        mats.append(J)
    S=[]
    for k in range(n+1):
        M=invol(P,orig[k],hs,True)[1]
        S.append(norm(np.linalg.solve(M,np.array(out[2*n-k][1])) if approx else coordinates(out[2*n-k][1],*M.T)))
    S.extend(norm(J@v) for J,v in zip(mats,us[-2::-1]))
    arc=[(z,u,s) for (z,u),s in zip(out,S)]
    if approx:
        def node(z,u,s):
            p,J=D(z,True);q,K=D.inverse(z,True)
            def H(fd):
                step=1e-6
                return np.array([(fd(z+step*w,True)[1]-fd(z-step*w,True)[1])/(2*step) for w in np.eye(2)]).transpose(1,2,0)
            return dict(c=z,u=u,s=s,p=p,q=q,J=J,K=K,H=H(D),G=H(D.inverse))
        lam,u,s=eigs(D(f,True)[1])
        fixed=node(f,u,s); fixed['p']=fixed['q']=f
        nodes=[node(*t) for t in arc]
        # Ignore binary64 roundoff in center matching for a preliminary width estimate.
        for a,b in zip(nodes,nodes[1:]):a['p']=b['c'];b['q']=a['c']
        return dict(fixed=[fixed],arcs=[nodes],E=str(D.E))
    return prepare(P,D,[f],[arc])

def hom_high(energy,start,hs,root,base,minimum=1e-21):
    D,f,g,u,lam,roots=base;P=QMap(energy)
    f=P.fixed(f)
    lam,v,_=eig(P(f,True)[1])
    if fl(v)@u<0:v=-v
    branch=int(root)
    r=roots[branch];ps=r['ps'];row=r['row'];n=r['n']
    extra=max(1,int(np.ceil(np.log(1e-7/minimum)/np.log(float(lam)))))
    amp=(cv(ps[0])-f)@v
    guess=np.array([f+v*amp*lam**(-j) for j in range(extra,0,-1)]+[cv(z) for z in ps])
    def section(z):
        w,M=invol(P,z,hs,True)
        return w[row]-z[row],M[row,:]-np.eye(2)[row,:]
    sp=correct_half(P,guess,f,v,section,its=7)
    w=sp[-1]
    print('midpoint',fl(w),'distance',float(length(w-cv(g))),'reversor mismatch',float(length(invol(P,w,hs)-w)),flush=True)
    return make_hom(P,D,f,sp,v,hs)

def fitfast(data,margin=1.012,curve=1.1):
    cache={}
    for dep in 10.**np.arange(-2.,-16.,-.25):
        try:
            z,e,u,s,ends=graph(data,dep)
            r=control(z,e,u,s,margin=margin,curve=curve,lower=1e-32,iterations=400,cache=cache)
        except (ZeroDivisionError,ValueError):continue
        if r is not None:return len(z),dep
    return None

def main():
    ap=argparse.ArgumentParser();ap.add_argument('energy');ap.add_argument('--start',type=int,default=0);ap.add_argument('--hs',type=int,default=1);ap.add_argument('--grid',type=int,default=33);ap.add_argument('--root',type=int);ap.add_argument('--out');ap.add_argument('--test',type=int,default=0);ap.add_argument('--limit',type=int,default=16)
    a=ap.parse_args()
    base=hom_roots(a.energy,a.start,a.hs,a.grid)
    D,f,g,u,lam,roots=base
    print('saddles',f,g,'roots',len(roots),flush=True)
    for i,r in enumerate(roots[:a.limit]):
        kval=''
        if i<a.test:
            data=approximate_data(D,f,r['ps'],u,a.hs)
            kval=fitfast(data)
        print(i,'steps',r['n'],'angle',r['ang'],'distance',r['dist'],'approx fit',kval,flush=True)
    if a.root is not None:
        data=hom_high(a.energy,a.start,a.hs,a.root,base)
        out=a.out or f'trials/hom{a.energy}-{a.start}-{a.hs}-{a.root}.pkl'
        with open(out,'wb') as f:pickle.dump(data,f)
        print(out,flush=True)
if __name__=='__main__':main()
