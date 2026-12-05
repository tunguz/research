"""Fit parallelograms using opposite corners along the two sides of a manifold crossing."""
import argparse,pickle
from pathlib import Path
import numpy as np
from geometry import mp, QMap, Map, R, fl, coordinates, length, cross, normalize
from diagonal_data import Inverse
from boxes import save

def project(M,z):
    return coordinates(z,*M.T)
def conjugate(J,X,Y):
    return fl(np.array([project(Y,J@v) for v in X.T]).T)
def chords(data,frac=.45,mu=0,bias=0):
    P=QMap(data['E']);inv=Inverse(P);out=[]
    for ia,z in enumerate(data['arcs']):
        mu0=mu[ia] if np.ndim(mu) else mu
        tilt=bias[ia] if np.ndim(bias) else bias
        N=z.shape[2]; items=[]
        exact=frac<0
        if exact:
            v=[]
            for side in range(2):
                mid=N//2
                start=(z[side,0,mid]+z[side,1,mid])/2+(mu0*((-1)**side)+tilt)*(z[side,0,mid]-z[side,1,mid])
                right=[start];left=[start]
                for k in range(mid):left.append(inv(left[-1]))
                for k in range(N-mid-1):right.append(P(right[-1]))
                v.append(left[:0:-1]+right)

        for i,(up,sp,um,sm) in enumerate(z.reshape(4,N,2).transpose(1,0,2)):
            theta=mp.mpf('.5')+mp.mpf(frac)*(mp.mpf(i)/(N-1)-mp.mpf('.5'))
            plus=up+theta*(sp-up);minus=um+theta*(sm-um)
            if exact:plus,minus=v[0][i],v[1][i]
            center=(plus+minus)/2; d=(plus-minus)/2;n=((up-sp)-(um-sm))/2
            M=np.array([d,n]).T
            items.append(dict(c=center,d=d,n=n,M=M,plus=plus,minus=minus,
                              ratio=float(length(n)/length(d))))
        for a,b in zip(items,items[1:]):
            for back in [False,True]:
                src,dst=(b,a) if back else (a,b); F=inv if back else P
                v=[];C=[]
                for s,sign in [('plus',1),('minus',-1)]:
                    q,J=F(src[s],True)
                    v.append(fl(sign*project(dst['M'],q-dst[s])))
                    C.append(conjugate(J,src['M'],dst['M']))
                src['R' if back else 'F']=np.array(C)
                src['dr' if back else 'df']=np.array(v)
        out.append(items)
    return dict(arcs=out,fixed=data['fixed'],refs=data['refs'],phase=data['phase'],E=data['E'])

def choose(data,radius,anchors=.5):
    fixed=data['fixed'];cuts=[];U=[];S=[0.]*len(fixed)
    for j,(arc,ref) in enumerate(zip(data['arcs'],data['refs'])):
        f=fixed[j];g=fixed[(j+1)%len(fixed)];N=len(ref)
        rr=np.repeat(radius,2*len(fixed)) if np.ndim(radius)==0 else radius
        i0=next(i for i in range(N) if length(ref[i]-f['c'])>=rr[2*j])
        i1=next(i for i in reversed(range(N)) if length(ref[i]-g['c'])>=rr[2*j+1])
        lam=abs(float(coordinates(f['J']@f['u'],f['u'],f['s'])[0]))
        U.append(abs(float(coordinates(ref[i0]-f['c'],f['u'],f['s'])[0]))/lam**anchors)
        S[(j+1)%len(fixed)]=abs(float(coordinates(ref[i1]-g['c'],g['u'],g['s'])[1]))/lam**anchors
        cuts.append((i0,i1))
    return cuts,U,S

def bounds(arc,turn=1,scale=.5,pad=.0001,corner=True,monotone=True,extra_curves=None,verbose=False):
    n=len(arc);rat=np.array([p['ratio'] for p in arc])
    # The transverse vector joins neighboring unstable and stable trajectories. Its
    # length grows near both saddles, while on the connection it can be extremely small.
    # The entry side opens during departure and the exit side opens in reverse on arrival.
    im=np.argmin(rat); mn=rat[im]
    Af=scale*np.r_[mn*np.exp((np.arange(im)-im)*.065),rat[im:]]
    Bf=scale*np.r_[rat[:im+1],mn*np.exp(-(np.arange(im+1,n)-im)*.065)]
    A,B=Af.copy(),Bf.copy()
    if corner:
        for i,(a,b) in enumerate(zip(arc,arc[1:])):
            t,h=a['df'].T
            if np.min(h)<=0:return None,('df',i,a['df'])
            A[i+1]=max(A[i+1],max(-t/h)+pad*mn)
            t,h=b['dr'].T
            if np.max(h)>=0:return None,('dr',i,b['dr'])
            B[i]=max(B[i],max(t/h)+pad*mn)
    if monotone:
        for back in (False,True):
            arr=B if back else A
            for i in (range(n-1,0,-1) if back else range(n-1)):
                dest=i-1 if back else i+1
                C=arc[i]['R' if back else 'F']
                if extra_curves is not None:
                    C=np.concatenate([C,extra_curves[int(back)][i]])
                p=arr[i] if back else -arr[i]
                t=C[:,0,0]*p+C[:,0,1];h=C[:,1,0]*p+C[:,1,1]
                L=t/h if back else -t/h
                if np.min(h)<=0:
                    return None,('pole',int(back),i,arr[i],float(h.min()),float(h.max()),mn)
                arr[dest]=max(arr[dest],np.max(L)+pad*max(mn,abs(arr[i])))
    return (A,B),None

def vectors(a,A,B):
    # The defining diagonal is an exact sum of the two vectors. Adding slopes at
    # binary64 precision here can move a critical corner farther than its clearance.
    A=mp.mpf(float(A));B=mp.mpf(float(B))
    return (B*a['d']+a['n'])/(A+B),(A*a['d']-a['n'])/(A+B)

def face_derivatives(arc,AB,D):
    n=len(arc);A,B=AB;rr=[{},{}]
    for back in (False,True):
        for i in (range(1,n) if back else range(n-1)):
            j=i-1 if back else i+1
            a,b=arc[i],arc[j];u,s=vectors(a,A[i],B[i])
            e,v=(s,u) if back else (u,s)
            fd=D.inverse if back else D
            allm=[]
            for sign in [1,-1]:
                for t in [1.,.5,0.,-.5,-1.]:
                    p=fl(a['c']+sign*e+t*v)
                    _,J=fd(p,True)
                    allm.append(conjugate(J,a['M'],b['M']))
            rr[int(back)][i]=np.array(allm)
    return rr

def make(data,radius,scale=.4,pad=.0001,curve_it=1,corner=True,override=None,anchors=.5,monotone=True):
    D=Map(float(data['E']))
    cuts,U,S=choose(data,radius,anchors=anchors)
    fixed=data['fixed'];nodes=[dict(c=f['c'],u=f['u']*wu,s=f['s']*ws) for f,wu,ws in zip(fixed,U,S)]
    links=[]; ablist=[]
    for j,(i0,i1) in enumerate(cuts):
        arc=data['arcs'][j][i0:i1+1]
        extra=None
        if override is None:
            for it in range(1+curve_it):
                ab,why=bounds(arc,scale=scale,pad=pad,corner=corner,monotone=monotone,extra_curves=extra)
                if why:return None,(j,why)
                if it<curve_it:extra=face_derivatives(arc,ab,D)
        else:ab=override[j]
        first=len(nodes)
        for a,A,B in zip(arc,*ab):
            u,s=vectors(a,A,B); nodes.append(dict(c=a['c'],u=u,s=s))
        last=len(nodes)-1;links.extend([(j,first)]+[(k,k+1) for k in range(first,last)]+[(last,(j+1)%len(fixed))])
        ablist.append(ab)
    links.extend((i,i) for i in range(len(fixed)))
    return (nodes,links,cuts,ablist),None

def endpoints(data,nodes,links,ns=3,full=False):
    P=QMap(data['E']);inv=Inverse(P); D=Map(float(data['E']))
    vals=[]
    for i,j in links:
        a,b=nodes[i],nodes[j]
        if not full and i>=len(data['fixed']) and j>=len(data['fixed']):continue
        for back in [False,True]:
            f=inv if back else P;src,dst=(b,a) if back else (a,b)
            e,v=(src['s'],src['u']) if back else (src['u'],src['s'])
            both=[]
            for sign in (1,-1):
                row=[]
                for t in np.linspace(-1,1,ns):
                    p=f(src['c']+sign*e+t*v)
                    ab=coordinates(p-dst['c'],dst['u'],dst['s'])
                    row.append(float(ab[int(back)]))
                both.append(row)
            ori=np.sign(np.mean(both[0])-np.mean(both[1]))
            val=min(min(ori*np.array(both[0])),min(-ori*np.array(both[1])))-1
            vals.append((float(val),i,j,int(back),np.array(both)))
    return sorted(vals,key=lambda x:x[0])

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('energy');ap.add_argument('phase',type=float);ap.add_argument('--r',type=float,nargs='+');ap.add_argument('--scale',type=float,default=.4);ap.add_argument('--pad',type=float,default=.001);ap.add_argument('--curve-it',type=int,default=1);ap.add_argument('--no-corner',action='store_true');ap.add_argument('--no-monotone',action='store_true');ap.add_argument('--anchors',type=float,default=.5);ap.add_argument('--out');ap.add_argument('--test',action='store_true');ap.add_argument('--frac',type=float,default=.45);ap.add_argument('--degree',type=int,default=3);ap.add_argument('--order',type=int,default=23);ap.add_argument('--bits',type=int,default=130);ap.add_argument('--step',default='1/5');ap.add_argument('--segments',type=int,default=1)
    a=ap.parse_args();base=f'trials/dia{a.energy}-{a.phase}';pp=Path(base+f'-{a.frac}-ch.pkl')
    if pp.exists():
        with pp.open('rb') as f:data=pickle.load(f)
    else:
        with open(base+'.pkl','rb') as f:data=chords(pickle.load(f),a.frac)
        with pp.open('wb') as f:pickle.dump(data,f)
    for radius in a.r or np.geomspace(5e-5,2e-8,10):
        out,why=make(data,radius,a.scale,a.pad,a.curve_it,not a.no_corner,anchors=a.anchors,monotone=not a.no_monotone)
        if why:print(radius,why,flush=True);continue
        nodes,links,cuts,ablist=out
        print('radius',radius,'sets',len(nodes),'cuts',cuts,'slope ranges',[(A.min(),A.max(),B.min(),B.max()) for A,B in ablist],flush=True)
        if a.test:
            vs=endpoints(data,nodes,links,3)
            print('endpoint margins',[(x,i,j,b) for x,i,j,b,_ in vs],flush=True)
        if a.out:save(a.out,data,nodes,links,np.ones(len(nodes)),np.ones(len(nodes)),a.bits,a.order,a.degree,a.step,a.segments)
