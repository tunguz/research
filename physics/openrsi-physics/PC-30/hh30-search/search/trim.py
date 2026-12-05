from pivot import *
from itertools import product

def mat(n):
    return np.array([fl(n[k]) for k in ['c','u','s']])
def separated(a,b):
    v=np.concatenate([a[1:],b[1:]])
    n=v[:,::-1]*[-1,1]
    return np.any(abs(n@(a[0]-b[0]))>np.sum(abs(n@v.T),axis=1))
def boxgap(a,b):
    v=np.concatenate([a[1:],b[1:]])
    n=v[:,::-1]*[-1,1]
    return np.max(abs(n@(a[0]-b[0]))/np.sum(abs(n@v.T),axis=1))-1
def eval_rectangle(M,cf,lf,ci,li):
    # Covers from saddle to first and from last to saddle, using the Jacobian near the fixed point.
    # M rows are center, u and s; l and c arrays in physical coordinates centered on saddle.
    T=M[1:].T;Ti=np.linalg.inv(T)
    J=eval_rectangle.J;K=eval_rectangle.K
    def on(center,a,b):
        return abs(a)-abs(b)-abs(center)-1
    af,bf=np.linalg.inv(lf.T)
    al,bl=np.linalg.inv(li.T)
    ae,be=Ti
    return min(on(af@(-cf),af@J@T[:,0],af@J@T[:,1]),
               on(be@K@cf,be@K@lf[1],be@K@lf[0]),
               on(ae@J@ci,ae@J@li[0],ae@J@li[1]),
               on(bl@(-ci),bl@K@T[:,1],bl@K@T[:,0]))
def candidates(f,after,before,count=14,minmar=.0002,checks=3):
    # after and before run away from the saddle. Try every discrete choice of cutoff
    # and continuous box sizes in a 2D linear program.
    from scipy.optimize import linprog
    z=mat(f);Z=z[1:].T;V=np.linalg.inv(Z)
    J=fl(f['J']);K=fl(f['K'])
    fit=[]
    for ia in range(min(count,len(after))):
        A=after[ia]
        xa=A[0]-z[0]; av=np.linalg.inv(A[1:].T)[0]
        for ib in range(min(count,len(before))):
            B=before[ib];xb=B[0]-z[0];bv=np.linalg.inv(B[1:].T)[1]
            overlap=any(not separated(x,y) for x in after[ia:ia+checks+1] for y in before[ib:ib+checks+1])
            if overlap:continue
            wu=abs(V[0]@xa);ws=abs(V[1]@xb)
            if wu*ws==0:continue
            # wu*x, ws*y. Maximize the margin subject to exit and entry conditions.
            upperu=abs(V[0]@J@B[1])-abs(V[0]@J@B[2])-abs(V[0]@J@xb)
            uppers=abs(V[1]@K@A[2])-abs(V[1]@K@A[1])-abs(V[1]@K@xa)
            # Sign-free bounds lose little here: the map of the saddle neighborhood is linear to leading order.
            if upperu<=0 or uppers<=0:continue
            a11=abs(av@J@Z[:,0])*wu;a12=abs(av@J@Z[:,1])*ws;c1=1+abs(av@xa)
            a21=abs(bv@K@Z[:,0])*wu;a22=abs(bv@K@Z[:,1])*ws;c2=1+abs(bv@xb)
            # Check several sizes since some successful covering widths can intersect neighboring h-sets.
            for x in np.linspace(.69,.99,9):
                for y in np.linspace(.69,.99,9):
                    U=wu*x;S=ws*y
                    mar=min((a11*x-a12*y)/c1-1,(a22*y-a21*x)/c2-1,upperu/U-1,uppers/S-1)
                    if mar<minmar:continue
                    N=np.array([z[0],U*Z[:,0],S*Z[:,1]])
                    ds=min(boxgap(N,k) for k in list(after[ia:ia+checks])+list(before[ib:ib+checks]))
                    if ds<minmar:continue
                    fit.append((ia+ib, min(mar,ds),ia,ib,U,S))
    return sorted(fit,reverse=True)

def trim(data,out,max_cut=14,minmar=.0001):
    nodes,edges,cuts,AB=out;nf=len(cuts);start=nf;arcs=[]
    for i0,i1 in cuts:
        arcs.append(nodes[start:start+i1-i0+1]);start+=i1-i0+1
    num=[[mat(x) for x in arc] for arc in arcs]
    sols=[]
    for j,f in enumerate(data['fixed']):
        sol=candidates(f,num[j],num[(j-1)%nf][::-1],max_cut,minmar)
        if not sol:
            print('no valid local splice at saddle',j,flush=True)
            return None
        sols.append(sol[0]);print('splice',j,sol[0][:4],flush=True)
    fixed=[dict(c=f['c'],u=f['u']*row[4],s=f['s']*row[5]) for f,row in zip(data['fixed'],sols)]
    zs=list(fixed);es=[]
    for j,arc in enumerate(arcs):
        p=sols[j][2];q=sols[(j+1)%nf][3];first=len(zs)
        zs.extend(arc[p:len(arc)-q])
        last=len(zs)-1;es.extend([(j,first)]+[(k,k+1) for k in range(first,last)]+[(last,(j+1)%nf)])
    es.extend((i,i) for i in range(nf))
    return zs,es

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('energy');ap.add_argument('phase',type=float);ap.add_argument('--base-r',type=float,required=True);ap.add_argument('--scale',type=float,default=1);ap.add_argument('--pad',type=float,default=.004);ap.add_argument('--iter',type=int,default=2);ap.add_argument('--strict',type=float,default=.12);ap.add_argument('--max-cut',type=int,default=14);ap.add_argument('--save-pre');ap.add_argument('--load-pre');ap.add_argument('--out',required=True);ap.add_argument('--bits',type=int,default=130);ap.add_argument('--degree',type=int,default=3);ap.add_argument('--order',type=int,default=22);ap.add_argument('--step',default='1/5');ap.add_argument('--segments',type=int,default=2)
    a=ap.parse_args()
    with open(f'trials/dia{a.energy}-{a.phase}--1-ch.pkl','rb') as f:data=pickle.load(f)
    if a.load_pre:
        with open(a.load_pre,'rb') as f:out=pickle.load(f)
    else:
        out,why=fit_pivot(data,a.base_r,a.scale,a.pad,a.iter)
        if why:raise ValueError(why)
        strictify(data,out,a.strict)
        if a.save_pre:
            with open(a.save_pre,'wb') as f:pickle.dump(out,f)
    z=trim(data,out,a.max_cut)
    if z:
        nodes,links=z
        print('nodes',len(nodes),flush=True)
        save(a.out,data,nodes,links,np.ones(len(nodes)),np.ones(len(nodes)),a.bits,a.order,a.degree,a.step,a.segments)
