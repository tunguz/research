"""Local covering LP in two transported linear forms at each intermediate step."""
import numpy as np
from scipy.optimize import linprog

def window_lp(G,F,lam,k,opt,m,switch,mode=0,adaptive=False,angles=(.5,.5),search_limit=24,tolerance=1.e-6,end_weight=1.):
    X=F[0,0]/lam**k; Y=G[0,1]
    if min(X,Y)<=0 or k<=1:return
    def scale(t):return np.array([X*lam**t,Y*lam**(-t)])
    times=list(range(1,k))+([m+.5] if opt else [])
    n=len(times);dim=4*n+2;C=np.eye(dim)[-2];sl=dim-1
    known={0:G/scale(0),k:F/scale(k)}
    af=np.linalg.inv(known[k][1:].T)[0,:];bg=np.linalg.inv(known[0][1:].T)[1,:]
    if af[0]<0:af=-af
    if bg[1]<0:bg=-bg
    af=af/np.linalg.norm(af);bg=bg/np.linalg.norm(bg)
    if mode==2:af=np.array([1.,0.])
    if mode==3:bg=np.array([0.,1.])
    rect={};cons=[];face_weight=1.
    def add(v):
        q=-v/max(1.,np.max(abs(v)));q[sl]=face_weight;cons.append(q)
    for t,Q in known.items():
        rect[t]=(Q[0],Q[1:].T,[-C,C,-C,C])
    for i,t in enumerate(times):
        # Before branching the two possible target exit forms differ by a diagonal
        # stretch. After branching the two source entry forms differ by its inverse.
        blend=.5 if mode==1 and opt else 0.
        a=af*([lam**blend,lam**-blend] if t<=m else [1.,1.])
        b=bg*([lam**-blend,lam**blend] if t>=m+1 else [1.,1.])
        if adaptive and opt:
            # In the scaled frame the extra node has a half-step of stretching
            # on either side. The main branch can share the two transported directions.
            aa=angles[0] if t<=m else (.5 if t==m+.5 else 0.)
            bb=angles[1] if t>=m+1 else (.5 if t==m+.5 else 0.)
            a=af*np.array([lam**aa,lam**(-aa)])
            b=bg*np.array([lam**(-bb),lam**bb])
        L=np.array([a,b])
        if abs(np.linalg.det(L))<1e-7:return
        E=np.eye(dim)[4*i:4*i+4]
        rect[t]=(np.ones(2),np.linalg.inv(L),E)
        add(E[1]-E[0]);add(E[3]-E[2])
    edges=[(i,i+1) for i in range(k)]
    if opt:edges += [(m,m+.5),(m+.5,m+1)]
    for i,j in edges:
        face_weight=end_weight if j==k else 1.
        ci,Vi,bi=rect[i];cj,Vj,bj=rect[j]
        p=lam**(1+i-j);M=np.array([p,1/p])
        for inv in [0,1]:
            if inv==0:
                co=np.linalg.inv(Vj)[0];v=(co*M)@Vi;off=co@(M*ci-cj)
                for end in [0,1]:
                    sg=(2*end-1)*np.sign(v[0]);bound=bj[int(sg>0)]
                    for z in range(2,4):add(sg*(off*C+v[0]*bi[end]+v[1]*bi[z]-bound))
            else:
                co=np.linalg.inv(Vi)[1];v=(co/M)@Vj;off=co@(cj/M-ci)
                for end in [0,1]:
                    sg=(2*end-1)*np.sign(v[1]);bound=bi[2+int(sg>0)]
                    for z in range(2):add(sg*(off*C+v[1]*bj[2+end]+v[0]*bj[z]-bound))
    face_weight=1.
    def ex(t,axis,high):
        c,V,b=rect[t];r=(axis*scale(t))@V
        return (axis@(scale(t)*c))*C+r[0]*b[int((r[0]>0)==high)]+r[1]*b[2+int((r[1]>0)==high)]
    def dis(i,j,axis):
        v=np.array([1.,0.]) if axis==0 else np.array([0.,-1.])
        return (ex(j,v,False)-ex(i,v,True))/max(scale(i)[axis],scale(j)[axis])
    order=sorted(rect)
    obj=np.zeros(dim);obj[sl]=-1
    lim=[(-6.,6.)]*(4*n)+[(1,1),(0,.12)]
    if adaptive:
        # Closed parallelograms with fixed axes admit a finite choice of separating
        # projections. Search those actual face normals only when a pair overlaps.
        solved=0
        pairs=[(i,j) for pos,i in enumerate(order) for j in order[pos+1:]]
        axes={}
        def candidates(i,j):
            if (i,j) in axes:return axes[i,j]
            forms=[]
            wt=scale((i+j)/2)
            for t in (i,j):
                V=rect[t][1]
                for row in np.linalg.inv(V):
                    nr=row/scale(t)
                    nr=nr/np.linalg.norm(nr*wt)
                    for sign in (1,-1):
                        v=sign*nr
                        eq=ex(j,v,False)-ex(i,v,True)
                        forms.append(eq)
            axes[i,j]=np.array(forms)
            return axes[i,j]
        def separate(conds,remaining):
            nonlocal solved
            solved+=1
            if solved>search_limit:return
            sol=linprog(obj,A_ub=conds,b_ub=np.zeros(len(conds)),bounds=lim,method='highs',options={'threads':1})
            if not sol.success or sol.x[sl]<tolerance:return
            bad=None
            for i,j in remaining:
                # Only overlapping axis-aligned bounding boxes need face normals.
                if max(dis(i,j,0)@sol.x,dis(i,j,1)@sol.x)>20*tolerance:continue
                av=candidates(i,j);vv=av@sol.x
                if vv.max()>20*tolerance:continue
                if bad is None or vv.max()<bad[0]:bad=(vv.max(),i,j,av,vv)
            if bad is None:return sol
            _,i,j,av,vv=bad
            rest=[pair for pair in remaining if pair!=(i,j)]
            seen=[]
            for ix in np.argsort(-vv):
                row=-av[ix]/max(1.,np.max(abs(av[ix])));row[sl]=1
                if any(np.max(abs(row-v))<1e-7 for v in seen):continue
                seen.append(row)
                cand=separate(conds+[row],rest)
                if cand is not None:return cand
                if solved>=search_limit:return
        sol=separate(cons,pairs)
        if sol is None:return
        z=sol.x
    else:
        for i,j in zip(order,order[1:]):add(dis(i,j,int((i+j)/2<switch)))
        for _ in range(5):
            sol=linprog(obj,A_ub=cons,b_ub=np.zeros(len(cons)),bounds=lim,method='highs',options={'threads':1})
            if not sol.success or sol.x[sl]<.5*tolerance:return
            z=sol.x
            bad=[]
            for pos,i in enumerate(order):
                for j in order[pos+2:]:
                    a,b=dis(i,j,0),dis(i,j,1);ga,gb=a@z,b@z
                    if max(ga,gb)<.2*tolerance:bad.append(a if ga>gb else b)
            if not bad:break
            for a in bad:add(a)
    out={}
    for t in times:
        c,V,r=rect[t];x,X1,y,Y1=[v@z for v in r]
        out[t]=np.array([c+V@[(x+X1)/2,(y+Y1)/2],V[:,0]*(X1-x)/2,V[:,1]*(Y1-y)/2])*scale(t)
    return out,edges,z[sl]
