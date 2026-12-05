from diagonal import *

def relations(arc,AB,D):
    return face_derivatives(arc,AB,D)
def pivot_bounds(arc,scale=.7,pad=.003,extra=None,middle=None,signed=True):
    n=len(arc);ratio=np.array([z['ratio'] for z in arc])
    im=np.argmin(ratio) if middle is None else middle
    # Large outgoing and incoming transverse widths are allowed locally by steering
    # the slopes of their sides independently from the middle of the connection.
    if np.ndim(scale):
        sa,sb,shift=scale
        im=max(1,min(n-2,im+int(shift)))
    else:sa=sb=scale
    mn=ratio[im];idx=np.arange(n)
    A=sa*np.where(idx<=im,mn,ratio)
    B=sb*np.where(idx>=im,mn,ratio)
    for back in (False,True):
        arr,tag,sn=(B,'R',-1) if back else (A,'F',1)
        for rev in (False,True):
            step=-1 if back!=rev else 1
            for k in range(im,n-1 if step==1 else 0,step):
                l=k+step
                i,j=(l,k) if rev else (k,l)
                M=arc[i][tag]
                if extra is not None:
                    M=np.concatenate([M,extra[int(back)][i]])
                if not rev:
                    # Source vector is n - sign*A*d where sign is reversed for b.
                    q=-sn*arr[k]
                    t=M[:,0,0]*q+M[:,0,1];h=M[:,1,0]*q+M[:,1,1]
                    off=sn*t; mul=h
                else:
                    t=M[:,0,0]+sn*arr[k]*M[:,1,0]
                    h=M[:,0,1]+sn*arr[k]*M[:,1,1]
                    off=sn*h;mul=-t
                # Enforce off+mul*new>0 at all sampled edge points.
                scale0=max(abs(arr[k]),mn*.03)
                eps=pad*scale0
                pos=mul>0; neg=mul<0;vv=-off/mul
                lo=vv[pos].max()+eps if np.any(pos) else -np.inf
                hi=vv[neg].min()-eps if np.any(neg) else np.inf
                if hi<=lo:return None,('incompatible',back,rev,k,lo,hi,mn)
                arr[l]=np.clip(arr[l],lo,hi)
                if abs(arr[l])>1e9:return None,('large',back,rev,k)
    if np.min(A+B)<=0:return None,('thickness',np.argmin(A+B),np.min(A+B))
    return (A,B),None

def fit_pivot(data,radius,scale=1,pad=.005,iters=2,anchors=.5,diagnostic=False):
    D=Map(float(data['E']))
    cuts,U,S=choose(data,radius,anchors)
    nodes=[dict(c=f['c'],u=wu*f['u'],s=ws*f['s']) for f,wu,ws in zip(data['fixed'],U,S)]
    n=len(nodes);links=[];AB=[]
    for j,(i0,i1) in enumerate(cuts):
        arc=data['arcs'][j][i0:i1+1];extra=None
        for it in range(iters+1):
            ab,why=pivot_bounds(arc,scale,pad,extra)
            if why:return None,(j,it,why)
            if it<iters:extra=relations(arc,ab,D)
        A,B=ab;start=len(nodes)
        for a,alpha,beta in zip(arc,A,B):
            u,s=vectors(a,alpha,beta);nodes.append(dict(c=a['c'],u=u,s=s))
        end=len(nodes)-1
        links.extend([(j,start)]+[(k,k+1) for k in range(start,end)]+[(end,(j+1)%n)])
        AB.append(ab)
    links.extend((i,i) for i in range(n))
    return (nodes,links,cuts,AB),None

def strictify(data,out,amount=.15,which=None,weighted=False):
    nodes,links,cuts,allAB=out
    P=QMap(data['E']);inv=Inverse(P)
    start=len(data['fixed'])
    for j,(i0,i1) in enumerate(cuts):
        arc=data['arcs'][j][i0:i1+1];A,B=allAB[j];n=len(arc)
        if which is not None and j not in which:start+=n;continue
        mid=np.argmin([p['ratio'] for p in arc])
        if weighted:
            mass=np.array([float(length(a['d']))**2/float(length(a['n'])) for a in arc])
            mass=mass/mass.sum()*.94+.06/n
        else:mass=np.full(n,1/n)
        for sign,corner in [(1,'plus'),(-1,'minus')]:
            corrected=[None]*n;corrected[mid]=arc[mid][corner]
            for dr in [-1,1]:
                for k in range(mid,0 if dr==-1 else n-1,dr):
                    l=k+dr;i,q=(k,l) if dr==1 else (l,k)
                    # At the target the infinitesimal displacement must increase
                    # a and its pullback through the map must decrease b.
                    bq=arc[q];Jinv=arc[q]['R'][0 if sign==1 else 1]
                    lb=np.array([1.,-B[i]])@Jinv
                    low=-A[q]
                    high=-lb[1]/lb[0]
                    # Limit the longitudinal perturbation in parts of the path
                    # where only one side of a very wide corner cone is needed.
                    if lb[0]>0 and high>low:
                        tau=(low+min(B[q],high))/2 if weighted else (low+high)/2
                    else:
                        if lb[0]<0:tau=max(high,low)+.05*(A[q]+B[q])
                        else:raise ValueError(('corner cone empty',j,k,dr,low,high))
                    h=amount*mass[q]/max(1.,abs(tau)*2)
                    disp=(bq['n']+tau*bq['d'])*(sign*h)
                    if dr==1:corrected[l]=P(corrected[k])-disp
                    else:corrected[l]=inv(corrected[k]+disp)
            if sign==1:plus=corrected
            else:minus=corrected
        for i,(a,p,m) in enumerate(zip(arc,plus,minus)):
            c=(p+m)/2;d=(p-m)/2
            u,s=vectors(dict(d=d,n=a['n']),A[i],B[i])
            nodes[start+i]=dict(c=c,u=u,s=s)
        start+=n
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('energy');ap.add_argument('phase',type=float);ap.add_argument('--r',type=float,nargs='+',required=True);ap.add_argument('--scale',type=float,default=1);ap.add_argument('--pad',type=float,default=.004);ap.add_argument('--iter',type=int,default=2);ap.add_argument('--anchors',type=float,default=.5);ap.add_argument('--test',action='store_true');ap.add_argument('--full',action='store_true');ap.add_argument('--strict',type=float,default=0);ap.add_argument('--out');ap.add_argument('--frac',type=float,default=-1);ap.add_argument('--bits',type=int,default=130);ap.add_argument('--degree',type=int,default=3);ap.add_argument('--order',type=int,default=22);ap.add_argument('--step',default='1/5');ap.add_argument('--segments',type=int,default=2)
    args=ap.parse_args();base=f'trials/dia{args.energy}-{args.phase}';pp=Path(base+f'-{args.frac}-ch.pkl')
    if pp.exists():
        with pp.open('rb') as f:data=pickle.load(f)
    else:
        with open(base+'.pkl','rb') as f:data=chords(pickle.load(f),args.frac)
        with pp.open('wb') as f:pickle.dump(data,f)
    for radius in args.r:
        out,why=fit_pivot(data,radius,args.scale,args.pad,args.iter,args.anchors)
        if why:
            print('radius',radius,why,flush=True);continue
        if args.strict:
            try:strictify(data,out,args.strict)
            except ValueError as e:
                print(radius,e,flush=True);continue
        nodes,links,cuts,AB=out
        print('radius',radius,'sets',len(nodes),'cuts',cuts,'slope ranges',[(A.min(),A.max(),B.min(),B.max()) for A,B in AB],flush=True)
        if args.test:
            vals=endpoints(data,nodes,links,3,full=args.full)
            print('endpoint margins',[(round(x,12),i,j,b) for x,i,j,b,_ in vals[:16]],flush=True)
        if args.out:save(args.out,data,nodes,links,np.ones(len(nodes)),np.ones(len(nodes)),args.bits,args.order,args.degree,args.step,args.segments)
if __name__=='__main__':main()
