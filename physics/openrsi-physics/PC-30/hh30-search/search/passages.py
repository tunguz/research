"""Insert one-step rectangles into a saddle passage, optionally with one extra return."""
from detune import *
from plane_lp import window_lp
from scipy.optimize import linprog

def local_lp(G,F,lam,k,optional=False,m=None,switch=None,epsmin=5e-7):
    # Uniformly scaled affine variables keep both axes O(1) throughout the passage.
    if k<=1:return None
    if m is None:m=k//2
    if switch is None:switch=m+.45
    X=F[0,0]/lam**k;Y=G[0,1]
    if X<=0 or Y<=0:return None
    times=list(range(1,k))
    if optional:times.append(m+.5)
    n=len(times);dim=4*n+2
    ico=dim-2;isl=dim-1
    C=np.zeros(dim);C[ico]=1
    expr={};known={0:G,k:F}
    def scales(t):return np.array([X*lam**t,Y*lam**(-t)])
    for t,Q in known.items():
        Q=Q/scales(t)
        known[t]=Q
        d=np.sum(abs(Q[1:]),axis=0)
        expr[t]=[(Q[0,0]-d[0])*C,(Q[0,0]+d[0])*C,(Q[0,1]-d[1])*C,(Q[0,1]+d[1])*C]
    for j,t in enumerate(times):
        expr[t]=np.eye(dim)[j*4:j*4+4]
    cons=[]
    def add(x):
        if np.max(abs(x))<1e-25:return
        # x >= 0. A shared normalized margin forces all inequalities to be strict.
        row=-x/max(1.,np.max(abs(x)))
        row[isl]=1
        cons.append(row)
    for t in times:
        xl,xh,yl,yh=expr[t]
        add(xh-xl);add(yh-yl)
    edges=[(i,i+1) for i in range(k)]
    if optional:edges += [(m,m+.5),(m+.5,m+1)]
    for i,j in edges:
        p=lam**(1+i-j);q=1/p
        L,H,V,W=expr[i]; l,h,v,w=expr[j]
        if i not in known and j not in known:
            add(l-p*L);add(p*H-h);add(q*V-v);add(w-q*W)
        elif i in known and j not in known:
            c,u,s=known[i]
            add(l-p*(c[0]-abs(u[0])+abs(s[0]))*C)
            add(p*(c[0]+abs(u[0])-abs(s[0]))*C-h)
            row=np.linalg.inv(np.array([u,s]).T)[1]
            sign=np.sign(row[1])
            for x in (l,h):
                for y,yy in ((v,-1),(w,1)):
                    add(yy*sign*(x*(row[0]/p)+y*(row[1]/q)-(row@c)*C)-C)
        elif i not in known and j in known:
            c,u,s=known[j]
            add(V-(c[1]-abs(s[1])+abs(u[1]))/q*C)
            add((c[1]+abs(s[1])-abs(u[1]))/q*C-W)
            row=np.linalg.inv(np.array([u,s]).T)[0];sg=np.sign(row[0])
            for y in (V,W):
                for x,xx in ((L,-1),(H,1)):
                    add(xx*sg*(x*(row[0]*p)+y*(row[1]*q)-(row@c)*C)-C)
        else:return None
    # Near the incoming end the stable coordinate orders the rectangles. Near the
    # outgoing end their unstable coordinate orders them.
    order=sorted(expr)
    def dis(i,j,axis):
        L,H,V,W=expr[i];l,h,v,w=expr[j]
        return l*lam**(j-i)-H if axis==0 else V-w*lam**(i-j)
    for i,j in zip(order,order[1:]):
        add(dis(i,j,1 if (i+j)/2<switch else 0))
    lim=[(.02,4.)]*(n*4)+[(1,1),(0,.1)]
    obj=np.zeros(dim);obj[isl]=-1
    for _ in range(5):
        res=linprog(obj,A_ub=cons,b_ub=np.zeros(len(cons)),bounds=lim,method='highs',options={'presolve':True,'threads':1})
        if not res.success or res.x[isl]<epsmin:return None
        z=res.x
        more=[]
        for ii,i in enumerate(order[1:-1],1):
            for j in order[ii+2:]:
                a=dis(i,j,0);b=dis(i,j,1);va=a@z;vb=b@z
                if max(va,vb)<epsmin:more.append(a if va>vb else b)
        if not more:break
        for x in more:add(x)
    aa={}
    for t in times:
        v=[a@z for a in expr[t]];xl,xh,yl,yh=v
        aa[t]=np.array([[(xh+xl)/2,(yh+yl)/2],[(xh-xl)/2,0.],[0.,(yh-yl)/2]])*scales(t)
    return aa,edges,z[isl]

def decode(f,sv,ss,arr):
    return chart(f).physical(arr*[sv,ss])
def local_options(data,arcs,opts,j,optional,stop=1,maxtry=5000):
    fixed=data['fixed'];n=len(arcs);f=fixed[j]
    lam=float(coordinates(f['J']@f['u'],f['u'],f['s'])[0])
    D=Map(float(data['E']))
    before=arcs[(j-1)%n][::-1];after=arcs[j];candidates=[x for x in opts if x[2]==optional]
    ntry=0;results=[];bestscore=None
    # Try smaller affine neighborhoods first among choices with the same number of iterates.
    candidates.sort(key=lambda x:(-x[0],x[5]//5,-x[1]))
    for score,margin,_,ia,ib,k in candidates:
        if bestscore is not None and score<bestscore:break
        G0,F0=local_coords(f,before[ib]),local_coords(f,after[ia])
        sv=np.sign(F0[0,0]);ss=np.sign(G0[0,1]);G,F=G0*[sv,ss],F0*[sv,ss]
        if min(G[0,0],F[0,1])<0:continue
        shifts=[0,-2,2,-1,1,-3,3] if optional else [0,-2,2]
        for adj in shifts:
            m=max(1,min(k-2,k//2+adj))
            for mode,shift in ([(0,.45),(1,.45),(2,.45),(3,.45),(-1,.45),(0,.9)] if optional else [(0,.45),(-1,.45),(2,.45),(3,.45)]):
                lp=local_lp(G,F,lam,k,optional,m,m+shift) if mode<0 else window_lp(G,F,lam,k,optional,m,m+shift,mode)
                ntry+=1
                if ntry>=maxtry:return results
                if not lp:continue
                boxes,ed,slack=lp
                local={0:before[ib],k:after[ia]}
                local.update({t:decode(f,sv,ss,a) for t,a in boxes.items()})
                times=sorted(local);inds={t:i for i,t in enumerate(times)}
                es=[(inds[a],inds[b]) for a,b in ed];zs=[local[t] for t in times]
                overlaps_=overlaps(before[ib+1:ib+4]+zs+after[ia+1:ia+4])
                if overlaps_:continue
                vals=localcheck(D,zs,es)
                if vals[0][0]<.00005:continue
                results.append(dict(ia=ia,ib=ib,score=score,k=k,m=m,opt=optional,mar=vals[0][0],zs=zs,edges=es))
                bestscore=score
                if len(results)>=stop:return results
                break
            else:continue
            break
    return results

def build(data,arcs,arms):
    zs=[];es=[];ends=[]
    for j,arc in enumerate(arcs):
        a=arms[j]['ia'];b=arms[(j+1)%len(arcs)]['ib']
        start=len(zs);zs+=arc[a:len(arc)-b];last=len(zs)-1
        es+=list(zip(range(start,last),range(start+1,last+1)));ends.append((start,last))
    for j,r in enumerate(arms):
        idx=[ends[(j-1)%len(arcs)][1]]
        for z in r['zs'][1:-1]:idx.append(len(zs));zs.append(z)
        idx.append(ends[j][0]);es.extend((idx[a],idx[b]) for a,b in r['edges'])
    return zs,es

def construct(data,pre,maxcut=38,maxk=36,branch=None,limit=5000,output=None):
    nf=len(data['arcs']);arcs=[];p=nf
    for i0,i1 in pre[2]:
        arcs.append(pre[0][p:p+i1-i0+1]);p+=i1-i0+1
    opts=passages(data,arcs,maxcut,2,maxk)
    if branch is None:
        choices=[]
        for b in range(nf):
            if all(any(x[2]==(j==b) for x in row) for j,row in enumerate(opts)):
                choices.append((-sum(max(x[0] for x in row if x[2]==(j==b)) for j,row in enumerate(opts)),b))
        if not choices:return None
        blist=[b for _,b in sorted(choices)]
    else:blist=[branch]
    best=None
    for b in blist:
        arms=[]
        for j,op in enumerate(opts):
            arms_=local_options(data,arcs,op,j,j==b,maxtry=limit)
            if not arms_:break
            arm=arms_[0];print('saddle',j,{k:v for k,v in arm.items() if k not in ['zs','edges']},flush=True);arms.append(arm)
        if len(arms)<nf:continue
        z,e=build(data,arcs,arms);ov=overlaps(z)
        print('detuned graph',len(z), 'branch',b,'overlap',ov[:4],flush=True)
        if not ov and (best is None or len(z)<best[0]):
            best=(len(z),z,e,arms)
            if output:save(output,data,z,e,np.ones(len(z)),np.ones(len(z)),128,20,2,'2/9')
    return best

if __name__=='__main__':
    import warnings
    from scipy.optimize import OptimizeWarning
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    ap=argparse.ArgumentParser();ap.add_argument('energy');ap.add_argument('phase',type=float);ap.add_argument('--mu',type=float,required=True);ap.add_argument('--pre',required=True);ap.add_argument('--out',required=True);ap.add_argument('--limit',type=int,default=3000);ap.add_argument('--branch',type=int);ap.add_argument('--maxcut',type=int,default=35)
    a=ap.parse_args()
    with open(f'trials/dia{a.energy}-{a.phase}-mu{a.mu}--1-ch.pkl','rb') as f:data=pickle.load(f)
    with open(a.pre,'rb') as f:pre=pickle.load(f)
    b=construct(data,pre,maxcut=a.maxcut,branch=a.branch,limit=a.limit,output=a.out)
    print(b[0] if b is not None else 'no fit')
