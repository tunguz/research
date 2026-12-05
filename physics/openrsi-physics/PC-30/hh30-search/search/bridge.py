from trim import *
def bridge(data,pre,radius,span=8,alpha=.30,beta=.018,anchor=.5):
    old,links,rawcuts,AB=pre;nf=len(rawcuts)
    cut,uw,sw=choose(data,radius,anchor)
    zs=[dict(c=f['c'],u=us*f['u'],s=ss*f['s']) for f,us,ss in zip(data['fixed'],uw,sw)]
    st=nf;es=[]; seams=set()
    for j,(bounds,ib) in enumerate(zip(cut,rawcuts)):
        i0,i1=bounds;base,tail=ib
        if i0<base or i1>tail:raise ValueError(('cut exceeds prepared data',bounds,ib))
        f,g=data['fixed'][j],data['fixed'][(j+1)%nf]
        lam=abs(float(coordinates(f['J']@f['u'],f['u'],f['s'])[0]))
        dw=lam**alpha-1
        F=len(zs);rs=data['refs'][j]
        for i in range(i0,i1+1):
            k=i-i0;l=i1-i
            if k<span:
                z=rs[i]
                wu=abs(coordinates(z-f['c'],f['u'],f['s'])[0])*dw*np.exp(-beta*k)
                ws=sw[j]*(np.exp(beta)/lam)**(k+1)
                p=dict(c=z,u=wu*f['u'],s=ws*f['s'])
            elif l<span:
                z=rs[i]
                ws=abs(coordinates(z-g['c'],g['u'],g['s'])[1])*dw*np.exp(-beta*l)
                wu=uw[(j+1)%nf]*(np.exp(beta)/lam)**(l+1)
                p=dict(c=z,u=wu*g['u'],s=ws*g['s'])
            else:p=old[st+i-base]
            zs.append(p)
        K=len(zs)-1;st+=tail-base+1
        path=[j]+list(range(F,K+1))+[(j+1)%nf]
        es.extend(zip(path,path[1:]))
        seams.update(list(zip(path,path[1:]))[:1+span])
        seams.update(list(zip(path,path[1:]))[-1-span:])
    es.extend((i,i) for i in range(nf));seams.update((i,i) for i in range(nf))
    return zs,es,seams,cut

def localcheck(D,nodes,seams,cache=None):
    num=[mat(n) for n in nodes]
    if cache is None:cache={}
    def samples(i,back):
        a=num[i];x=a.tobytes(),back
        if x not in cache:
            fd=D.inverse if back else D
            e,v=(a[2],a[1]) if back else (a[1],a[2])
            pts=np.array([fd(a[0]+k*e+t*v) for k in [1,-1] for t in [-1,0,1]])
            cache[x]=pts
        return cache[x]
    v=[]
    for i,j in seams:
        for back in (False,True):
            a,b=(j,i) if back else (i,j);tar=num[b]
            row=np.linalg.inv(tar[1:].T)[int(back)]
            vals=(samples(a,back)-tar[0])@row
            ori=np.sign(vals[:3].mean()-vals[3:].mean())
            v.append((min(min(ori*vals[:3]),min(-ori*vals[3:]))-1,i,j,int(back)))
    return sorted(v)
def overlaps(nodes):
    z=np.array([mat(n) for n in nodes]);out=[]
    for i,a in enumerate(z):
        # Tight section-coordinate bounding boxes remove most pairs.
        vs=np.sum(abs(z[:i,1:]),axis=1)+np.sum(abs(a[1:]),axis=0)
        close=np.flatnonzero(np.all(abs(z[:i,0]-a[0])<=vs,axis=1))
        for j in close:
            if not separated(a,z[j]):out.append((i,int(j)))
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('energy');ap.add_argument('phase',type=float);ap.add_argument('--pre',required=True);ap.add_argument('--out');ap.add_argument('--r',type=float,nargs='+',required=True);ap.add_argument('--span',type=int,nargs='+',default=[7]);ap.add_argument('--alpha',type=float,default=.30);ap.add_argument('--beta',type=float,default=.018);ap.add_argument('--bits',type=int,default=130);ap.add_argument('--degree',type=int,default=3);ap.add_argument('--order',type=int,default=22);ap.add_argument('--step',default='1/5');ap.add_argument('--segments',type=int,default=2)
    a=ap.parse_args()
    with open(f'trials/dia{a.energy}-{a.phase}--1-ch.pkl','rb') as f:data=pickle.load(f)
    with open(a.pre,'rb') as f:pre=pickle.load(f)
    D=Map(float(a.energy));cache={};best=None
    for r in a.r:
        for span in a.span:
            z,e,edges,cuts=bridge(data,pre,r,span,a.alpha,a.beta)
            over=overlaps(z);vals=localcheck(D,z,edges,cache)
            print('r',r,'span',span,'n',len(z),'overlap',over[:2],'local margins',vals[:3],flush=True)
            if not over and vals[0][0]>0:
                key=(len(z),-vals[0][0])
                if best is None or key<best:
                    best=key
                    if a.out: save(a.out,data,z,e,np.ones(len(z)),np.ones(len(z)),a.bits,a.order,a.degree,a.step,a.segments)
