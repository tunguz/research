"""Fit nonzero-action passages past the section saddles, with two possible return counts."""
from bridge import *
from chart import chart
def shift_arc(data,pre,datum,mu):
    nodes,links,cuts,allab=pre
    nf=len(cuts);pos=nf;res=[]
    for jj,(i0,i1) in enumerate(cuts):
        ar=[];zz=datum['arcs'][jj];A,B=allab[jj]
        weight=mu[jj] if np.ndim(mu) else mu
        for i in range(i0,i1+1):
            n=nodes[pos];pos+=1;k=i-i0
            p=zz[0,0,i]-zz[0,1,i];m=zz[1,1,i]-zz[1,0,i]
            avg=(p+m)/2
            c=n['c']+weight*avg;d=n['u']+n['s']+weight*(p-m)/2
            u,s=vectors(dict(n=avg,d=d),A[k],B[k])
            ar.append(dict(c=c,u=u,s=s))
        res.append(ar)
    return res

def local_coords(f,n,sv=1,ss=1):
    a=chart(f).local(n)
    return a*[sv,ss]
def local_pass(g,f,lam,k):
    # For a diagonal saddle map applied k times, compute the two exit conditions.
    mult=lam**k;v=np.array([mult,1/mult]);a=g*v
    au=np.linalg.inv(f[1:].T)[0];bs=np.linalg.inv(g[1:].T)[1]
    out=abs(au@a[1])-abs(au@a[2])-abs(au@(a[0]-f[0]))-1
    b=f/v
    entry=abs(bs@b[2])-abs(bs@b[1])-abs(bs@(b[0]-g[0]))-1
    return min(out,entry),out,entry

def passages(data,arcs,maxcut=38,mink=2,maxk=40,minmar=.002):
    nf=len(arcs);out=[]
    for j in range(nf):
        f=data['fixed'][j];lam=float(coordinates(f['J']@f['u'],f['u'],f['s'])[0])
        after=np.array([local_coords(f,z) for z in arcs[j][:maxcut]])
        before=np.array([local_coords(f,z) for z in arcs[(j-1)%nf][-maxcut:][::-1]])
        sv=np.sign(after[-1,0,0]);ss=np.sign(before[-1,0,1]);after*=[sv,ss];before*=[sv,ss]
        ua=np.linalg.inv(after[:,1:].transpose(0,2,1))[:,0,:]
        sb=np.linalg.inv(before[:,1:].transpose(0,2,1))[:,1,:]
        def field(x,y):
            return x@y.T
        keep=[];prev=None;idx=np.indices((len(after),len(before)))
        for k in range(mink,maxk+1):
            mat=np.array([lam**k,lam**-k])
            q=before*mat;r=after/mat
            g1=abs(field(ua,q[:,1]))-abs(field(ua,q[:,2]))-abs(field(ua,q[:,0])-np.sum(ua*after[:,0],axis=1)[:,None])-1
            g2=abs(field(r[:,2],sb))-abs(field(r[:,1],sb))-abs(field(r[:,0],sb)-np.sum(sb*before[:,0],axis=1)[None,:])-1
            val=np.minimum(g1,g2)
            # keep only well-separated entrance and exit windows
            for optional in [False,True]:
                if optional and prev is None:continue
                v=np.minimum(prev,val) if optional else val
                for ia,ib in np.argwhere(v>minmar):
                    old=keep if False else None
                    basek=k-1 if optional else k
                    keep.append((int(ia+ib)-basek,float(v[ia,ib]),bool(optional),int(ia),int(ib),basek))
            prev=val
        out.append(sorted(keep,reverse=True))
    return out

def fastscan(data,pre,datum,mus,maxcut,maxk):
    res=[]
    for mu in mus:
        arcs=shift_arc(data,pre,datum,mu)
        opts=passages(data,arcs,maxcut,2,maxk)
        for b in [0,1]:
            arms=[[x for x in opts[j] if x[2]==(j==b)] for j in [0,1]]
            if all(arms):
                a0=arms[0][0];a1=arms[1][0]
                n=sum(map(len,arcs))-a0[0]-a1[0]-1
                res.append((n,-min(a0[1],a1[1]),mu,b,a0,a1))
    return sorted(res,key=lambda x:x[:2])

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('energy');ap.add_argument('phase',type=float);ap.add_argument('--pre',required=True);ap.add_argument('--maxcut',type=int,default=36);ap.add_argument('--maxk',type=int,default=35);ap.add_argument('--step',type=float,default=.05);ap.add_argument('--maxmu',type=float,default=5)
    a=ap.parse_args()
    with open(f'trials/dia{a.energy}-{a.phase}--1-ch.pkl','rb') as f:data=pickle.load(f)
    with open(f'trials/dia{a.energy}-{a.phase}.pkl','rb') as f:datum=pickle.load(f)
    with open(a.pre,'rb') as f:pre=pickle.load(f)
    mus=np.arange(-a.maxmu,a.maxmu+a.step/2,a.step)
    for row in fastscan(data,pre,datum,mus,a.maxcut,a.maxk)[:20]:print(row)
