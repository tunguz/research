"""Constant changes of tensor units to control near-horizon loss of precision."""
from growth import Grid, Rotating, Background, HERE, np, sys, csv, targets, mesh, summary
from rotation_refine import orbit_signal

def equilibrate(p,b):
    scale=np.array([b,.25/b,1.,1.,1.])
    u=np.array([scale[j]*scale[l] for _,_,(j,l) in p.labels])
    p.ops=[op*u[None,:,None]/u[None,None,:] for op in p.ops]
    return u

def run(K=2,tau=.1,n=14,J=10,k=-.85,B=(1,5,20,80),degree=None,fix=0.,save=False):
    bg=Background(tau,scale=3.6,degree=degree)
    z=[0,.00008,.00032,.0012,.004,.014,.043,.115,.24,.48,.74,1]
    pts=np.array([x*(1-1j*k*max(0.,1-x/.24)**2) for x in z])
    g=Grid(pts,[n]*10+[n+5]) if K==2 else mesh(n,k)
    p=Rotating(bg,g,K,range(K-2,J+1,2),trace_fix=fix)
    orig=p.ops
    for b in B:
        p.ops=orig
        u=equilibrate(p,b)
        o,y=p.near(p.offset-.005+.0017j if K==2 else targets[K],k=1)
        m=p.mode(o[0],y[:,0].reshape(p.n,-1)/u)
        if save:
            np.savez_compressed(HERE/'modes'/f'balanced_{tau}_{K}.npz',om=m.om,tau=tau,scale=bg.scale,
                degree=bg.degree,points=g.points,counts=g.counts,degrees=m.degrees,values=m.values,K=K)
        yield dict(degree=bg.degree,fix=fix,K=K,tau=tau,n=n,J=J,k=k,B=b,**summary(p,m),orbit=orbit_signal(m))

if __name__=='__main__':
    writer=None
    for tau in [.1,-.1]:
        for K,n,k,B,extra,degree,fix in [(2,15,-.85,20,10,20,.5),(2,17,-1.25,16,12,28,0.),
                (2,17,0.,15,12,28,0.),(3,16,-1.2,2,12,28,0.),(3,17,0.,2,12,28,0.)]:
            for r in run(K=K,tau=tau,J=K+extra,n=n,k=k,B=[B],degree=degree,fix=fix,
                         save=(degree==28 and k<0.)):
                if writer is None:
                    writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
                    writer.writeheader()
                writer.writerow(r)
                sys.stdout.flush()
