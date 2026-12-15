"""Independent partition and higher-resolution checks on the rotating modes."""
from growth import Grid, Rotating, Background, np, HERE, csv, sys, targets, summary
sys.path.insert(0,str(HERE.parent/'qnm_alternate'))
from filter_mode import orbit_signal


def solve(tau,K,n=19,extra=14,angle=-.85,degree=None,store=False):
    J=K-2+extra
    bg=Background(tau,degree=degree,scale=4.)
    # Smaller initial segment if the horizon-frame frequency is small.
    r=min(.025,abs(targets[K]-2*K*bg.rotation/bg.clock)*.038)
    points=[0,r,4*r]+([.04] if 4*r<.02 else [])+[.125,.24,.48,.74,1.]
    pts=np.array([x*(1-1j*angle*max(0.,1-x/.24)**2) for x in points])
    grid=Grid(pts,[n]*(len(pts)-2)+[n+5])
    p=Rotating(bg,grid,K,range(K-2,J+1,2))
    o,y=p.near(targets[K]+.001+.001j,k=1)
    m=p.mode(o[0],y[:,0])
    row=dict(K=K,tau=tau,J=J,n=n,k=angle,degree=bg.degree,fix=0.,scale=bg.scale,
             **summary(p,m),orbit=orbit_signal(m))
    if store:
        np.savez_compressed(HERE/'modes'/f'rot_{tau}_{K}.npz',om=m.om,tau=tau,scale=bg.scale,
             degree=bg.degree,points=grid.points,counts=grid.counts,degrees=m.degrees,values=m.values,K=K)
    return row


if __name__=='__main__':
    writer=None
    for K in [int(x) for x in sys.argv[2:]] or list(targets):
        row=solve(float(sys.argv[1]),K,store=True)
        if writer is None:
            writer=csv.DictWriter(sys.stdout,fieldnames=row,lineterminator='\n')
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()
