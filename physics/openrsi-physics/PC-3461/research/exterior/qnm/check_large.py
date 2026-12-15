"""Recompute selected frequencies on the degree-20 tau=0.25 exterior."""
from growth import Background, Grid, Rotating, HERE, np, targets, summary, sys, csv
from rotation_refine import orbit_signal


def background():
    bg=Background(.25,scale=3.6)
    # Keep the same nonlinear horizon profile. Replace every radial coefficient,
    # radial scale, angular cutoff and clock by those from the second continuation.
    with np.load(HERE/'large20.npz') as data:
        bg.degree=int(data['n'])
        bg._s=data['s']
        bg._a=float(data['scale'])
        a=data['terms']
        bg._taylor=np.vstack((np.zeros_like(a[0]),a))
        bg._panels=data['p']
        bg.clock=float(data['clock'])
        bg.rotation=float(data['rotation'])
    bg._limit=1/(1+bg._a/1.e6)
    bg._limit_jet=bg._state(np.array([bg._limit]))[:,0]
    return bg


def run():
    bg=background()
    for K in (4,5,6):
        # Taylor patch goes only to rho=1. Return to the real axis at z=.18.
        points=[0,.006,.022,.071,.18,.39,.58,.77,1]
        pts=np.array([x*(1+.85j*max(0.,1-x/.18)**2) for x in points])
        g=Grid(pts,[17]*7+[22])
        p=Rotating(bg,g,K,range(K-2,K+15,2))
        o,y=p.near(targets[K],k=1)
        m=p.mode(o[0],y[:,0])
        yield dict(tau=.25,K=K,degree=bg.degree,J=K+14,clock=bg.clock,
                   rotation=bg.rotation,**summary(p,m),orbit=orbit_signal(m))


if __name__=='__main__':
    writer=None
    for r in run():
        if writer is None:
            writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
            writer.writeheader()
        writer.writerow(r)
        sys.stdout.flush()
