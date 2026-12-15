"""Grid for the co-rotating low-frequency regime, specialized to K=2."""
from growth import *
from rotation_refine import orbit_signal


def small(tau,n,extra,angle):
    K=2
    bg=Background(tau,scale=3.6)
    z=[0,.00008,.00032,.0012,.004,.014,.043,.115,.24,.48,.74,1]
    pts=np.array([x*(1-1j*angle*max(0.,1-x/.24)**2) for x in z])
    p=Rotating(bg,Grid(pts,[n]*10+[n+5]),K,range(0,extra+1,2))
    o,y=p.near(p.offset-.005+.0017j,k=1)
    m=p.mode(o[0],y[:,0])
    return dict(tau=tau,n=n,extra=extra,angle=angle,**summary(p,m),orbit=orbit_signal(m))


if __name__=='__main__':
    writer=None
    for tau in [0.,.1,-.1]:
        for n,J,k in [(13,8,-1.25),(15,10,-.8),(14,10,0.)]:
            row=small(tau,n,0 if tau==0 else J,k)
            if writer is None:
                writer=csv.DictWriter(sys.stdout,fieldnames=row,lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            sys.stdout.flush()
