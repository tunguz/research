"""Move one contour boundary through the inherited pole as a sensitivity test."""
from winding import make, partition, analyze, np
import csv
from scipy.optimize import brentq

def run():
    g=partition(6,15)
    pts=[]
    for low,high in [(.00220,.00275),(.00275,.00289),(.00289,.00330)]:
        theta=1.57*np.linspace(0,1,12)**2
        w=np.exp(1j*theta)
        z=np.r_[high*w,1j*np.geomspace(high,low,5),low*w[::-1]]
        pts.append((low,high,z))
    for tau in (0.,.1,-.1,.25):
        p=make(tau,(0,2,4),g)
        # Bracket a real zero by the sign of the finite determinant.
        def sign(s):
            return np.sign(np.cos(p.logdet(s).imag))
        sigma=brentq(sign,.0022,.0033,xtol=1e-10)
        y=np.array([[p.logdet(z) for z in zs] for _,_,zs in pts])
        if tau==0.: ref=y
        for (lo,hi,_),v in zip(pts,y-ref):
            d=analyze(v)
            expected=int(lo<sigma<hi)-int(lo<.0028202<hi)
            yield dict(tau=tau,sigma=sigma,low=lo,high=hi,expected=expected,**d)

if __name__=='__main__':
    writer=None
    for r in run():
        if writer is None:
            writer=csv.DictWriter(sys.stdout,fieldnames=r,lineterminator='\n')
            writer.writeheader()
        writer.writerow(r)
        sys.stdout.flush()
