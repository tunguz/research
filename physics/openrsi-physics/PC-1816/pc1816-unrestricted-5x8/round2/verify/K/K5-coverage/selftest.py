import sys, time, json
import numpy as np
from fractions import Fraction as F
import indep as I
sys.path.insert(0, 'repro')
import core as C   # track's code (copied), only for cross-checks

out = {}
# exact rational band values
def band_exact(s1, s2, s3):
    S, Dl, T = s1+s2, s1-s2, s1+s2+s3
    t2 = s3/s2
    C1 = (S+2*s3) - T; C2 = (1+t2)*(S+2*s3) - T
    zhi = C1/(T+Dl); zlo = -C2/(T-(1+t2)*Dl)
    return (zhi-zlo)/2, (s1-s2+s3)*T/(s1*(2*s1+s3))
for name, s in [('5x8', (F(1), F(17,19), F(2,19))), ('4x11', (F(1), F(13,15), F(2,15)))]:
    b, bd = band_exact(*s)
    print(name, 'band(lam=0) =', b, 'bound =', bd, 'ratio', b/bd)
    out[name] = dict(band=str(b), bound=str(bd), ratio=str(b/bd))
# closed form of conjectural edge value vs root of k*band(1,1-y,y)=1 (lam=0)
for k in (4,5,6):
    y = (2/3)*(np.sqrt((k+1)**2+3)-(k+1))
    s = (1.0, 1-y, y)
    print('k',k,'closed form y*',y,' k*band(lam=0) at y* =', k*I.band_zone(s,0.0),
          ' max over lam:', k*max(I.band_zone(s,l) for l in np.linspace(0,1,2001)))
    out['edge_k%d'%k] = dict(y=y, k_band=k*I.band_zone(s,0.0))
# cross-check exact areas: my latitude integration vs track meridian integration vs fine grid
rng = np.random.default_rng(1)
G = I.fib_grid(400000)
maxdiff = 0
for trial in range(12):
    s = np.array([1.0, rng.uniform(0.6,1.0), 0])
    s[2] = rng.uniform(0.02, s[1])
    K = int(rng.integers(2,6))
    x = rng.normal(size=5*K)
    p,h,t,q = I.frame_from_x(x, K, s)
    assert I.check_frame(p,h,t,s), 'frame constraint'
    a_mine = I.exact_area_fraction(h,t,s,panels=200,order=10)
    a_grid = I.bad_fraction_grid(h,t,s,G)
    V = C.structured_frame(x, K, s)  # track's (QR) frame for the same x is a different frame; rebuild ours
    rows=[]
    for pi,hi,qi in zip(p,h,q):
        c = C.qubit_ray(hi); w=np.sqrt(pi)*c
        rows.append(np.concatenate([w,[np.sqrt(qi)]])/np.sqrt(2)); rows.append(np.concatenate([w,[-np.sqrt(qi)]])/np.sqrt(2))
    V=np.array(rows); assert C.resolves(V,s)
    a_trk = C.exact_measure(V,'pdF',s,6000)
    maxdiff=max(maxdiff, abs(a_mine-a_trk))
    print('trial',trial,'K',K,'s',np.round(s,3),'mine %.7f track %.7f grid %.7f'%(a_mine,a_trk,a_grid))
out['xcheck_max_abs_diff_mine_vs_track']=maxdiff
# band frame exact by my integration
for s in [(1.0,17/19,2/19),(1.0,13/15,2/15)]:
    p,h,t = I.band_frame(s,0.0)
    print('band exact (latitude int.)', I.exact_area_fraction(h,t,s), 'closed', I.band_zone(s,0.0))
json.dump(out, open('results/selftest.json','w'), indent=1, default=str)
