"""Intermediate non-Kerr backgrounds for the continuity test."""
from pathlib import Path
import sys
import numpy as np
HERE=Path(__file__).resolve().parent
OUT=HERE/'branch'
def solve(tau):
    sys.path.insert(0,str(HERE.parent/'outward'))
    from archive import Archive, build, profile
    from outward_checks import moments
    OUT.mkdir(exist_ok=True)
    profile(tau,OUT)
    data=build(tau,20,N=42,a=1.25,rho=1.,eta=.8,tol=5e-13)
    m=Archive(data,nq=54)
    d=moments(m,1.e6)
    print(tau,d['q4'],m.check(4.))
    np.savez_compressed(OUT/f'ext_{tau}.npz',**data,clock=d['meanN'],rotation=d['meanQ'],q4=d['q4'])

if __name__=='__main__':
    for x in sys.argv[1:]:
        solve(float(x))
