"""Second outward integration for the tau=.25 source-sensitivity test."""
from pathlib import Path
import sys
import numpy as np

HERE=Path(__file__).resolve().parent
if __name__=='__main__':
    sys.path.insert(0,str(HERE.parent/'outward'))
    from archive import Archive, build
    from outward_checks import moments
    data=build(.25,20,N=42,a=1.25,rho=1.,eta=.8,tol=5e-13)
    m=Archive(data,nq=54)
    row=moments(m,1.e6)
    print(row)
    np.savez_compressed(HERE/'large20.npz',**data,clock=row['meanN'],rotation=row['meanQ'])
