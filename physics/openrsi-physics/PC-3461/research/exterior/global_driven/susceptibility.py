"""Differentiate the induced source, using U and mean lapse gauge at each amplitude."""
from metric import Exterior
from pathlib import Path
import csv
import numpy as np


def compare():
    rows=[]
    for tau in [.1,.25,.5]:
        for n in (16,14):
            for h in ((.01,.005) if n==16 else (.01,)):
                def response(t):
                    g=Exterior(tau=round(t,5),n=n)
                    # Extrapolate residual kinematic powers in the large-affine-radius chart.
                    return np.array([g.moments(r)['q'][4] for r in (4096.,8192.,16384.)])
                v=(response(tau+h)-response(tau-h))/(2*h)
                r=[tau,n,h,*v,(v[0]-6*v[1]+8*v[2])/3]
                print(r,flush=True)
                rows.append(r)
    with (Path(__file__).parent/'susceptibility.csv').open('w') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['tau','angular','step','q4prime_4096','q4prime_8192','q4prime_16384','q4prime_extrap'])
        out.writerows(rows)


if __name__=='__main__':
    compare()
