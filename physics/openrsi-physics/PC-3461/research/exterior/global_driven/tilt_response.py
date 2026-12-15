"""Test for a fixed source tangent within the two-parameter n=0 family."""
from pathlib import Path
import csv
import numpy as np
from tilt_exterior import Tilted


def q(t,a,n):
    ex=Tilted(round(t,7),round(a,7),n=n,end=4096.,tol=1.2e-11)
    return np.array([ex.moments(r)['q'][[3,2,4,6]] for r in (256.,1024.,4096.)])


def response(t,a,n,h):
    qt=(q(t+h,a,n)-q(t-h,a,n))/(2*h)
    qa=(q(t,a+h,n)-q(t,a-h,n))/(2*h)
    for i,r in enumerate((256.,1024.,4096.)):
        J=np.column_stack([qt[i],qa[i]])
        yield dict(tau=t,tilt=a,n=n,h=h,r=r,dQ3_dt=J[0,0],dQ3_da=J[0,1],
                   dQ2_dt=J[1,0],dQ2_da=J[1,1],dQ4_dt=J[2,0],dQ4_da=J[2,1],
                   det32=np.linalg.det(J[:2]),sigma_min=np.linalg.svd(J,compute_uv=False)[-1])


def run():
    rows=[]
    for n,h in ((12,.002),(12,.001),(10,.002)):
        for t in (.05,.1):
            rows.extend(response(t,.04,n,h))
            print(rows[-1],flush=True)
    with (Path(__file__).parent/'tilt_response.csv').open('w') as f:
        out=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)


if __name__=='__main__':
    run()
