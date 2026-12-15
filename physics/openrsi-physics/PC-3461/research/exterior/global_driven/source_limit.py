"""Compare limiting source coefficients to the symbolic predictions."""
import csv
from pathlib import Path
import numpy as np
from tilt_exterior import Tilted
from metric import Exterior


def compare():
    for b in (0,1):
        for t in (.005,.01,.02):
            ex=Tilted(t,n=10,end=16384.) if b==0 else Exterior(t,n=12)
            q=(ex.moments(4096.)['q']-6*ex.moments(8192.)['q']+8*ex.moments(16384.)['q'])/3
            j=3+b
            degrees=[2,4,6] if b==0 else [2,6,8]
            refq=[.7582435844326896,.1730804764031846][b]
            ref2=([.350025462,-1.071016114,-1.107756253] if b==0
                  else [.02504031,-.067754289,-.048084339])
            row=dict(branch=b,tau=t,primary=q[j]/t,linear_ref=refq)
            for l,y in zip(degrees,ref2):
                row['degree'+str(l)]=q[l]/t**2
            print(row,'second-order reference',ref2,flush=True)
            yield row


if __name__=='__main__':
    rows=list(compare())
    with (Path(__file__).parent/'source_limit.csv').open('w') as f:
        out=csv.DictWriter(f,list(rows[0])+['degree8'],lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
