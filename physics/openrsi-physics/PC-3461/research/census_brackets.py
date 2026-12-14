"""Optional Arb follow-up for the shots with reverse replay discrepancies."""
from pathlib import Path
from decimal import Decimal
import csv
from multiprocessing import Pool
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from nodal_shoot import B, _start, _step, sign

def classify(g,p,K,n,degree=54):
    state,amp=_start(g,p,K)
    assert sign(amp)!=0
    count=0
    for i in range(1200):
        if i==0:
            h=B(1)/32
        else:
            G,a,Q,R,w,Y=state
            if count>n or (G>1 and a>0 and R>0):
                return 'high', sign(amp), i
            if R<0 and R*R>32*Q and R*R>60*Q*G:
                if count<n or w*(-40*Y-5*R*w)>0:
                    return 'low', sign(amp), i
            # A point step selected heuristically. _step verifies its whole length.
            h=(B('.09')*min(Q.sqrt(), Q/(abs(R)+B('.0001')))).mid()
        assert h>0
        state,j=_step(state,amp,h,degree,i==0)
        count+=j
    raise ArithmeticError('step limit')

def verify(row):
    g,p,K,n=row['g'],Decimal(row['p']),row['K'],int(row['n'])
    radius=Decimal('1e-11')
    left,right=(classify(g,str(p+eps),K,n) for eps in (-radius,radius))
    assert left[0]!=right[0] and left[1]==right[1], (row,left,right)
    return left[2]+right[2]

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    with (HERE/'census_reverse.csv').open() as f:
        rows=list(csv.DictReader(f))
    assert rows
    with Pool(5) as pool:
        steps=pool.map(verify,rows)
    print(len(rows),'opposite-side pairs verified, total Taylor steps',sum(steps))
