"""Additional cone atoms for the real CKM comparison states."""
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys

DIR=Path(__file__).resolve().parent
BASE=DIR.parents[1]
sys.path.insert(0,str(BASE/'geometry'))
from f3_geometry import (COEFF, O, Z, num, one, zero, mul, plus, scale, perp, outer)

def row_for(idx):
    if idx not in (547,659):raise ValueError("not a certified secondary point")
    return next(x for x in json.loads((BASE/'points/inputs.json').read_text()) if x['index']==idx)

@lru_cache(None)
def table(idx):
    from fractions import Fraction as F
    from f3_geometry import Interval,S
    row=row_for(idx)
    def exact(q):
        return Interval(q.numerator*S//q.denominator,-((-q.numerator*S)//q.denominator))
    def sincos(t):
        return (1-t*t)/(1+t*t),2*t/(1+t*t)
    spec=row['unitary'];t1,t2,t3,t4=map(F,spec['half_angle_fractions'])
    if t4 or spec['sc']!=1:raise ValueError("expected real positive phase")
    a,A=sincos(t1);b,B=sincos(t2);c,C=sincos(t3)
    U=[[-c*A-C*B*a,c*a-C*B*A,C*b],[b*a,b*A,B],[C*A-c*B*a,-C*a-c*B*A,c*b]]
    c5=(num(5).sqrt()-one)/num(4);z=(c5,(one-c5*c5).sqrt())
    powers=[O]
    for _ in range(4):powers.append(mul(powers[-1],z))
    rays=[tuple(O if i==j else Z for j in range(3)) for i in range(3)]
    rays += [tuple(mul((exact(U[r][j]),zero),powers[(r*k)%5]) for r in range(3)) for k in range(5) for j in range(3)]
    lines=[outer(perp(rays[a],rays[b])) for a,b in combinations(range(18),2)]
    pb=[tuple(rays[j] for j in range(3*(i//3),3*(i//3+1)) if i!=j) for i in range(18)]
    return lines,pb,U

def atom(idx,code):
    lines,pb,_=table(idx)
    if isinstance(code,int):
        if code<153:return lines[code]
        j,k=divmod(code-153,len(COEFF));d,a,b=COEFF[k]
    else:j,d,a,b=code
    u,v=pb[j]
    return outer(tuple(plus(x,y) for x,y in zip(scale((num(d),zero),u),scale((num(a),num(b)),v))))
