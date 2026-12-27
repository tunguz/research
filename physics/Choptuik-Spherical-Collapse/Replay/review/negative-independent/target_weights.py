"""Two detuning constants from the signed target polynomials, entirely over Z."""
from math import comb, lcm
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[2]
SCALE=10**24


def require(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def powers(vals):
    # T_0=1, T_1=2y-1, T_{j+1}=(4y-2)T_j-T_{j-1} for j>=1.
    coeff=[0]*len(vals)
    last,now=[],[1]
    for v in vals:
        nxt=[0]*(len(now)+1)
        for i,x in enumerate(now):
            coeff[i]+=v*x
            nxt[i]-=2*x
            nxt[i+1]+=4*x
        for i,x in enumerate(last):
            nxt[i]-=x
        last,now=now,nxt if last else [-1,2]
    return [(j+2)*v for j,v in enumerate(coeff)]


def bernstein(poly,den):
    d=len(poly)-1
    c=[comb(d,k) for k in range(d+1)]
    unit=lcm(*c)
    p=[x*(unit//a) for x,a in zip(poly,c,strict=True)]
    controls=[sum(comb(i,j)*p[j] for j in range(i+1)) for i in range(d+1)]
    return controls,den*unit


def split(ctrl):
    # Return both half-intervals with common denominator multiplied by 2^d.
    lo,hi=[],[]
    while ctrl:
        lo.append(ctrl[0]<<(len(ctrl)-1))
        hi.append(ctrl[-1]<<(len(ctrl)-1))
        ctrl=[a+b for a,b in zip(ctrl,ctrl[1:])]
    return lo,hi[::-1]


def weighted(ctrl,den,w):
    d=len(ctrl)-1
    pieces=[ctrl]
    for _ in range(7):
        pieces=[h for c in pieces for h in split(c)]
        den<<=d
    worst=0
    for k,p in enumerate(pieces):
        for i,x in enumerate(p):
            a=den*((d-i)*w[k]+i*w[k+1])
            b=abs(x)*d*10000*SCALE
            worst=max(worst,-(-b//a))
    return worst


def verify():
    w=json.loads((ROOT/"review/escape-independent/weight.json").read_bytes())
    require(len(w)==129 and all(type(x) is int and x>0 for x in w),"positive weight")
    out={}
    for name,file,bits,cap in [("D","refined_mode",160,3084),("Q","quadratic_profile",54,192)]:
        j=json.loads((ROOT/f"plan/centre_cone/results/bondi_stage4_{file}.json").read_bytes())
        den=j["denominator"] if name=="D" else 1<<j["bits"]
        vals=j["n_chebyshev"]
        require(den==1<<bits and len(vals)>1 and all(type(x) is int for x in vals),"target lattice")
        ctrl,unit=bernstein(powers(vals),den)
        v=weighted(ctrl,unit,w)
        require(v*1000<cap*SCALE,(name,v,"weight cap"))
        out[name]=str(v)+"e-24"
    return out


if __name__=="__main__":
    print(json.dumps(verify()))
