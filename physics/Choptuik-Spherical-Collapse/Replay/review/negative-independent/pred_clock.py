"""Independent physical-time witness and clock proof on the five-node predecessor."""
import argparse
from fractions import Fraction as Q
import gzip
import json
from pathlib import Path
from flint import arb, arb_poly, arb_series, ctx
from section_clock import period, check, add, mul

PATH=Path(__file__).with_suffix(".json")
BITS=448
N=10
D=Q(".00075")
R=Q("3.63e-6")


def ball(x):
    return arb(x.numerator)/x.denominator


def radial(raw):
    coeff=[[Q(0)] for _ in range(24)]
    for i in range(-2,3):
        basis=[Q(1)]
        for h in range(-2,3):
            if h!=i:
                basis=mul(basis,[Q(-h,i-h),Q(1<<27,i-h)])
        with gzip.open(raw/f"stage4-shape/lin/{i}/128.gz") as f:
            L=json.load(f)[0]
        check(len(L)==24,"predecessor slab time rows")
        for k,row in enumerate(L):
            check(row and all(type(x) is int for x in row),"density lattice")
            E=sum(Q(row[j],1-j*j) for j in range(0,len(row),2))/(1<<164)
            coeff[k]=add(coeff[k],mul(basis,[E]))
    return coeff


def generate(coeff,T):
    # Heuristic only. The checker below takes any such proposal.
    B=[arb_series(list(map(ball,p))) for p in coeff]
    A=arb_series([ball(Q(".51314"))])
    for _ in range(9):
        z=500*A-257
        E,d=B[-1],arb_series([])
        for p in reversed(B[:-1]):
            d,E=d*z+E,E*z+p
        v=(A-ball(sum(T)/2)).exp()
        X=A-(E-v)/(500*d-v)
        A=arb_series([X[j].mid() for j in range(N)])
    return [int((A[j]*(1<<BITS)).floor().unique_fmpz()) for j in range(N)]


def up(x):
    m,e=x.upper().man_exp()
    q=Q(int(m))*Q(2)**int(e)
    return str(-(-q*10**90//1))+"e-90"


def certify(coeff,T,nums):
    check(len(nums)==N and all(type(x) is int for x in nums),"proposal coefficients")
    a=[Q(x,1<<BITS) for x in nums]
    width=sum(abs(x)*R**j for j,x in enumerate(a) if j)
    check(a[0]-width>Q(".51313725") and a[0]+width<Q(".51314303"),"proposal time")
    A=arb_poly(list(map(ball,a)))
    E=arb_poly([])
    for p in reversed(coeff):
        E=E*(500*A-257)+arb_poly(list(map(ball,p)))
    check(E.degree()<=211,"density degree")
    e=sum(abs(E[j])*ball(R**j) for j in range(1,len(E)))
    check(E[0]-e>ball(Q(".298")),"density lower bound")
    P=A.derivative()*E-E.derivative()
    c=[A[0]-E[0].log()-ball(T[0]).union(ball(T[1]))]
    d=[]
    for i in range(N-1):
        d.append((P[i]-sum(E[k]*d[i-k] for k in range(1,i+1)))/E[0])
        c.append(d[-1]/(i+1))
    check(all(abs(x)<ball(Q("1e-66")) for x in c),"clock coefficient price")
    q=sum(abs(E[j])*ball(D**j) for j in range(1,len(E)))/E[0]
    check(q<1,"log convergence")
    majorant=-(1-q).log()
    check(majorant<ball(Q(".0012")),"clock tail price")
    return dict(coefficients=list(map(str,a)),clock_caps=[up(abs(x)) for x in c],
                clock_tail=up(majorant),radius=str(D))


def verify(raw,generate_witness=False):
    """Use False for replay, 'fresh' to reconstruct and True to replace the witness."""
    check(generate_witness in (False,True,"fresh"),"witness mode")
    prec,cap=ctx.prec,ctx.cap
    try:
        ctx.prec,ctx.cap=640,N
        coeff,T=radial(raw),period()
        nums=generate(coeff,T) if generate_witness else json.loads(PATH.read_bytes())
        report=certify(coeff,T,nums)
        if generate_witness is True:
            PATH.write_text(json.dumps(nums,indent=2)+"\n")
        return report
    finally:
        ctx.prec,ctx.cap=prec,cap


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("raw",type=Path)
    cli.add_argument("--generate",action="store_true")
    args=cli.parse_args()
    print(json.dumps(verify(args.raw,args.generate)))
