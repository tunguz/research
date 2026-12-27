"""Bivariate Fourier sampling with analytic tails for the nominal mismatch."""
import json
import argparse
import gzip
from pathlib import Path
from flint import ctx,arb,acb,arb_poly,arb_mat,acb_poly
from run import need,Q,R,WEIGHT
from joins import M
from section import ball,integrate,matrix,directed,angular,inputs,at_end,cell_weight
from section_clock import polygons
import pred_clock
from defects import profiles,locations


def series(raw,stage,clock=None):
    if stage=="cut":
        A=polygons(raw)[0]
        nodes=[Q(j-4,4) for j in range(9)]
        scale=104
        P=matrix(nodes)*arb_mat([json.loads((raw/f"stage4-late/{-453000000*j}/cut.json").read_bytes())[1]
                                 for j in range(9)])*arb((1,-scale))
    else:
        if clock is None:
            clock=pred_clock.verify(raw,"fresh")
        A=[Q(x)*R**j for j,x in enumerate(clock["coefficients"])]
        nodes=[Q(i,2**27)/R for i in range(-2,3)]
        scale=164
        P=arb_mat([[ball(x*(M*R)**j) for x in row] for j,row in enumerate(zip(*profiles()))])
    data=[json.loads(gzip.decompress((raw/p).read_bytes())) for p in locations(stage,128)]
    K=max(len(row[j]) for row in data for j in (0,1))
    z=500*arb_poly(list(map(ball,A)))-257
    powers=[z**j for j in range(K)]
    deg=(K-1)*(len(A)-1)+len(nodes)-1
    phase=matrix(nodes)
    def field(f):
        n=max(len(v) for row in data for v in row[f])
        rows=[]
        for row in data:
            c=[v+[0]*(n-len(v)) for v in row[f]]+[[0]*n]*(K-len(row[f]))
            rows.append([u for v in c for u in v])
        F=(phase*arb_mat(rows)*arb((1,-scale))).tolist()
        left=arb_mat([[p[j-i] if j>=i else 0 for i in range(len(nodes)) for p in powers]
                      for j in range(deg+1)])
        right=arb_mat([row[j*n:(j+1)*n] for row in F for j in range(K)])
        return (left*right).tolist()
    L,B=field(0),field(1)
    return L,B,[integrate(v) for v in L],P.tolist()


def bound_H(fields,d,rho):
    L,B,Y,P=fields
    # Disk |u| <= d, annulus rho^-1 <= |w| <= rho, x=(w+w^-1)/2.
    # At u=0 and |w|=1 the exact nominal image is in [0,1].
    def l1(F):
        return sum(abs(c)*d**i*rho**j for i,row in enumerate(F) for j,c in enumerate(row))
    E=[sum(row) for row in Y]
    e=sum(abs(x)*d**j for j,x in enumerate(E) if j)
    need(E[0]>e,"complex E separation")
    diff=sum(abs(c)*(d**i*rho**j-int(i==0)) for i,row in enumerate(Y) for j,c in enumerate(row))
    b=(diff+e)/(E[0]-e)
    z=1+2*b+2*(b*(1+b)).sqrt()
    G=sum(abs(c)*d**i*z**j for i,row in enumerate(P) for j,c in enumerate(row))
    return (E[0]+e)*l1(B)+l1(L)**2*G


def powers(P):
    # T_j to monomials by the exact integer recurrence.
    m=len(P[0])
    T=[[1]+[0]*(m-1),[0,1]+[0]*(m-2)]
    for j in range(2,m):
        T.append([2*x-y for x,y in zip([0]+T[-1][:-1],T[-2],strict=True)])
    return (arb_mat(P)*arb_mat(T)).tolist()


def evaluate(F,u):
    return [acb_poly(list(v))(u) for v in zip(*F,strict=True)]


def circle(row,n):
    need(len(row)<=n,"angular grid")
    coeff=[row[0]]+[v/2 for v in row[1:]]
    return acb.dft(coeff+[0]*(2*n-2*len(row)+1)+coeff[:0:-1])[:n+1]


def sampled(fields,count,n):
    L,B,Y,P=fields
    mono=powers(P)
    def sample(k):
        u=acb(arb(2*k)/count).exp_pi_i()
        l,m,y=(circle(evaluate(F,u),n) for F in (L,B,Y))
        E=y[0]
        target=acb_poly(evaluate(mono,u))
        g=target.evaluate([2*t/E-1 for t in y],algorithm="iter")
        H=[E*b+a*a*c for a,b,c in zip(l,m,g,strict=True)]
        # Fourier modes in angle at fixed amplitude. The samples are even.
        return acb.dft(H+H[-2:0:-1],inverse=True)[:n+1]
    vals=[sample(k) for k in range(count//2+1)]
    out=[[] for _ in range(count)]
    for j,v in enumerate(zip(*vals,strict=True)):
        # Real Taylor coefficients, cosine series. Reflect in amplitude.
        coeff=acb.dft(list(v)+[x.conjugate() for x in v[-2:0:-1]])
        for k,c in enumerate(coeff):
            need(c.imag.contains(0),"Fourier symmetry")
            out[k].append(c.real*(1 if j in (0,n) else 2)/count)
    return out


def high(x):
    return str(-(-directed(x)*10**62//1))+"e-62"


def localize(raw, low, n=8192):
    L,_,Y,*_=inputs(raw,"pred")
    E=at_end(Y)
    factor=arb(0,ball("2e-9").upper()).exp()
    prices=[]
    for l,y in zip(angular(L,n),angular(Y,n),strict=True):
        image=y/E*factor
        a=max(0,int((image.lower()*2**48).floor().unique_fmpz()))
        b=min(2**48,int((image.upper()*2**48).ceil().unique_fmpz()))
        need(a<=b and l>ball(".218"),"nominal weight")
        prices.append(1/(l*l*cell_weight(WEIGHT,a,b)))
    def price(row):
        bounds=angular({(0,0):row},n)
        return max((abs(x)*c).upper() for x,c in zip(bounds,prices,strict=True))
    return list(map(price,low))


def certify(raw,stage,preview=False,clock=None):
    ctx.prec=640
    fields=series(raw,stage,clock)
    d,count,n=(32,48,2048) if stage=="pred" else (8,64,2048)
    rho=arb(9)/8
    B=bound_H(fields,arb(d),arb(1))
    C=bound_H(fields,arb(1),rho)
    # Interpolate the angle first and then u. The interpolation
    # operator in u has norm at most count in the sup norm.
    tail=2*B/(d**count*(1-arb(1)/d))+4*count*C/(rho**n*(1-1/rho))
    if preview:
        print(stage,B,C,tail)
        return
    need(tail<ball("1e-36" if stage=="pred" else "1e-24"),"Fourier tail")
    rows=sampled(fields,count,n)
    vals=[sum(map(abs,row)) for row in rows]
    scale=41/ball(".218")**2
    if stage=="pred":
        weighted=localize(raw,rows[:4])+[scale*sum(vals[4:])]
        weighted[0]+=scale*tail
    else:
        weighted=[scale*(tail+sum(vals))]
    return dict(count=count,angles=2*n,d=d,rho="9/8",phase_cap=high(B),angle_cap=high(C),
                tail=high(tail),orders=list(map(high,vals)),weighted=list(map(high,weighted)))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("raw",type=Path)
    ap.add_argument("stage",choices=("pred","cut"))
    ap.add_argument("--preview",action="store_true")
    a=ap.parse_args()
    result=certify(a.raw,a.stage,a.preview)
    if result:print(json.dumps(result,indent=2))
