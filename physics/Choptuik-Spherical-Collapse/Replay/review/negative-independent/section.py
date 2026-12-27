"""Independent response of the negative moving sections to terminal errors."""
from pathlib import Path
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import accumulate
from math import comb, isfinite
from bisect import bisect_left, bisect_right
import gzip, json, struct
from flint import acb, arb, arb_mat, fmpq_mat, ctx

ROOT = Path(__file__).resolve().parents[2]
AMPLITUDE = Q("3.63e-6")
MULTIPLIER = Q("100.15346556405219474910905")
WINDOW = {"pred":(".513137",".5131432"), "cut":(".51313",".51344")}


def need(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def ball(q):
    return arb(str(q))


def directed(x, up=True):
    need(x.is_finite(), "nonfinite upper bound")
    m, e = (x.upper() if up else x.lower()).man_exp()
    return int(m)*Q(2)**int(e)


def decimal(x, up=True):
    z = directed(x, up)*10**40
    q = -(-z//1) if up else z//1
    return str(q)+"e-40"


def matrix(coords):
    # Exact normalized Vandermonde inversion at the physical nodes.
    n = len(coords)
    from flint import fmpq
    return arb_mat(fmpq_mat([[fmpq(str(x**i)) for i in range(n)] for x in coords]).inv())


def derivative(row):
    # d/dy, x = 2y - 1.
    d = [arb(0) for _ in range(len(row)+1)]
    for i in range(len(row)-1, 0, -1):
        d[i-1] = d[i+1] + 4*i*row[i]
    d[0] /= 2
    return d[:-1]


def integrate(row):
    d = [arb(0) for _ in range(len(row)+1)]
    for i, c in enumerate(row):
        d[i+1] += c/(4*(i+1)) if i else c/2
        if i>1:
            d[i-1] -= c/(4*(i-1))
    d[0] = -sum(x*(-1)**i for i,x in enumerate(d))
    return d


def pred_target():
    def source(name):
        f = ROOT/"plan/centre_cone/results"/f"bondi_stage4_{name}.json"
        j = json.loads(f.read_bytes())
        den = j.get("denominator", 1<<j.get("bits",0))
        return [arb(x)/den for x in j.get("rt_w",j.get("n_chebyshev"))]
    def apply(row):
        out = [2*c for c in row]+[arb(0)]
        for j,c in enumerate(derivative(row)):
            out[j]+=c/2
            out[j+1]+=c/4
            out[abs(j-1)]+=c/4
        return out
    u = ball(MULTIPLIER*AMPLITUDE)
    g = [source("ray_initial"),apply(source("refined_mode")),apply(source("quadratic_profile"))]
    return {(i,0):[x*u**i for x in derivative(row)] for i,row in enumerate(g)}


def inputs(raw, stage):
    left,right=map(Q,WINDOW[stage])
    t0,t1=(left+right)*250-257,(right-left)*250
    if stage=="pred":
        idx = range(-2,3)
        nodes=[raw/f"stage4-shape/lin/{i}/128.gz" for i in idx]
        phase=matrix([Q(i,2**27)/AMPLITUDE for i in idx])
        scale=arb((1,-164))
        target=pred_target()
    else:
        dirs=[raw/f"stage4-late/{-453000000*i}" for i in range(9)]
        nodes=[d/"0/0128.gz" for d in dirs]
        phase=matrix([Q(i,4)-1 for i in range(9)])
        scale=arb((1,-104))
        cuts=[json.loads((d/"cut.json").read_bytes()) for d in dirs]
        times=(phase*arb_mat([[j[0]] for j in cuts])*arb((1,-88))).entries()
        proposed=times[0]+arb(0,sum(map(abs,times[1:])).upper())
        need(proposed>ball(".51313999") and proposed<ball(".51342871"),"cut times")
        wave=[j[1] for j in cuts]
        target={(i,0):derivative(row) for i,row in enumerate((phase*arb_mat(wave)*scale).tolist())}
    charts=[]
    for f in nodes:
        with gzip.open(f) as stream:
            charts.append(json.load(stream))
    nt=max(len(h[i]) for h in charts for i in (0,1))
    nr=max(len(r) for h in charts for i in (0,1) for r in h[i])
    # z = t0 + t1*u, -1<=u<=1; retain the whole time window.
    shift=arb_mat([[ball(comb(k,j)*t0**(k-j)*t1**j) if k>=j else 0
                    for k in range(nt)] for j in range(nt)])
    def field(i):
        data=[]
        for chart in charts:
            rows=chart[i]
            z=[row+[0]*(nr-len(row)) for row in rows]+[[0]*nr]*(nt-len(rows))
            data.append((shift*arb_mat(z)).entries())
        result=(phase*arb_mat(data)*scale).tolist()
        return {(j,k):row[k*nr:(k+1)*nr] for j,row in enumerate(result) for k in range(nt)}
    def time_deriv(F):
        return {(j,k-1):[v*ball(k*500/t1) for v in row] for (j,k),row in F.items() if k}
    L,M=field(0),field(1)
    Y={key:integrate(row) for key,row in L.items()}
    return L,M,Y,time_deriv(L),time_deriv(M),time_deriv(Y),target


def at_end(F):
    v={p:sum(row) for p,row in F.items()}
    return v[0,0]+arb(0,sum(abs(x) for p,x in v.items() if p!=(0,0)).upper())


def angular(F,n):
    # y=(1-cos(pi*i/n))/2. The DFT's real part gives the signed Chebyshev sum.
    tail=arb(0)
    for (p,q),row in F.items():
        if p+q>2:
            tail+=sum(map(abs,row))
            continue
        need(len(row)<n,"DFT degree")
        chord=(arb.pi()/n)**2*sum(j*j*abs(x) for j,x in enumerate(row))/8
        tail+=chord
        vals=acb.dft([(-1)**j*v for j,v in enumerate(row)]+[0]*(2*n-len(row)))
        if p==q==0:
            base=[x.real.union(y.real) for x,y in zip(vals[:n],vals[1:n+1])]
            spread=[arb(0)]*n
        else:
            for i in range(n):
                spread[i]+=vals[i].real.abs_upper().max(vals[i+1].real.abs_upper())
    return [b+arb(0,(t+tail).upper()) for b,t in zip(base,spread,strict=True)]


def columns(work,stage):
    names=("forcing","input") if stage=="pred" else ("constant","normalized","input")
    data=(work/(stage+".end")).read_bytes()
    need(len(data)==len(names)*1025*16,"response size")
    out={}
    budget=Q(0)
    for i,name in enumerate(names):
        scale=1 if name!="forcing" else ball(AMPLITUDE**2+Q("2e-25"))
        block=list(struct.iter_unpack("<dd",data[i*16400:(i+1)*16400]))
        for j in (0,1):
            need(all(isfinite(r[j]) and 0<=r[j]<=block[0][j] for r in block),"response sign or peak")
        # Before dividing the predecessor by its normalization, this
        # coefficient at maximal amplitude is at most one.
        budget+=Q(max(block[0]))*(Q("1e-11") if name=="input" else 1)
        out[name]=[(arb(z)/scale,arb(m)/scale) for z,m in block[1:]]
    need(budget<Q("1e-9"),"terminal tube")
    return out


def cell_weight(weights, lo, hi):
    # Integer coordinates in units of 2^-48, exact linear interpolation.
    step=1<<41
    def val(x):
        i=min(127,x//step)
        rem=x-step*i
        return weights[i]*(step-rem)+weights[i+1]*rem
    v=min(val(lo),val(hi))
    for i in range(lo//step+1,hi//step+1):
        v=min(v,weights[i]*step)
    return arb(v)/(step*10000)


def section(raw, work, stage, n):
    L,M,Y,Lt,Mt,Yt,T=inputs(raw,stage)
    E,Et=at_end(Y),at_end(Yt)
    speed=1-Et/E
    need(speed>ball("3.30") and E>ball(".298"),"clock")
    cols=columns(work,stage)
    weights=json.loads((ROOT/"review/escape-independent/weight.json").read_bytes())
    need(len(weights)==129 and min(weights)>0,"weight")
    ls,ms,ys,lts,mts,yts,dg=[angular(F,n) for F in (L,M,Y,Lt,Mt,Yt,T)]
    need(all(l>ball(".218") for l in ls),"density")
    def low(x):return max(0,int((x.lower()*2**48).floor().unique_fmpz()))
    def high(x):return min(2**48,int((x.upper()*2**48).ceil().unique_fmpz()))
    grid=[(1-(arb(i)/n).cos_pi())/2 for i in range(n+1)]
    le,ri=list(map(low,grid)),list(map(high,grid))
    need(all(a<b for a,b in zip(ri,le[1:])),"grid order")
    one=arb(1)
    err=arb(0,ball("1e-9").upper())
    factor=err.exp()
    Eb=E*factor
    interp=[]
    clock=arb(0)
    for l,m,y,lt,mt,yt in zip(ls,ms,ys,lts,mts,yts,strict=True):
        X=y/E
        Xb=X*factor*factor
        xlo,xhi=low(Xb),high(Xb)
        first=max(0,bisect_left(ri,xlo)-1)
        last=min(n-1,bisect_right(le,xhi)-1)
        need(xlo<=xhi and first<=last,"target cover")
        gp=dg[first]
        for k in range(first+1,last+1): gp=gp.union(dg[k])
        wt=cell_weight(weights,xlo,xhi)
        w=E*m/l**2
        wtau=(Et*m+E*mt)/l**2-2*w*lt/l
        Xtau=(yt-X*Et)/E
        f=(wtau+gp*Xtau)/speed
        clock=clock.max(f.abs_upper()/wt)
        lp=l*factor
        A=Eb/lp**2
        W=A*(m+err)
        interp.append(((2*W).abs_upper()/wt,A.upper()/wt,
                       (W+f+(one-Xb)*gp).abs_upper()/(wt*Eb),
                       (W+f-Xb*gp).abs_upper()/(wt*Eb),lp.upper()))
    gains={}
    for name,col in cols.items():
        z,m,mass=[],[],[]
        for i in range(n):
            a=max(0,(le[i]-1)//2**38)
            b=min(1023,ri[i+1]//2**38)
            u,v=col[a]
            for j in range(a+1,b+1):
                u,v=u.max(col[j][0]),v.max(col[j][1])
            z.append(u);m.append(v)
            mass.append((grid[i+1]-grid[i])*interp[i][-1]*u)
        highsum=list(accumulate(mass[::-1]))[::-1]
        G=arb(0)
        for (c,d,p,q,_),u,v,h,k in zip(interp,z,m,accumulate(mass),highsum,strict=True):
            G=G.max(c*u+d*v+p*h+q*k)
        gains[name]=decimal(G)
    return {"gain":gains,"clock_gain":decimal(clock),
            "guards":{"window":WINDOW[stage],"L_min":decimal(min(l.lower() for l in ls),False),
                      "E_min":decimal(E,False),"speed":decimal(speed,False)}}


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("raw", type=Path)
    p.add_argument("work", type=Path)
    p.add_argument("--cells",type=int,default=16384)
    args=p.parse_args()
    need(512<=args.cells<=131072,"grid")
    ctx.prec=160
    print(json.dumps({stage:section(args.raw,args.work,stage,args.cells)
                      for stage in ("pred","cut")},indent=2))
