"""Run independent sweeps from the fresh defect and range calculations."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import itertools
import json
import math
from pathlib import Path
import struct
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WORK = ROOT/"tmp/negative-independent"
A = Q("3.63e-14")
R = Q("3.63e-6")
PD = R*R+Q("2e-25")
# Use one polynomial budget instead of a fitted list of launch prices.
EDGES = [Q(x,64) for x in (15,20,24,32,48,64,96,128,192,256,384,512,768,1024,1536)]
BUDGETS = [Q("6e-12")*(1+x+x*x) for x in EDGES[1:]]
WEIGHT = json.loads((ROOT/"review/escape-independent/weight.json").read_bytes())
SIZES = [320]*3+[275]*2+[230]*9


def need(ok, message):
    if not ok:
        raise ValueError(message)


def up(value):
    a = Q(value)
    f = float(a)
    if f < a:
        f = math.nextafter(f, math.inf)
    need(math.isfinite(f) and f >= a >= 0, "bad radius")
    return f


def pack(values):
    vals = list(map(up,values))
    return struct.pack("<%dd"%len(vals),*vals)


def polygon(n):
    need(len(WEIGHT)==129 and min(WEIGHT)*41>10000 and max(WEIGHT)<5300 and
         max(128*abs(x-y) for x,y in itertools.pairwise(WEIGHT))<680000 and n%128==0,"polygon")
    k=n//128
    a,b=WEIGHT[:-1],WEIGHT[1:]
    v=[(k-i)*x+i*y for x,y in zip(a,b) for i in range(k)]+[k*b[-1]]
    return [Q(max(x,y),k*10000) for x,y in itertools.pairwise(v)]


def decode(path,width):
    return list(struct.iter_unpack(f"<{width}d",path.read_bytes()))


def unsigned(p):
    # Return the seven nonnegative product majorants with polynomial degree <=32.
    l,m,w,k,n,g,d,c=range(8)
    def mul(*ids):
        u=[1]
        for j in ids:
            z=[0]*(len(u)+4)
            for a,x in enumerate(u):
                for b,y in enumerate(p[j]):
                    z[a+b]+=x*y
            u=z
        return u+[0]*(33-len(u))
    def add(x,y,a=1,b=1):
        return [a*i+b*j for i,j in zip(x,y,strict=True)]
    return [[0]*33,mul(l,w),add(mul(k,k,n),mul(k,w),1,Q(1,2)),mul(k,l,n,n,g),
            add(mul(k,k,d),mul(k,k,l,g,n,n),1,Q(2,3)),mul(c,l,d),
            add(mul(c,l,n,k,l,g,n,n),mul(c,l,n,l,d),2,3)]


def corrected(mode,d,folder,split):
    def corr(name):
        b=decode(folder/(name+".trace"),25)
        need(len(b)==129*split,"correction trace")
        return [[Q(max(row[17+j] for row in b[i:i+split])) for j in range(8)]
                for i in range(0,len(b),split)]
    e0=corr("zero") if mode!="zero" else None
    e1=corr("first") if mode=="small" else None
    for i,(triple,fields) in enumerate(zip(d["shape"],d["mass"],strict=True)):
        if mode=="zero":
            yield triple[0]+[0,0], [0]*8
            continue
        p=[list(map(Q,row)) for row in fields]
        old=unsigned(p)
        for f,row in enumerate(p):
            row[0]+=e0[i][f]
            if mode=="small":
                row[1]+=e1[i][f]
        new=unsigned(p)
        price=list(map(Q,triple[1 if mode=="first" else 2]))
        if mode=="small":
            price=[a*A*A for a in price]
        for k,(x,y) in enumerate(zip(new,old,strict=True)):
            price[k]+=x[1]-y[1] if mode=="first" else sum((x[j]-y[j])*A**j for j in range(2,33))
        halo=e0[i] if mode=="first" else [
            e0[i][f]+sum(row[j]*A**j for j in range(1,5)) for f,row in enumerate(p)]
        yield price+[0,0],halo


def plan(d,folder,mode,group,split):
    late=mode in ("prefix","suffix")
    o=2048 if late else 4096
    zero=[0]*o
    wt=polygon(o)
    def vector(z,m,scale=1):
        return pack([scale])+pack(itertools.chain.from_iterable(zip(z,m,strict=True)))
    buf=bytearray(pack([0 if late else Q("1.1e-9") if mode=="base" else Q("1e-9")]))
    if late:
        budget=BUDGETS[group]
        buf+=vector(zero,[budget*u for u in wt] if mode=="prefix" else zero)
    elif mode in ("zero","first"):
        buf+=vector(zero,[Q("2e-39")]*o if mode=="zero" else [Q("1.85e-17")*105*u for u in wt])
    elif mode in ("pred","small"):
        buf+=vector(zero,zero)+vector(zero,wt,Q("1e-11"))
    else:
        a,b,c,x=d["launch"]
        need(len(a)==len(b)==len(c)==len(x)==o,"launch size")
        buf+=vector(a,b)
        if mode=="base":
            buf+=vector(zero,wt,Q("8.2e-38"))+vector(zero,zero,0)
        else:
            need(mode=="cut","mode")
            buf+=vector(c,x)+vector(zero,wt,Q("1e-11"))
    key=str(group) if mode=="suffix" else "cut" if mode=="base" else mode
    rows=corrected(mode,d,folder,split) if mode in ("zero","first","small") else (
        (row,[0]*8) for row in d[key])
    count=0
    for prices,pad in rows:
        need(len(prices)==11 and len(pad)==8,"shape")
        buf+=pack(prices+pad)
        count+=1
    need(count==(120 if mode=="prefix" else SIZES[group] if mode=="suffix" else 129),"slab count")
    return buf,count


def build(work):
    subprocess.run(["clang++","-std=c++20","-O3","-Wall","-Wextra","-fno-fast-math",
                    "-ffp-contract=off","-frounding-math",str(HERE/"integrate.cpp"),
                    "-o",str(work/"integrate")],check=True)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--work",type=Path,default=WORK)
    parser.add_argument("--out",default="sweeps")
    parser.add_argument("--jobs",type=int,default=16)
    args=parser.parse_args()
    work=args.work
    d=json.loads((work/"defects.json").read_bytes())
    folder=work/args.out
    folder.mkdir(exist_ok=False)
    build(work)
    start=time.monotonic()
    def run(name):
        g=-1
        if name.startswith("g"):
            g=int(name[1:].split("b")[0])
            kind="suffix"
        elif name.startswith("p") and name!="pred":
            g=int(name[1:])
            kind="prefix"
        else:
            kind=name
        split=2 if kind=="prefix" else 4 if kind=="suffix" else 16
        data,n=plan(d,folder,kind,g,split)
        key="central" if kind in ("zero","first","small") else name
        st=folder/name
        st.with_suffix(".plan").write_bytes(data)
        cmd=[work/"integrate",kind,work/"ranges"/(key+".bin"),st.with_suffix(".plan"),st,
             str(n),str(split),folder/f"p{g}.state" if kind=="suffix" else "-"]
        subprocess.run(cmd,check=True)
        print(f"{time.monotonic()-start:.2f}s {name} closed",flush=True)
    def early():
        for name in ["zero","first","small"]:run(name)
    def job(name):
        if name=="aux":early()
        else:run(name)
    with ThreadPoolExecutor(args.jobs) as pool:
        tasks=[pool.submit(job,k) for k in ("pred","cut","base","aux")]
        list(pool.map(run,[f"p{i}" for i in range(14)]))
        list(pool.map(run,[f"g{i}b{j}" for i in range(14) for j in range(8)]))
        for f in tasks:f.result()
    (folder/"complete").write_text("132 comparisons\n")


if __name__=="__main__":
    main()
