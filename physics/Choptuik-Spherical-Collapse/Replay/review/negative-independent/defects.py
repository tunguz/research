"""From integer trial nodes and the nodal calculation to continuum defect prices.

No flow checker or solver is imported. All phase and time-face operations
are on integers or rational numbers. See defects.md for the mathematical rules.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from itertools import zip_longest
from pathlib import Path
from math import comb, factorial, lcm
import gzip
import json
import multiprocessing

BASE = Path(__file__).resolve().parents[2]
RAW = BASE / "tmp"
R = F("3.63e-6")
OFF = F("2e-25")
EDGES = [15,20,24,32,48,64,96,128,192,256,384,512,768,1024,1536]
SCHEDULE = {"pred":129, "cut":129, "prefix":120,
            **{str(i): 320 if i<3 else 275 if i<5 else 230 for i in range(14)}}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def dec(x):
    k = -(-x*10**80//1)
    require(k >= 0, "negative norm")
    return str(k)+"e-80" if k else "0"


def locations(name, slab):
    if name == "pred":
        return [f"stage4-shape/lin/{i}/{slab:03}.gz" for i in range(-2,3)]
    if name in ("cut","prefix"):
        return [f"stage4-late/{-453000000*i}/{int(name=='prefix')}/{slab:04}.gz" for i in range(9)]
    return [f"stage4-negative/{name}/{i}/{slab:04}.gz" for i in range(9)]


def conv(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def cardinals(nodes):
    rows = []
    for x in nodes:
        c = [F(1)]
        for y in nodes:
            if y != x:
                c = conv(c,[-y/(x-y),1/(x-y)])
        rows.append(c)
    den = lcm(*(x.denominator for row in rows for x in row))
    cols = [[int(x*den) for x in row] for row in zip(*rows)]
    for i in range(len(nodes)):
        require([dot(r,[x**i for x in nodes]) for r in cols] ==
                [int(i==j)*den for j in range(len(nodes))], "cardinal identity")
    return cols, den


NODES = [F(i,4) for i in range(-4,5)]
ORD = cardinals(NODES)
STEN = cardinals(list(map(F,range(-2,3))))
DIV = cardinals(NODES[1:])


def bernstein(c, cells):
    # On [a,a+2/cells] homogenize x=(a+b u)/(1+u), scale by cells^n.
    n = len(c)-1
    d = lcm(*(x.denominator for x in c))
    v = [int(x*d)*cells**(n-i) for i,x in enumerate(c)]
    unit = factorial(n)
    wt = [unit//comb(n,i) for i in range(n+1)]
    def row(a):
        b = a+2
        terms = [v[-1]]
        for i in range(1,n+1):
            val = v[n-i]
            terms = [a*x+b*y+val*comb(i,j) for j,(x,y) in
                     enumerate(zip(terms+[0],[0]+terms))]
        return [abs(z)*w for z,w in zip(terms,wt)]
    return [z for a in range(-cells,cells,2) for z in row(a)], unit*d*cells**n


def constants():
    for (matrix,d),bound in [(ORD,F("10.976")),(DIV,F(255))]:
        test = [bernstein([F(z,d) for z in row],128) for row in zip(*matrix)]
        den = lcm(*(D for _,D in test))
        require(max(map(sum,zip(*[[x*(den//D) for x in a] for a,D in test])))<=den*bound,
                "Lebesgue bound")
    matrix,d = ORD
    out = []
    for j in range(9,65):
        row = [-dot(r,[x**j for x in NODES])/d for r in matrix]+[F(0)]*(j-9)+[F(1)]
        a,D = bernstein(row,64)
        out.append(F(max(a),D))
    require(max(out)<F(".588"), "alias defect")
    return out


def get_profile(name):
    p = BASE/"plan/centre_cone/results"/("bondi_stage4_"+name+".json")
    return json.loads(p.read_bytes())


def wave(d):
    # 2N+y N_y = 2N+(1+x) N_x, x=2y-1.
    n = d["n_chebyshev"]
    den = d["denominator"] if "denominator" in d else 1<<d["bits"]
    t = [0]*(len(n)+1)
    for i in range(len(n)-1,0,-1):
        t[i-1] = t[i+1]+2*i*n[i]
    t[0] //= 2
    return [F(4*x+2*t[i]+(t[i-1] if i else 0)+t[i+1]+(t[0] if i==1 else 0),2*den)
            for i,x in enumerate(n)]


def profiles():
    bg = get_profile("ray_initial")
    return list(zip_longest([F(x,1<<bg["bits"]) for x in bg["rt_w"]],
                            wave(get_profile("refined_mode")),wave(get_profile("quadratic_profile")),
                            fillvalue=0))


def face(p, right):
    weights = [1 if right or not j%2 else -1 for j in range(len(p))]
    return [dot(r,weights) for r in zip_longest(*p,fillvalue=0)]


def nodal(name,j):
    rows, norms = [], []
    for path in locations(name,j):
        raw = gzip.decompress((RAW/path).read_bytes())
        h, num, den, key, vals = INPUT[path]
        require((h,F(num,den)) == ((250,1) if name in ("cut","pred") else
                (500,1 if name=="prefix" else 4)), "node speed")
        require(sha256(raw).hexdigest() == key, path)
        fields = json.loads(raw)
        require(len(fields)==7 and len(vals)==7 and
                all(0<len(poly)<=(24 if name=="pred" else 17) and
                    all(0<len(r)<=(273 if name=="pred" else 193) and
                        all(type(z) is int for z in r) for r in poly) for poly in fields),
                "field dimensions")
        rows.append(fields)
        norm=[F(a,b) for a,b in vals]
        require(min(norm)>=0, "negative nodal norm")
        norms.append(norm)
    return rows,norms


def transform(weights,cols):
    # Rows of a short integer matrix times a very wide integer matrix.
    if len(weights)==9:
        a,b,c,d,e,f,g,h,i = weights
        return [a*j+b*k+c*l+d*m+e*n+f*o+g*p+h*q+i*r for j,k,l,m,n,o,p,q,r in cols]
    a,b,c,d,e=weights
    return [a*j+b*k+c*l+d*m+e*n for j,k,l,m,n in cols]


def masses(rows,shape):
    matrix,den = STEN if shape else ORD
    den <<= 164 if shape else 104
    out = [[0]*len(rows) for j in range(8)]
    for f in range(7):
        lengths = [max(map(len,sl)) for sl in zip_longest(*(row[f] for row in rows),fillvalue=[])]
        packed = []
        for row in rows:
            fields = row[f]+[[]]*(len(lengths)-len(row[f]))
            packed.append([z for r,n in zip(fields,lengths) for z in r+[0]*(n-len(r))])
        cols = list(zip(*packed,strict=True))
        for j,weights in enumerate(matrix):
            w = transform(weights,cols)
            out[f][j] = sum(map(abs,w))
            if f==0:
                lo = 0
                for n in lengths:
                    out[7][j] += abs(sum(w[lo:lo+n:2])-sum(w[lo+1:lo+n:2]))
                    lo += n
    return [[F(x<<(27*i if shape else 0),den) for i,x in enumerate(row)] for row in out]


def majorants(mass):
    L,M,W,K,N,G,D,C = range(8)
    ds = lcm(*(x.denominator for row in mass for x in row))
    # Compute nonnegative products over a common grid. No fractional
    # operations in the inner convolutions.
    fields = [[int(x*ds) for x in row] for row in mass]
    def mul(*f):
        v=[1]
        for k in f:
            v=conv(v,fields[k])
        return [z*ds**(8-len(f)) for z in v]
    def add(a,b,x=1,y=1):
        return [x*i+y*j for i,j in zip_longest(a,b,fillvalue=0)]
    KLNNG = K,L,N,N,G
    products = [[0],mul(L,W),add(mul(K,K,N),mul(K,W),2,1),
                mul(*KLNNG),add(mul(K,K,D),mul(K,*KLNNG),3,2),
                mul(C,L,D),add(mul(C,L,N,*KLNNG),mul(C,L,N,L,D),2,3)]
    return [[F(z,ds**8*scale) for z in row] for row,scale in zip(products,[1,1,2,1,3,1,1])]


def jumps(name,j,rows):
    if j:
        return [[face(z[f],True) for f in range(2)] for z in nodal(name,j-1)[0]]
    if name=="prefix":
        return [[[1<<104],json.loads((RAW/f"stage4-late/{-453000000*i}/cut.json").read_bytes())[1]]
                for i in range(9)]
    if name=="cut":
        return [[face(z[f],False) for f in range(2)] for z in rows]
    require(name.isdigit(),"suffix group")
    a,b=EDGES[int(name):int(name)+2]
    tail = [[face(z[f],True) for f in range(2)] for z in nodal("prefix",119)[0]]
    out = []
    for k in range(9):
        xi = F(8*a+(b-a)*k,8*64*12)-1
        m,d = ORD
        r = [dot(c,[xi**j for j in range(9)])/d for c in zip(*m)]
        out.append([[dot(r,t) for t in zip_longest(*(v[f] for v in tail),fillvalue=0)]
                    for f in range(2)])
    return out


def ordinary(name,j,rows,norms,terms):
    traces = jumps(name,j,rows)
    for cost,data,ref in zip(norms,rows,traces):
        cost.extend(F(sum(abs(x-y) for x,y in
                  zip_longest(face(data[f],False),ref[f],fillvalue=0)),1<<104) for f in range(2))
    lam = F("10.976")
    budget = [lam*max(r[i] for r in norms) for i in range(9)]+[0,0]
    if name=="cut" and j<3:
        for f,slot in [(6,9),(8,10)]:
            budget[f]=lam*norms[0][f]
            budget[slot]=255*max(F(8,i)*norms[i][f] for i in range(1,9))
    if name.isdigit():
        budget[5] /= 4
        budget[6] /= 4
    # Speed is constant on each negative chart. Only the nodal
    # transport rows contain the extra speed multiplier.
    for i,c in enumerate(terms):
        budget[i]+=sum(x*y for x,y in zip(c[9:],ALIAS))
    return list(map(dec,budget))


def shape(j,rows,norms,terms):
    m,d=STEN
    h=F(1,1<<27)
    # Remainder vectors for X^k on -2,-1,0,1,2.
    carry = [[int(j==i) for j in range(5)] for i in range(5)]
    for k in range(5,33):
        carry.append([5*x-4*y for x,y in zip(carry[k-2],carry[k-4])])
    layers = []
    for i in range(5):
        errors = []
        for f,c in enumerate(terms):
            y = sum(abs(x)*v[f] for x,v in zip(m[i],norms))/(d*h**i)
            y+=sum(abs(carry[k][i])*h**(k-i)*c[k] for k in range(5,len(c)))
            errors.append(y)
        layers.append(errors)
    prev=nodal("pred",j-1)[0] if j else None
    for f in range(2):
        deltas=[]
        for k,row in enumerate(rows):
            p=face(row[f],False)
            ref=face(prev[k][f],True) if prev else []
            deltas.append([x-y for x,y in zip_longest(p,ref,fillvalue=0)])
        goal = [(F(1),0,0)] if not f else PROFILES
        for i,price in enumerate(layers):
            actual=[F(dot(m[i],c),d*(1<<164)*h**i) for c in zip_longest(*deltas,fillvalue=0)]
            expect=[x[i] for x in goal] if not j and i<3 else []
            price.append(sum(abs(x-y) for x,y in zip_longest(actual,expect,fillvalue=0)))
    a,b=layers[:2]
    c=[sum(layers[k][f]*R**(k-2) for k in range(2,5)) for f in range(9)]
    for f,row in enumerate(terms):
        c[f]+=sum(x*R**(k-2) for k,x in enumerate(row) if k>=5)
    nominal = [(x/OFF + y/F("8e-13")+z)*(R*R+OFF) for x,y,z in zip(a,b,c)]
    return list(map(dec,nominal+[0,0])),[list(map(dec,row)) for row in (a,b,c)]


def calc(arg):
    name,j=arg
    rows,norms=nodal(name,j)
    mass=masses(rows,name=="pred")
    terms=majorants(mass)
    if name=="pred":
        v,group=shape(j,rows,norms,terms)
        return name,j,v,group,[list(map(dec,row)) for row in mass]
    return name,j,ordinary(name,j,rows,norms,terms),None,None


def radial_bound(r,n=4096):
    # Exact integer Chebyshev recurrence on the dyadic lattice.
    d=lcm(*(x.denominator for x in r))
    c=[int(a*d) for a in r]
    while c and not c[-1]: c.pop()
    if not c: return [0]*n
    b=n//2
    den=d*b**(len(c)-1)
    def vertex(x):
        p,q=1,x
        val=c[0]*b**(len(c)-1)
        for i in range(1,len(c)):
            val+=c[i]*q*b**(len(c)-1-i)
            p,q=q,2*x*q-b*b*p
        return abs(F(val,den))
    v=[vertex(i-b) for i in range(n+1)]
    A=sum(j*j*(j*j-1)*abs(x) for j,x in enumerate(c))
    B=sum(j*j*abs(x) for j,x in enumerate(c))
    whole=F(A,d*6*n*n)
    return [max(v[i:i+2])+min(whole,F(B,4*d*(b*b-a*a)) if a<b else whole)
            for i in range(n) for a in [max(abs(i-b),abs(i+1-b))]]


def launch():
    # The reference entering the signed return uses theta=i/8.
    fields=nodal("cut",0)[0]
    out=[]
    for f in range(2):
        samples=[]
        for i,row in enumerate(fields):
            t=F("-0.0003624")*i/8
            goal=[F(1)] if f==0 else [x+t*y+t*t*z for x,y,z in PROFILES]
            current=face(row[f],False)
            samples.append([F(v,1<<104)-w for v,w in zip_longest(current,goal,fillvalue=0)])
        c=samples[0]
        slopes=[[F(8,i)*(x-y) for x,y in zip_longest(r,c,fillvalue=0)]
                for i,r in enumerate(samples[1:],1)]
        mx,D=DIV
        q=[[dot(row,s)/D for s in zip_longest(*slopes,fillvalue=0)] for row in mx]
        linear=radial_bound(q[0])
        rem=sum(abs(x) for r in q[1:] for x in r)
        out.append((radial_bound(c),[x+rem for x in linear]))
    (a,b),(c,d)=out
    floor=1-max(a)-max(b)
    require(floor>0,"launch log")
    return [list(map(dec,x)) for x in ([v/floor for v in a],c,[v/floor for v in b],d)]


def read(input_dir):
    data={}
    need={path for name,n in SCHEDULE.items() for j in range(n) for path in locations(name,j)}
    for f in input_dir:
        with f.open() as src:
            for line in src:
                a=json.loads(line)
                require(len(a)==6 and a[0] in need,"unexpected node")
                require(a[0] not in data,"duplicate node")
                data[a[0]]=a[1:6]
    require(data.keys()==need,"missing node")
    return data


def main():
    global RAW, PROFILES, INPUT, ALIAS
    ap=ArgumentParser()
    ap.add_argument("out",type=Path)
    ap.add_argument("nodes",nargs="+",type=Path)
    ap.add_argument("--raw",type=Path,default=RAW)
    ap.add_argument("--jobs",type=int,default=12)
    opts=ap.parse_args()
    RAW=opts.raw
    PROFILES=profiles()
    INPUT=read(opts.nodes)
    ALIAS=constants()
    work=[(name,j) for name,n in SCHEDULE.items() for j in range(n)]
    result={name:[None]*n for name,n in SCHEDULE.items()}
    result.update(shape=[None]*129,mass=[None]*129)
    print(f"{len(INPUT)} raw nodes. {len(work)} polynomial slabs.",flush=True)
    with multiprocessing.get_context("fork").Pool(opts.jobs) as pool:
        for i,(name,j,cost,shape_rows,mass) in enumerate(pool.imap(calc,work,chunksize=3)):
            result[name][j]=cost
            if shape_rows:
                result["shape"][j],result["mass"][j]=shape_rows,mass
            if i%200==0: print(i,name,j,flush=True)
    result["launch"]=launch()
    write=opts.out.with_suffix(".partial")
    write.write_text(json.dumps(result,separators=(",",":"))+"\n")
    write.replace(opts.out)
    print("Wrote",opts.out,flush=True)


if __name__=="__main__":
    main()
