"""Check the raw shape candidates as independent, base/linear polynomial witnesses."""
import argparse
import gzip
import hashlib
import json
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal, localcontext
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
RAW = ROOT / "tmp/stage4-shape/lin"
SCALE = 10**70
UNIT = 3 << 222
MAX_X, MAX_Y = 36, 352
BACKEND = "decimal"


def set_backend(name):
    global BACKEND
    if name not in ("decimal", "flint"):
        raise ValueError(name)
    BACKEND = name


def convolution(p, q):
    """Exact 1D signed convolution, including leading zeros."""
    trim(p)
    trim(q)
    if not p or not q:
        return []
    if BACKEND == "flint":
        from flint import fmpz_poly
        return list(map(int, (fmpz_poly(p)*fmpz_poly(q)).coeffs()))
    cap = sum(map(abs,p))*sum(map(abs,q))
    h = 10**len(str(cap))
    s = str(h)
    w = len(s)
    length = len(p) + len(q) - 1
    with localcontext() as ctx:
        ctx.prec = ctx.Emax = w*(length+3)
        for signal in ctx.traps:
            ctx.traps[signal] = True

        def pack(values):
            digits = ''.join(str(z+h).zfill(w) for z in values)
            return Decimal(digits) - Decimal(s*len(values))

        encoded = pack(p)*pack(q) + Decimal(s*length)
        digits = format(encoded, 'f').zfill(w*length)
    if len(digits) != w*length or not digits.isdigit():
        raise ArithmeticError("decimal block length")
    result = [int(digits[i:i+w])-h for i in range(0,len(digits),w)]
    if max(map(abs,result)) > cap:
        raise ArithmeticError("convolution overflow")
    return result


def ceildiv(a, b):
    return -((-a)//b)


def trim(r):
    while r and r[-1] == 0:
        r.pop()
    return r


class Series:
    """Rows of time powers, storing the nonnegative half of a symmetric Laurent series."""
    __slots__ = "rows", "err", "deg", "mass"

    def __init__(self, rows, err=0, deg=0):
        while rows and not rows[-1]:
            rows.pop()
        self.rows = rows
        self.err = err
        self.mass = sum(2*sum(map(abs, r))-abs(r[0]) for r in rows if r)
        self.deg = max(deg, max(map(len, rows), default=0)-1)

    def __add__(self, other):
        a, b = self.rows, other.rows
        c = []
        for r, s in zip(a, b):
            h = min(len(r),len(s))
            c.append(trim([x+y for x,y in zip(r,s)] + r[h:] + s[h:]))
        return Series(c + a[len(b):] + b[len(a):], self.err+other.err,
                      max(self.deg,other.deg))

    def __rmul__(self, m):
        if type(m) != int:
            raise TypeError(m)
        return Series([[m*x for x in r] for r in self.rows], abs(m)*self.err, self.deg)

    def __sub__(self, other):
        return self + (-1)*other

    def packed(self, stride):
        v = []
        deg = max(0,max(map(len,self.rows), default=0)-1)
        for r in self.rows:
            prefix = deg+1-len(r)
            v.extend([0]*prefix)
            v.extend(r[:0:-1])
            v.extend(r)
            v.extend([0]*(stride-deg-max(1,len(r))))
        return v, deg

    def __mul__(self, other):
        a, b = self.mass, other.mass
        u, v = self.err, other.err
        deg = self.deg + other.deg
        stride = 2*(max(map(len,self.rows),default=1)+max(map(len,other.rows),default=1)-2)+1
        left,d = self.packed(stride)
        right,e = other.packed(stride)
        raw = convolution(left,right)
        cost = a*v + b*u + u*v
        rows = []
        for t, pos in enumerate(range(0,len(raw),stride)):
            q = raw[pos+d+e:pos+2*(d+e)+1]
            keep = min(len(q), MAX_Y+1) if t<=MAX_X else 0
            # Sum discarded mass in both halves, even bounding the constant twice.
            cost += 2*sum(map(abs,q[keep:]))
            cost += 2*keep*UNIT
            row = [((n+UNIT//2)//UNIT) for n in q[:keep]]
            rows.append(trim(row))
        return Series(rows, ceildiv(cost,UNIT), deg)

    def dy(self):
        out = []
        for r in self.rows:
            z = [0]*(len(r)+1)
            for j in range(len(r)-1,0,-1):
                z[j-1] = z[j+1] + (4*j)*r[j]
            out.append(trim(z))
        return Series(out, 2*self.deg**2*self.err, max(self.deg-1,0))

    def dt(self):
        if self.err:
            raise ValueError("time differentiation only supported for exact input")
        return Series([[500*i*x for x in r] for i,r in enumerate(self.rows) if i], 0, self.deg)

    def y(self):
        out = []
        err = self.err
        for r in self.rows:
            if r:
                a = [r[1] if len(r)>1 else 0] + r + [0,0]
                out.append(trim([(a[i] + 2*a[i+1] + a[i+2])//4 for i in range(len(r)+1)]))
                err += 2*len(r)+1
            else:
                out.append([])
        return Series(out,err,self.deg+1)

    def axis(self):
        def value(a):
            return 2*(sum(a[::2]) - sum(a[1::2])) - a[0]
        return Series([trim([value(a)]) if a else [] for a in self.rows], self.err)

    def at(self, end):
        h = [0]*max(map(len,self.rows),default=0)
        for i, r in enumerate(self.rows):
            for j, x in enumerate(r):
                h[j] += (end**i)*x
        return Series([trim(h)],self.err,self.deg)

    def bound(self):
        return ceildiv(SCALE*(self.mass+self.err), UNIT)


class Dual:
    def __init__(self, p, q):
        self.p, self.q = p, q

    def __add__(self, b):
        return Dual(self.p+b.p, self.q+b.q)

    def __sub__(self, b):
        return Dual(self.p-b.p, self.q-b.q)

    def __mul__(self,b):
        return Dual(self.p*b.p, self.p*b.q + self.q*b.p)

    def __rmul__(self,m):
        return Dual(m*self.p, m*self.q)

    def fn(self, f, *args):
        return Dual(f(self.p,*args),f(self.q,*args))

    def H(self):
        return 2*self + self.fn(Series.dy).fn(Series.y)

    def advect(self):
        y_derivative = self.fn(Series.dy)
        return self.fn(Series.dt) + y_derivative.fn(Series.y) - y_derivative


ONE = Dual(Series([[UNIT]]),Series([]))


def extract(nodes, field):
    # Coefficient of amplitude^0 and coefficient of amplitude^1 in physical units.
    base, variation = [], []
    for rs in zip(*(p[field] for p in nodes),strict=True):
        v, w = [], []
        for j in range(max(map(len,rs))):
            a,b,c,d,e = [r[j] if j<len(r) else 0 for r in rs]
            divisor = 1 if j==0 else 2
            v.append(c * (UNIT // ((1<<164)*divisor)))
            w.append((a-8*b+8*d-e) * (UNIT // ((12<<137)*divisor)))
        base.append(trim(v))
        variation.append(trim(w))
    return Dual(Series(base),Series(variation))


def packet(i, fields=7):
    nodes, hashes = [], []
    for k in range(-2,3):
        b = gzip.decompress((RAW / str(k) / f"{i:03d}.gz").read_bytes())
        h = hashlib.sha256(b).hexdigest()
        p = json.loads(b)
        if (len(p)!=7 or any(len(a)!=24 for a in p) or
            any(len(r)>273 or any(type(x)!=int for x in r) for a in p for r in a)):
            raise ValueError((i,k,h))
        nodes.append(p)
        hashes.append(h)
    return [extract(nodes,f) for f in range(fields)], hashes


def slab(i):
    (l,m,w,k,n,g,d), hashes = packet(i)
    c = l.fn(Series.axis)
    k2 = k*k
    s = 2*((k*g)*(n*n)).fn(Series.y)
    ls = l*s
    cl = c*l
    defects = dict(
        K=k.fn(Series.y).fn(Series.dy)-l,
        W=l*w-m,
        N=(k2*n).H()-k*w,
        G=g.fn(Series.dy)-ls,
        axis=g.fn(Series.axis)-ONE,
        D=(k2*d).H()-k*ls,
        L=l.advect()+cl*d,
        M=m.advect()+m-(cl*l)*(n*(s-3*d))
    )
    initial = [l.fn(Series.at,-1), m.fn(Series.at,-1)]
    if i:
        prev, previous_hashes = packet(i-1,2)
        restart = [p.fn(Series.at,1) for p in prev]
    else:
        previous_hashes = None
        restart = [ONE, initial[1]]
    defects['jL'], defects['jM'] = [p-q for p,q in zip(initial,restart,strict=True)]
    b, t = {}, {}
    for name, f in defects.items():
        b[name], t[name] = f.p.bound(), f.q.bound()
        if name!='axis':
            b[name+'y'],t[name+'y'] = f.p.dy().bound(),f.q.dy().bound()
    return dict(i=i,base=b,tangent=t,hashes=hashes,previous_hashes=previous_hashes)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--workers",type=int,default=8)
    p.add_argument("--backend",choices=("decimal","flint"),default="decimal")
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--slabs",type=int,nargs='+',default=list(range(129)))
    args=p.parse_args()
    with ProcessPoolExecutor(args.workers,initializer=set_backend,initargs=(args.backend,)) as pool:
        rows=list(pool.map(slab,args.slabs))
    for a,b in zip(rows,rows[1:]):
        if a['i']+1==b['i'] and a['hashes']!=b['previous_hashes']:
            raise ValueError("mismatched adjacent proposal data")
    args.output.write_text(json.dumps(dict(scale=SCALE,slabs=rows),indent=2)+"\n")


if __name__=="__main__":
    main()
