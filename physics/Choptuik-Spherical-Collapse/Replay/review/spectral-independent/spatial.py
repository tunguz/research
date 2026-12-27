"""Independent finite optical source at the true phase.

Only the RT table is a data input. See spatial.md for derivative and projection
bounds. The output .npy file is a proposal verified in these same routines.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
from math import comb, isqrt
from pathlib import Path
from time import perf_counter
import sys

from flint import acb, arb, arb_mat, ctx, fmpz_mat, fmpz_poly
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / 'trial-independent'))
import phase
from chart import chebyshev, dct, samples, weights, ub

KNOTS, GRID = 1024, 512
DEG, M, J, BITS = 256, 204, 368, 192
S = 1 << BITS
UNIT = 1 << 120
OUT = ROOT / 'tmp/spectral-independent/spatial.npy'
BANDS = [(0,49),(49,65),(65,81),(0,17),(17,33),(33,49)]


def check(flag, msg):
    if not flag:
        raise ArithmeticError(msg)


def ceil(x, d):
    check(d > 0, 'nonpositive divisor')
    return -((-x)//d)


def upper(a):
    return int(a.upper().ceil().unique_fmpz())


def mid(a):
    return int(a.mid().floor().unique_fmpz())


def sqrtup(n):
    x = isqrt(n)
    return x + (x*x < n)


@lru_cache(maxsize=None)
def mark(k):
    return [(2*j*j)**k for j in range(2*GRID+2)]


def cost(v, k):
    check(len(v)<=len(mark(k)), 'unexpected degree')
    return sum(abs(a)*b for a,b in zip(v,mark(k)))


def der(v):
    q = [0]*(len(v)+1)
    for j in range(len(v)-1,0,-1):
        q[j-1] = q[j+1]+4*j*v[j]
    q[0] //= 2
    return q[:max(1,len(v)-1)]


class Poly:
    """Shifted Chebyshev polynomial plus rigorous sup errors for orders 0..k."""
    __slots__ = 'v','e','p','bounds'

    def __init__(self, v, e):
        self.v = v
        self.e = e
        self.p = self.bounds = None

    @staticmethod
    def balls(values, order, extra=None):
        u = [x*S for x in values]
        coeff = [mid(x) for x in u]
        widths = [upper(abs(x-y)) for x,y in zip(u,coeff,strict=True)]
        return Poly.limit(coeff,[cost(widths,k)+(extra[k] if extra else 0)
                                 for k in range(order+1)])

    @staticmethod
    def constant(c, k=3):
        return Poly.balls([arb(c)],k)

    @staticmethod
    def limit(v, e):
        if len(v) <= DEG+1:
            return Poly(v,e)
        loss = [0]*(DEG+1)+v[DEG+1:]
        return Poly(v[:DEG+1],[x+cost(loss,k) for k,x in enumerate(e)])

    def raw(self):
        if self.p is None:
            self.p = fmpz_poly(self.v[:0:-1]+[2*self.v[0]]+self.v[1:])
        return self.p

    def cap(self, k):
        if self.bounds is None:
            a = self.v
            self.bounds = []
            for _ in self.e:
                self.bounds.append(sum(map(abs,a)))
                a = der(a)
        return self.bounds[k]

    def endpoint(self, x):
        check(x in (0,1),'endpoint')
        a = sum(self.v) if x else sum(self.v[::2])-sum(self.v[1::2])
        return arb(a,self.e[0])/S

    def diff(self):
        check(len(self.e)>=2,'insufficient order')
        return Poly(der(self.v),self.e[1:])

    def __add__(self, other):
        if type(other) is int:
            v = self.v.copy()
            v[0] += S*other
            return Poly(v,self.e)
        a,b = sorted((self.v,other.v),key=len)
        return Poly([x+y for x,y in zip(a,b)]+b[len(a):],
                    [x+y for x,y in zip(self.e,other.e)])

    __radd__ = __add__

    def __neg__(self):
        return Poly([-v for v in self.v],self.e)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        if type(other) is int:
            return Poly([v*other for v in self.v],[e*abs(other) for e in self.e])
        n = len(self.v)+len(other.v)-2
        p = self.raw()*other.raw()
        v = [int(p[n])>>(BITS+2)]+[int(p[j])>>(BITS+1) for j in range(n+1,2*n+1)]
        e = []
        for k in range(min(len(self.e),len(other.e))):
            num = sum(comb(k,j)*(
                self.e[j]*(other.cap(k-j)+other.e[k-j])+self.cap(j)*other.e[k-j])
                for j in range(k+1))
            e.append(ceil(num,S)+sum(mark(k)[:n+1]))
        return Poly.limit(v,e)

    __rmul__ = __mul__

    def integral(self, start):
        check(start in (0,1),'integral endpoint')
        a = self.v+[0,0]
        # j=1 includes both copies of T_0.
        a[0] *= 2
        q = [0]+[(a[j-1]-a[j+1])//(4*j) for j in range(1,len(a)-1)]
        q[0] = -sum(q) if start else sum(q[1::2])-sum(q[::2])
        e = [self.e[0]]+self.e[:-1]
        e[0] += len(q)-1
        return Poly.limit(q, [x+sum(mark(k)[1:len(q)]) for k,x in enumerate(e)])

    def mean(self, h):
        """Triangular inverse of h+1+(x-1)d/dx, certified by floor remainders."""
        check(type(h) is int and h>=0,'Hardy parameter')
        a = self.v
        q = [0]*len(a)
        total = 0
        for j in range(len(a)-1,-1,-1):
            v = a[j] - ((1 if j==0 else 2)*total if j%2==0 else -2*total)
            q[j] = v//(h+1+j)
            total += (-1 if j%2 else 1)*j*q[j]
        r = [h+j for j in range(len(a))]
        return Poly(q,[ceil(x+cost(r,k),h+1+k) for k,x in enumerate(self.e)])

    def propose(self, op):
        a = samples([arb(x)/S for x in self.v],DEG)
        guess = dct([op(x) for x in a])
        return Poly([mid(x*S) for x in guess],[0]*len(self.e))

    def inv(self):
        q = self.propose(lambda x: 1/x)
        r = 1-self*q
        r0 = r.cap(0)+r.e[0]
        check(r0<S,'reciprocal separation')
        invcap = ceil(q.cap(0)*S,S-r0)
        e = []
        for k,u in enumerate(r.e):
            loss = sum(comb(k,j)*(self.cap(j)+self.e[j])*e[k-j]
                       for j in range(1,k+1))
            e.append(ceil(invcap*((r.cap(k)+u)*S+loss),S*S))
        return Poly(q.v,e)

    def exp(self):
        q = self.propose(lambda x: x.exp())
        p = self.diff()
        r = q.diff()-p*q
        initial = upper(abs(self.endpoint(0).exp()-q.endpoint(0))*S)
        growth = (arb(2*(sum(map(abs,self.v[1:]))+self.e[0]))/S).exp()
        e = [upper(growth*(initial+r.cap(0)+r.e[0]))]
        for k,u in enumerate(r.e):
            e.append(r.cap(k)+u+ceil(sum(comb(k,j)*(p.cap(j)+p.e[j])*e[k-j]
                                         for j in range(k+1)),S))
        return Poly(q.v,e)


def table(raw,nu,phi):
    """All real phases by Fourier synthesis at Lobatto points."""
    r = arb(13)/10
    wt,wr = weights(r,nu)
    tr,rr = [wt**m for m in range(450)], [wr**j for j in range(1350)]
    ws = {f:arb(0) for f in (2,4)}
    lost = {2:0,4:0}
    for (f,m,j),(a,b) in raw.items():
        if not f:
            continue
        mag = (abs(a)+abs(b))*(1+bool(m))*(1+bool(j))
        ws[f] += mag*tr[m]*rr[j]
        if m>M or j>J:
            lost[f] += mag
    small = arb(201)/200
    wt,wr = weights(small,nu)
    check(wt<arb(65)/64 and wr<arb(5)/4,'correction ellipse')
    dist = (small+1/small-2)/4
    extra = {}
    for f in (2,4):
        extra[f] = []
        for k in range(4):
            h = GRID+1
            gap = 1-(arb(h+1)/h)**(2*k)/r
            check(gap>0,'Markov tail ratio')
            tail = 4*ws[f]/phase.DEN*(2*h*h)**k*r**(-h)/gap
            correction = (1,1,2,6)[k]/(2**277*dist**k)
            extra[f].append(upper((tail+correction)*S))

    x = [((arb(i)/GRID).cos_pi()+1)/2 for i in range(GRID+1)]
    xi = arb_mat([chebyshev((t-1)/(t+1),J) for t in x]).transpose()
    check(M//2<KNOTS,'frequency collision')
    rows = []
    for m in range(M+1):
        f = 2 if m%2==0 else 4
        for s in (0,1):
            rows.append([raw.get((f,m,j),(0,0))[s]*(1+bool(j))*(1+bool(m))
                         for j in range(J+1)])
    data = arb_mat(rows)*xi
    phase_odd = [acb(0,arb.pi()*j/KNOTS).exp() for j in range(KNOTS)]
    values = {2:[],4:[]}
    for i,t in enumerate(x):
        turn = (phi-(1+t).log()/nu)/2
        v = {2:[0]*KNOTS,4:[0]*KNOTS}
        for m in range(M+1):
            f = 2 if m%2==0 else 4
            v[f][-(m//2)] = acb(data[2*m,i],data[2*m+1,i])*acb(0,m*turn).exp()/phase.DEN
        for f in (2,4):
            u = acb.dft(v[f])
            if f==4:
                u = [a*b for a,b in zip(u,phase_odd,strict=True)]
            loss = arb(0,arb(lost[f])/phase.DEN)
            values[f].append([z.real+loss for z in u])

    _,cone = phase.traces(raw)
    v = [0]*KNOTS
    for m,(a,b) in cone.items():
        v[-(m//2)] = acb(a,b)*acb(0,m*phi/2).exp()/phase.DEN
    for j,z in enumerate(acb.dft(v)):
        clock = nu-z.real+arb(0,arb(2)**-277)
        check(clock>0,'nonpositive clock')
        q2,q4 = (Poly.balls(dct([v[j] for v in values[f]]),3,extra[f]) for f in (2,4))
        yield j,Poly.constant(clock),Poly.constant(1/nu),Poly.constant(-1/(arb(2).sqrt()*nu)),q2,q4


def factors(clock,inv_nu,scale,q2,q4):
    x = Poly([S//2,S//2],[0]*4)
    den = (1+x).inv()
    h = q2*inv_nu*den
    E = (-h.integral(0)).exp()
    y = (1-x)*E
    Jac = E+y*h
    ie, ij = E.inv(),Jac.inv()
    check(E.endpoint(0)>0 and Jac.endpoint(0)>0,'chart sign')
    n = q4*scale*den*ij
    w = 2*n-y*n.diff()*ij
    wy = -w.diff()*ij
    g = (-(2*y*n*n*Jac).integral(1)).exp()
    normal = (Jac*g).integral(0).endpoint(1)
    check(normal>0,'metric sign')
    G = g*Poly.constant(1/normal)
    a = E*E*Jac
    t = 2*(1-x)*ie*ie
    by = t*(a*n*n*G).mean(2)
    s = clock*Jac*Jac
    return (E*ij,ie*ie,4*y*n*Jac,G,Jac*G,Jac,ie,
            a*2*n*G,a*n*n,s*wy,s*(2*w-3*n)*t,
            s*(6*y*n*n*G-3*by),s*2*y*n*n*n)


def apply(f,coeff):
    a,b,t,G,JG,Jac,ie,m,h,T,U,V,W = coeff
    e = b*(a*f).mean(1)
    ell = -(t*e).integral(1)
    shift = (JG*ell).integral(0).endpoint(1)
    D = G*(ell-Poly.constant(shift))
    B = ie*(Jac*D).mean(0)
    return T*B+U*(m*e+h*D).mean(2)+V*e+W*D


@lru_cache(maxsize=1)
def basis():
    result = [Poly.constant(1,1)]
    prev,cur = [arb(0)]*81, [arb(1)]+[arb(0)]*80
    for j in range(80):
        factor = arb(2*j+1).sqrt()
        result.append(Poly.balls([v*factor for v in cur[:j+1]],1).integral(0))
        u = [arb(0)]*81
        for k in range(j+1):
            u[abs(k-1)] += cur[k]/2
            u[k+1] += cur[k]/2
        prev,cur = cur,[((2*j+1)*a-j*b)/(j+1) for a,b in zip(u,prev,strict=True)]
    return result


@lru_cache(maxsize=1)
def moments():
    """Matrix of normalized shifted Legendre moments against T_k, scaled by UNIT."""
    with ctx.workprec(768):
        n = DEG
        prev,cur = [arb(0)]*(2*n+1), [arb(0) if j%2 else arb(1)/(1-j*j)
                                        for j in range(2*n+1)]
        cols = []
        for j in range(n):
            s = UNIT*arb(2*j+1).sqrt()
            a = [s*x for x in cur[:n]]
            m = [mid(x) for x in a]
            check(all(abs(x-y)<2 for x,y in zip(a,m,strict=True)), 'moment tolerance')
            check(all(abs(v)<2 for v in m[:j]), 'moment orthogonality')
            cols.append(m)
            prev,cur = cur,[((2*j+1)*(cur[abs(k-1)]+cur[k+1])-2*j*prev[k])/(2*j+2)
                            for k in range(len(cur)-1)]
        return fmpz_mat(cols).transpose()


def project(cols):
    """Return packed proposal plus verified allowances, all scaled by UNIT*S."""
    check(len(cols)==81,'missing column')
    rows = [der(a.v) for a in cols]
    d = fmpz_mat([v+[0]*(DEG-len(v)) for v in rows])
    B = d*moments()
    packet = []
    intervals = []
    floors = []
    for a,v,w in zip(cols,rows,B.tolist(),strict=True):
        anchor = sum(a.v[::2])-sum(a.v[1::2])
        full = [anchor*UNIT]+[int(x) for x in w]
        floats = [x/(UNIT*S) for x in full]
        packet.append(floats)
        fee = 0
        for x,z in zip(full,floats,strict=True):
            num,den = z.as_integer_ratio()
            fee += ceil(abs(x*den-num*(UNIT*S)),den)**2
        analytic = sqrtup(a.e[0]**2+a.e[1]**2)*UNIT
        moments_fee = 2*sum(map(abs,v))*sqrtup(DEG)
        intervals.append((analytic+moments_fee+sqrtup(fee))**2)
        floors.append([x//S for x in full[81:]])
    caps = []
    for lo,hi in BANDS:
        mat = fmpz_mat(floors[lo:hi])
        G = mat*mat.transpose()
        Z = G**8
        bound = sum(int(Z[i,i]) for i in range(hi-lo))
        for _ in range(4):
            bound = sqrtup(bound)
        cap = (bound+sqrtup((hi-lo)*(DEG-80)))*S
        caps.append(cap+sqrtup(sum(intervals[lo:hi])))
    return packet,sqrtup(sum(intervals)),caps


def single(job):
    with ctx.workprec(320):
        j,*args = job
        coeff = factors(*args)
        block,err,tails = project([apply(v,coeff) for v in basis()])
        return j,block,err,tails


def run(workers, output=OUT):
    import multiprocessing
    t = perf_counter()
    ctx.prec = 384
    raw = phase.read()
    nu,_,phi = phase.run(raw)
    packets = np.empty((KNOTS,DEG+1,81),dtype='<f8')
    rows = []
    jobs = table(raw,nu,phi)
    with multiprocessing.get_context('spawn').Pool(workers) as p:
        for j,block,err,tails in p.imap(single,jobs):
            check(j==len(rows),'phase order')
            packets[j] = np.array(block,dtype='<f8').T
            rows.append([err]+tails)
            if (j+1)%64==0 or j==0:
                print(j+1,perf_counter()-t,[max(v)/(S*UNIT) for v in zip(*rows)],
                      file=sys.stderr,flush=True)
    check(len(rows)==KNOTS,'missing phases')
    files = {}
    output.parent.mkdir(parents=True,exist_ok=True)
    for path,data in [(output,packets[:,:81]),(output.with_stem(output.stem+'_tail'),packets[:,81:])]:
        np.save(path,np.ascontiguousarray(data),allow_pickle=False)
        check(np.array_equal(np.load(path,allow_pickle=False),data),'packet save')
        files[path.name] = sha256(path.read_bytes()).hexdigest()
    maxima = [max(v) for v in zip(*rows)]
    result = dict(knots=KNOTS,degree=DEG,scale=S*UNIT,phase='true_turn',
                  raw=phase.RAW_SHA256,files=files,bands=BANDS,
                  packet_error_up=ub(arb(maxima[0])/(S*UNIT)),
                  knot_tails_up=[ub(arb(x)/(S*UNIT)) for x in maxima[1:]],
                  rows=rows)
    return result


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int,default=8)
    parser.add_argument('--output', type=Path,default=OUT)
    parser.add_argument('--result', type=Path,default=HERE/'spatial.json')
    opt = parser.parse_args()
    result = run(opt.workers,opt.output)
    opt.result.write_text(json.dumps(result,indent=1)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='rows'},indent=1))
