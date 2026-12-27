"""Fixed-clock variation in factorized form and direct Legendre transforms."""
from functools import cache
from math import isqrt, comb, lcm
from flint import fmpz_mat
from calculus import Model, DEG, S, ONE, X, deriv, end

U = 1 << 144
UNIT = S*U
BANDS = ((0,49),(49,65),(65,81),(0,17),(17,33),(33,49))


def root(n):
    return isqrt(n-1)+1 if n else 0


def scalar(data):
    (v,), (e,) = data
    return Model([v],(e,0,0,0))


class Variation:
    def __init__(self, E, J, n, c):
        y = (ONE-X)*E
        R = J.positive_inverse()
        v = E.positive_inverse()
        w = n*2-y*R*n.dx()
        wy = -R*w.dx()
        g = (y*n*n*J*2).integral(1).exp_zero(1)
        self.lapse = (J*g).integral(0).value(1)
        G = g*self.lapse.positive_inverse()
        self.Q = (J*G).restrict()
        self.A = (E*R).restrict()
        self.L = (y*n*J*v*v*4).restrict()
        self.Z = (self.Q*n*2)
        self.D = self.Q*E*E*n*n
        t = (ONE-X)*v*v*2
        by = self.D.average(2)*t
        k = (c*J*J).restrict()
        self.cb = k*wy*v
        self.cf = k*(w*2-n*3)*t
        self.ca = k*(y*n*n*G*6-by*3)*v*v
        self.cv = k*y*n*n*n*G*2

    def __call__(self,f):
        a = (self.A*f).average(1)
        l = (self.L*a).integral(1).restrict()
        v = l-(self.Q*l).integral(0).value(1)
        b = (self.Q*v).average(0)
        d = (self.Z*a+self.D*v).average(2)
        return self.cb*b+self.cf*d+self.ca*a+self.cv*v


def chart(data):
    nu,c = map(scalar,(data['nu'],data['c']))
    if c.a[0] <= c.e[0]:
        raise ValueError("clock")
    q2,q4 = (Model(*data[key]).restrict(3) for key in ('q2','q4'))
    factor = ((ONE+X)*nu).positive_inverse()
    h = factor*q2
    E = (-h).integral(0).exp_zero(0)
    J = E*(ONE+(ONE-X)*h)
    invrt2 = scalar(([isqrt(S*S//2)],[1]))
    n = (-q4*factor*invrt2)*J.positive_inverse()
    return Variation(E,J,n,c)


@cache
def wave(j):
    return [comb(2*h,h)*comb(2*(j-h),j-h) for h in range(j+1)]


@cache
def basis():
    fs = [ONE.restrict()]
    for j in range(80):
        coeff = [0]*(j+1)
        t = isqrt((2*j+1)*S*S)
        for h,v in enumerate(wave(j)):
            coeff[abs(2*h-j)] += v
        p = Model([v*t//4**j for v in coeff],(j+2,))
        fs.append(p.integral(0))
    return fs


@cache
def moments():
    """Legendre/Chebyshev connection via exact cosine integrals."""
    L = lcm(*range(1,2*DEG+1))**2
    primitive = [0 if k%2 else L//(1-k*k) for k in range(2*DEG)]
    rows = []
    for j in range(DEG):
        a = [0]*DEG
        t = isqrt((2*j+1)*U*U)
        for k in range(j,DEG,2):
            I = sum(v*primitive[k-j+2*h] for h,v in enumerate(wave(j)))
            a[k] = (I*t)//(L*4**j)
        rows.append(a)
    return fmpz_mat(rows)


def to_dyadic(v):
    f = v/UNIT
    p,q = f.as_integer_ratio()
    if UNIT%q:
        raise ArithmeticError("inexact binary readback")
    return f,v-p*(UNIT//q)


def band_norm(cols,errors):
    # Only use the tail of the Legendre derivative, from index 80.
    C = fmpz_mat([[v//S for v in row[80:]] for row in cols])
    G = C*C.transpose()
    for _ in range(4):
        G = G*G
    t = sum(int(G[i,i]) for i in range(len(cols)))
    for _ in range(5):
        t = root(t)
    return (t+root(176*len(cols)))*S+root(sum(e*e for e in errors))


def knot(data):
    source = chart(data)
    cols = [source(f) for f in basis()]
    d = [deriv(c.a) for c in cols]
    matrix = fmpz_mat([row+[0]*(DEG-len(row)) for row in d])
    projected = (matrix*moments().transpose()).tolist()
    errors, packet, radii, output, tail = [],[],[],[],[]
    for c,v,row in zip(cols,d,projected,strict=True):
        z = list(map(int,row))
        tail.append(z)
        binary,delta = zip(*(to_dyadic(t) for t in [end(c.a,0)*U]+z))
        output.append(binary)
        model = root(c.e[0]**2+c.e[1]**2)*U
        transform = 32*sum(map(abs,v))
        conversion = root(sum(t*t for t in delta))
        errors.append(model+transform)
        packet.append(model+transform+conversion)
        radii.append([model,transform,conversion])
    band = [band_norm(tail[l:r],errors[l:r]) for l,r in BANDS]
    return output,root(sum(r*r for r in packet)),band,radii
