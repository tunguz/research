"""Certified analytic continuation for the projected source, using integer arithmetic."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import factorial, isqrt
from pathlib import Path
import lzma

TABLE = Path("output/verification/inputs/rt/RefAplusB.dat.xz")
PIN = "db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9"
REF = 1 << 650
S = 1 << 112
EPS = F(1, 1 << 277)
ETA = F(1, 10000)
K = 194
STRIP = F(3, 5)
CELLS = 2048
ROWS, COLS = 80, 88


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def ceildiv(a, b):
    require(b > 0, "positive divisor")
    return -((-a) // b)


def down(x):
    return F((x*S)//1, S)


def up(x):
    return -down(-x)


def sqrtup(x):
    # isqrt(floor(t)) = floor(sqrt(t)).
    return F(isqrt((x*S*S)//1)+1, S)


def expup(x):
    """Taylor with geometric remainder, x nonnegative."""
    x = F(x)
    require(x >= 0, "nonnegative exponential argument")
    squarings = 0
    while x > F(1, 2):
        x /= 2
        squarings += 1
    term = res = F(1)
    for j in range(1, 31):
        term *= x/j
        res += term
    res = up(res + 2*term*x/31)
    for _ in range(squarings):
        res = up(res*res)
    return res


def time_weights():
    # Upper bounds in units 1/S for (2-delta_m) cosh(3m/10).
    # cosh(log t) increases for t >= 1.
    out = [S]
    factor = expup(STRIP/2)
    power = F(1)
    for _ in range(1, 450):
        power = up(power*factor)
        out.append(int(S*up(power+1/power)))
    return out


def table():
    raw = lzma.decompress(TABLE.read_bytes())
    require(sha256(raw).hexdigest() == PIN, "RT digest")
    rows = raw.splitlines()
    require(len(rows) == 34 and rows[:3] == [b"mu_MultiField", b"DyadicQ", b"TwoExp -650"]
            and rows[3].startswith(b"coeff ")
            and rows[4:6] == [b"MultiField", b"num_comp 4"], "RT header")
    nu0 = F(int(rows[3][6:]), REF)
    require(nu0 > EPS, "scale")
    for i in range(6, 34, 7):
        require(rows[i:i+6] == [b"Field", b"TwoExp -650", b"off_m 0", b"off_n 0",
                                 b"num_m 450", b"num_n 1350"], "field header")
    return nu0, rows[19], rows[33]


@lru_cache(None)
def moment(d, rho):
    """max_i i**d rho**i, stopping at a nonincreasing ratio."""
    if not d:
        return F(1)
    i = 1
    while (i+1)**d*rho > i**d:
        i += 1
    return i**d*rho**i


def norm2up(a, b):
    return isqrt(a*a + b*b) + 1


def field(encoded, parity, weights):
    require(encoded.startswith(b"(((") and encoded.endswith(b")))"), "array edges")
    rows = encoded[3:-3].split(b")),((")
    require(len(rows) == 450, "m dimension")
    # Mixed partials use the complete field. All costs in 1/(REF*S).
    derivs = {(i,j): 0 for i in range(4) for j in range(4-i)}
    retained = []
    omitted = trace_cost = trace_zero = 0
    for m, row in enumerate(rows):
        pairs = row.split(b"),(")
        require(len(pairs) == 1350, "n dimension")
        if m%2 != parity:
            require(all(p == b"0,0" for p in pairs), "temporal parity")
            continue
        ar, ai = [], []
        ta = tb = 0
        cost = [0]*4
        weight = weights[m]
        for n, p in enumerate(pairs):
            a, b = map(int, p.split(b","))
            require(m or b == 0, "real constant mode")
            if n:
                a *= 2
                b *= 2
            ta += a
            tb += b
            h = (abs(a)+abs(b))*weight
            if m < ROWS and n < COLS:
                ar.append(a)
                ai.append(b)
            else:
                omitted += h
            for j in range(4):
                cost[j] += h
                h *= n*n
        for i, j in derivs:
            derivs[i,j] += cost[j]*m**i
        if m < ROWS:
            retained.append((m, ar, ai, weight))
        if m == 0:
            trace_zero = F(ta, REF)
        else:
            trace_cost += weight*norm2up(ta,tb)
    scale = REF*S
    # Floor each radial test value T_n at scale S. True time shift may depend
    # on z, but apply the radial interpolation theorem with time frozen.
    pad = ETA + F(omitted, scale) + F(derivs[0,0], S*scale)
    pad += F(derivs[0,2], 8*CELLS**2*scale)
    for i, j in derivs:
        aux = ETA*moment(i, F(64,65))*moment(2*j, F(4,5))
        derivs[i,j] = up((F(derivs[i,j],scale)+aux) / 2**i)
    return (retained, derivs, up(pad), trace_zero, up(F(trace_cost,scale)+ETA))


def chebyshev(i):
    # Direct recurrence for CELLS**j T_j(-i/CELLS).
    a, b = 1, -i
    den = CELLS
    values = [S, b*S//den]
    for _ in range(2,COLS):
        a,b = b, -2*i*b-CELLS**2*a
        den *= CELLS
        values.append(b*S//den)
    return values


def at_node(data, values):
    rows, _, pad, _, _ = data
    avg = oscillation = 0
    for m, real, imag, weight in rows:
        a = sum(map(int.__mul__, real, values))
        b = sum(map(int.__mul__, imag, values))
        if m:
            oscillation += norm2up(a,b)*weight
        else:
            avg = a*S
    den = REF*S*S
    lo = down(F(avg-oscillation,den)-pad)
    hi = up(F(avg+oscillation,den)+pad)
    return lo, hi, max(abs(lo),abs(hi))


def enclose(data2, data4, nu0):
    nu, nu_max = down(nu0-EPS), up(nu0+EPS)
    trace, deviation = data2[3:]
    c_min = down(nu-trace-deviation)
    c_max = up(nu_max-trace+deviation)
    require(c_min > F(".23956"), "clock")
    q = [F(0), F(0)]
    h_min, h_max = F(1), F(1)
    neg = pos = pg = F(0)
    chain = sha256()
    for i in range(CELLS+1):
        values = chebyshev(i)
        current = at_node(data2, values), at_node(data4, values)[2]
        if i:
            lo = min(last[0][0],current[0][0],0)
            hi = max(last[0][1],current[0][1],0)
            q2 = max(last[0][2],current[0][2])
            q4 = max(last[1], current[1])
            chain.update(f"{lo} {hi} {q2} {q4}\n".encode("ascii"))
            q = [max(q[0],q2), max(q[1],q4)]
            right = F(i,CELLS)
            h = down(1 + right*lo/nu)
            require(h > 0, "Re H")
            h_min = min(h_min,h)
            h_max = max(h_max,up(1+right*q2/nu))
            # Each partial integral costs at most the upper Darboux sum.
            neg += up(-lo/((CELLS+i-1)*nu))
            pos += up(hi/((CELLS+i-1)*nu))
            pg += up(right*q4**2/((CELLS+i)*nu**2*h))
        last = current
    G = up(nu_max*expup(pg+neg)/c_min)
    report = dict(nu_min=nu,nu_max=nu_max,c_min=c_min,c_max=c_max,
                  q2=q[0],q4=q[1],H_min=h_min,H_max=h_max,
                  negI=neg,posI=pos,Pg=pg,G=G,cell_digest=chain.hexdigest())
    require(h_min > F(".47336") and neg < F(".886") and pos < F("1.636")
            and pg < F("10.119") and G < 42241, f"strip geometry {report}")
    return report


class Jet(tuple):
    """Nonnegative Taylor caps through degree three."""
    def __new__(cls, *entries):
        require(len(entries)<=4 and min(entries) >= 0, "positive jet")
        return super().__new__(cls, [up(F(x)) for x in entries]+[F(0)]*(4-len(entries)))

    def __add__(self, y):
        if not isinstance(y,Jet):
            y = Jet(y)
        return Jet(*(a+b for a,b in zip(self,y)))

    __radd__ = __add__

    def __mul__(self, y):
        if not isinstance(y,Jet):
            return Jet(*(v*y for v in self))
        return Jet(*(sum(self[j]*y[i-j] for j in range(i+1)) for i in range(4)))

    __rmul__ = __mul__

    def __pow__(self, p):
        require(type(p) is int and p>=0, "natural power")
        r = Jet(1)
        for _ in range(p):
            r = r*self
        return r

    def dx(self):
        return Jet(self[1],2*self[2],3*self[3])

    def hardy(self, h):
        return Jet(*(v/(h+1+j) for j,v in enumerate(self)))

    def inverse(self, sep):
        sep = F(sep)
        require(sep > 0, "inverse separation")
        r = [up(1/sep)]
        for i in range(1,4):
            r.append(up(sum(r[i-j]*self[j] for j in range(1,i+1))/sep))
        return Jet(*r)

    def value(self, v):
        return Jet(v,*self[1:])


def exponential(initial, dlog):
    r = [initial]
    for i in range(1,4):
        r.append(up(sum(r[j]*dlog[i-1-j] for j in range(i))/i))
    return Jet(*r)


def source(chart, data2, data4):
    v = up(1/chart["nu_min"])
    def ray(partials, sup):
        shift, xi = Jet(0,v,v/2,v/3), Jet(0,2,2,2)
        r = Jet(0)
        for (i,j), t in partials.items():
            r += (shift**i)*(xi**j)*(t/(factorial(i)*factorial(j)))
        return r.value(sup)
    q2 = ray(data2[1],chart["q2"])
    q4 = ray(data4[1],chart["q4"])
    Z, A = Jet(1,1), Jet(1,1,1,1)
    h = q2*v*A
    H = (Z*h).value(chart["H_max"])
    R = H.inverse(chart["H_min"])
    E = exponential(expup(chart["negI"]),h)
    F1 = exponential(expup(chart["posI"]),h)
    J = E*H
    y = Z*E
    root2 = sqrtup(F(2))
    U = (root2*v/2)*q4*A
    n = U*F1*R
    w = 2*n + Z*R*n.dx()
    G = Jet(chart["G"], chart["G"]*v*v*q4[0]**2*R[0])
    f = Jet(root2,80)
    Hardy = (f*R).hardy(1)
    e = F1**2 * Hardy
    # ell' has one factor 1-x. Use its integral 1/2.
    dl = 4*F1*U*Hardy
    ell = Jet(dl[0]/2,dl[0])
    D = G*(ell + J[0]*G[0]*ell[0])
    B = F1*(J*D).hardy(0)
    t = 2*Z*F1**2
    a = E**2*J
    by = t*(a*n**2*G).hardy(2)
    left = w.dx()*B
    right = ((2*w+3*n)*t*(a*(2*n*G*e+n**2*D)).hardy(2)
             + (6*y*n**2*G+3*by)*e + 2*y*n**3*D)
    # J^2 w_y = -J w_x. Only coefficients 0 and 1 of N are consumed.
    N = chart["c_max"] * J * (left + J*right)
    return dict(ray2=q2, ray4=q4, anchor=N[0], derivative=N[1],
                M=sqrtup(N[0]**2+N[1]**2))


def strip():
    nu0, raw2, raw4 = table()
    weights = time_weights()
    d2, d4 = field(raw2,0,weights), field(raw4,1,weights)
    geometry = enclose(d2,d4,nu0)
    majorant = source(geometry,d2,d4)
    M = majorant['M']
    correction = up(M*EPS/(ETA-EPS) * S**2)/S**2
    # e^(-STRIP) <= 1 - STRIP + ... + STRIP^32 / 32!
    ratio = up(sum((-STRIP)**j/factorial(j) for j in range(33)))
    b = correction + up(2*M*ratio**(K+1)/(1-ratio))
    require(M < F("1.243e29") and b < F("8.481e-22")
            and correction < F("5.116e-51"), f"strip size {M}, {correction}, {b}")
    return dict(input_sha256=PIN, K=K, radius=STRIP, eta=ETA, cells=CELLS,
                rows=ROWS, columns=COLS, geometry=geometry, source=majorant,
                correction=correction, fourier_error=b)


if __name__ == "__main__":
    import json
    print(json.dumps(strip(),default=str,indent=2,sort_keys=True))
