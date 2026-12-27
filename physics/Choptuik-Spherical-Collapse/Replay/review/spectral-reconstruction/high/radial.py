"""Raw RT coefficients, ray-direction jets and projected kernels for the high estimate."""
from hashlib import sha256
from pathlib import Path
import lzma
from math import factorial, lcm

from flint import arb, acb, acb_mat, fmpz_poly, arb_poly, ctx

TABLE = Path(__file__).resolve().parents[3] / 'output/verification/inputs/rt/RefAplusB.dat.xz'
DIGEST = 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
M, N = 97, 180


def require(ok, what):
    if not ok:
        raise ValueError(what)


def fields(digest=DIGEST):
    raw = lzma.decompress(TABLE.read_bytes())
    require(sha256(raw).hexdigest() == digest, 'RT input hash')
    lines = raw.splitlines()
    require(len(lines) == 34 and lines[:3] == [b'mu_MultiField', b'DyadicQ', b'TwoExp -650']
            and lines[3].startswith(b'coeff ') and lines[4:6] == [b'MultiField', b'num_comp 4'],
            'RT header')
    nu = arb((int(lines[3][6:]), -650)) + arb(0, arb((1, -277)))
    require(nu > arb('0.16') and nu < arb('0.17'), 'unexpected nu')
    out = []
    for at, parity in ((13, 0), (27, 1)):
        require(lines[at:at+6] == [b'Field', b'TwoExp -650', b'off_m 0', b'off_n 0',
                                  b'num_m 450', b'num_n 1350'], 'RT field header')
        data = lines[at+6]
        require(data.startswith(b'(((') and data.endswith(b')))'), 'RT bracketing')
        rows = data[3:-3].split(b')),((')
        require(len(rows) == 450, 'mode count')
        charge = [0]*5
        kept = {}
        for m, row in enumerate(rows):
            vals = row.split(b'),(')
            require(len(vals) == 1350, 'radial count')
            if m%2 != parity:
                require(all(v == b'0,0' for v in vals), 'temporal parity')
                continue
            poly = []
            for n, pair in enumerate(vals):
                if pair == b'0,0':
                    if m <= M and n <= N:
                        poly.append(acb(0))
                    continue
                a, b = map(int, pair.split(b','))
                e = int(m > 0) + int(n > 0)
                if m <= M and n <= N:
                    poly.append(acb(arb((a, e-650)), arb((b, e-650))))
                else:
                    s = (abs(a)+abs(b)) << e
                    for j in range(5):
                        charge[j] += s
                        s *= 3*m+2*n*n
            if m <= M:
                require(len(poly) == N+1, 'polynomial length')
                kept[m] = poly
        errors = []
        for j in range(5):
            known = arb((charge[j], -650))
            unknown = 1 if not j else (1 << (j-1))*(
                195**j * factorial(j) + 50**j * factorial(2*j))
            errors.append(((known + arb((unknown, -277)))/factorial(j)).upper())
        out.append((kept, errors))
    return nu, out


def ray_step(poly, freq, log2, k):
    """One D/k step. (X-1)T'_n = n(T_n + (-1)^n + 2 sum (-1)^(n-j) T_j)."""
    end = len(poly)-1
    result = [None]*len(poly)
    alternating = acb(0)
    for j in range(end, -1, -1):
        diagonal = j*poly[j]
        off = 2*alternating if j else alternating
        result[j] = (freq*poly[j] + log2*(diagonal + off))/k
        alternating = -diagonal-alternating
    return result


def radial_matrix(nr, log2):
    values = []
    for i in range(nr):
        x = 1-(log2*(2*i+1)/(2*nr)).exp()
        basis = [arb(1), x]
        for j in range(2, N+1):
            a, b = divmod(j, 2)
            basis.append(2*basis[a]*basis[a+b] - (x if b else 1))
        values.extend(basis)
    return acb_mat(nr, N+1, values).transpose()


class Bundle:
    """A matrix of ray coefficients, one row per harmonic. Includes the clock at column zero."""
    def __init__(self, field, nu, log2, radial, nt, nr):
        modes, errors = field
        self.m = list(modes)
        shift = log2/nu
        require(shift < 6 and log2 < 1, 'ray estimate prerequisites')
        u, v = arb.pi()/nt, arb(1)/(2*nr)
        self.v = v
        coeffs = []
        quad = [arb(0)]*5
        clock_err = errors[0]
        for m, p in modes.items():
            freq = acb(0, shift*m/2)
            a = u*m/2
            clock_err += abs(sum(p))*a*a/2
            for k in range(7):
                if k:
                    p = ray_step(p, freq, log2, k)
                if k <= 5:
                    coeffs.extend(p)
                norm = sum(map(abs, p))
                if k <= 4:
                    quad[k] += norm*a*a/2
                if 1 <= k <= 5:
                    quad[k-1] += norm*k*a*v
                if k >= 2:
                    quad[k-2] += norm*k*(k-1)*v*v/2
        self.err = [(a+b).upper() for a,b in zip(errors, quad)]
        self.clock_err = clock_err.upper()
        samples = acb_mat(6*len(self.m), N+1, coeffs)*radial
        H = []
        for r, m in enumerate(self.m):
            H.append(sum(modes[m]))
            for i in range(nr):
                phase = acb(0, shift*m*(2*i+1-2*nr)/(4*nr)).exp()
                H.extend([phase*samples[6*r+j,i] for j in range(6)])
        self.matrix = acb_mat(len(self.m), 1+6*nr, H)
        self.nr = nr
        self.nt = nt

    def project(self, indices):
        data = []
        for i in indices:
            z = [acb(arb((2*i+1)*m)/(2*self.nt)).exp_pi_i() for m in self.m]
            data.extend(z)
            data.extend(a*acb(0,arb.pi()*m/(2*self.nt)) for a,m in zip(z,self.m))
        return (acb_mat(2*len(indices),len(self.m),data)*self.matrix).real

    def clock(self, table, i):
        return table[2*i,0]+arb(0, table[2*i+1,0].abs_upper()+self.clock_err)

    def jets(self, table, i):
        center = 2*i
        jv = [k*self.v for k in range(1,6)]
        for r in range(self.nr):
            start = 1+6*r
            a = [table[center,start+k] for k in range(6)]
            yield [a[k]+arb(0, table[center+1,start+k].abs_upper()
                            +jv[k]*a[k+1].abs_upper()+self.err[k]) for k in range(5)]


def deficit(degrees):
    """Return numerator and denominator of the exact squared projected norm."""
    # Shifted Legendre polynomials P_j(1-2u), built recursively in Z[u].
    scale = lcm(*range(1,degrees+4))**2
    x = fmpz_poly([1,-2])
    prev, now = fmpz_poly(), fmpz_poly([1])
    poly = fmpz_poly([scale**2//4,-(scale**2//5)])
    require(scale**2%5 == 0, 'missing factor of five')
    for j in range(degrees):
        a = [scale//2 if j == 0 else 0]
        for k,c in enumerate(now.coeffs()):
            d = (k+1)*(k+3)
            require(scale % d == 0, 'Legendre denominator')
            a.append(-c*(scale//d))
        moment = fmpz_poly(a)
        poly -= (2*j+1)*moment*moment
        raw = (2*j+1)*x*now - j*prev
        prev, now = now, raw // (j+1)
        require((j+1)*now == raw, 'nonintegral Legendre polynomial')
    return poly, scale**2


class Bernstein:
    """Convert the projected square on any interval to Bernstein coefficients by convolution."""
    def __init__(self, deg=80):
        num, den = deficit(deg)
        self.q = arb_poly([arb(c)/den for c in num.coeffs()])
        self.n = n = num.degree()
        self.fact = [arb(factorial(k)) for k in range(n+1)]
        self.norm = [x/self.fact[n] for x in self.fact]
        self.inv = arb_poly([1/x for x in self.fact])

    def upper(self, a,b):
        c = self.q(arb_poly([a,b-a]))
        g = arb_poly([self.fact[self.n-k]*c[k] for k in range(self.n+1)])
        h = g*self.inv
        peak = max((h[k]*x).upper() for k,x in enumerate(self.norm))
        require(peak >= 0, 'negative projected square')
        return peak.sqrt().upper()


def hardy_grid(nr):
    with ctx.workprec(640):
        bound = Bernstein()
        z = arb(2).log()/nr
        grid = []
        for i in range(nr):
            l = 2-2*(-z*i).exp() if i else arb(0)
            r = 2-2*(-z*(i+1)).exp() if i+1 < nr else arb(1)
            parts = 48 if i < 3 else 2
            nodes = [l+(r-l)*j/parts for j in range(parts+1)]
            grid.append(max(bound.upper(a,b) for a,b in zip(nodes,nodes[1:])))
    return [(k+arb(0)).upper() for k in grid]
