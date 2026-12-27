"""Differential tests for the Arb calls. None of these calls supply oracle bounds."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import comb, factorial

from flint import acb, arb, arb_mat, arb_poly, ctx

from .integer_oracle import PI, S, ONE, Box, circle, cis, exp, log, rational


def exact(v):
    m, e = map(int, v.man_exp())
    return F(m << max(0, e), 1 << max(0, -e))


def bounds(v):
    if not v.is_finite():
        raise ArithmeticError("nonfinite Arb result")
    m, r = exact(v.mid()), exact(v.rad())
    if r < 0:
        raise ArithmeticError("negative radius")
    return m-r, m+r


class Audit:
    def __init__(self):
        self.count = Counter()
        self.references = sha256()
        self.absolute_tolerance = F(1, 1 << (ctx.prec - 104))

    def check(self, label, result, wanted, upper=None):
        if isinstance(wanted, Box):
            if upper is not None:
                raise ValueError("ambiguous reference")
            lo, hi = F(wanted.lo, S), F(wanted.hi, S)
        else:
            lo, hi = wanted, wanted if upper is None else upper
        if type(lo) not in (int, F) or type(hi) not in (int, F) or lo > hi:
            raise ValueError("invalid reference bounds")
        a, b = bounds(result)
        if not a <= lo <= hi <= b:
            raise ArithmeticError(f"{label} #{self.count[label]} failed inclusion, "
                                  f"left margin {lo-a}, right margin {b-hi}")
        tol = self.absolute_tolerance * max(1, abs(lo), abs(hi))
        if b-a > tol + 64*(hi-lo):
            raise ArithmeticError(f"{label} #{self.count[label]} too wide")
        self.references.update(f"{label} {lo} {hi}\n".encode("ascii"))
        self.count[label] += 1


def fixed(q):
    return rational(q.numerator, q.denominator)


def hull(x, y):
    return Box(min(x.lo, y.lo), max(x.hi, y.hi))


def trig_image(a, b):
    """Enclose extrema at both endpoints and all intervening quarter turns."""
    if a > b or PI.lo <= 3*S:
        raise ValueError("invalid range or pi enclosure")
    left, right = cis(fixed(a)), cis(fixed(b))
    c = hull(left[0],right[0])
    s = hull(left[1],right[1])
    if a == b:
        return c,s
    limit = (2*max(abs(a),abs(b)))//3
    for j in range(-limit,limit+1):
        angle = PI.scale(j).div(2)
        if angle.hi < a*S or angle.lo > b*S:
            continue
        if angle.lo < a*S or angle.hi > b*S:
            raise ArithmeticError("could not locate stationary point")
        sign = 1 if j%4 < 2 else -1
        if j%2:
            s = hull(s,ONE.scale(sign))
        else:
            c = hull(c,ONE.scale(sign))
    return c,s


def scalar_checks(audit):
    check = audit.check
    check("pi", arb.pi(), PI)
    # Zero-straddling, both signs, clock scale, near-zero and large exponents.
    samples = [arb((m, -k), (r, -k)) for m, k, r in (
        (0, 1, 1), (-7, 2, 1), (5, 3, 1), (0, 0, 0), (1, 0, 0),
        (5, 2, 1), (11, 3, 1), (-1, 277, 0), (1, 277, 0),
        (1, 0, 1), (-13, 4, 5), (333, 10, 2), (1, 650, 0),
        (-199, 1, 0), (221, 0, 0), (1, -199, 0), (-7, -210, 1))]
    for x in samples:
        a, b = bounds(x)
        for m in (-10, -2, -1, 0, 1, 2, 12):
            lower, upper = sorted((m*a, m*b))
            check("scalar-left", m*x, lower, upper)
            check("scalar-right", x*m, lower, upper)
        for y in samples:
            c, d = bounds(y)
            check("add", x+y, a+c, b+d)
            check("subtract", x-y, a-d, b-c)
            ends = (a*c, a*d, b*c, b*d)
            check("multiply", x*y, min(ends), max(ends))
            if c > 0 or d < 0:
                ends = (a/c, a/d, b/c, b/d)
                check("divide", x/y, min(ends), max(ends))
            check("union", x.union(y), min(a, c), max(b, d))
        u, v = fixed(a), fixed(b)
        if a >= 0:
            check("sqrt", x.sqrt(), hull(u.square_root(), v.square_root()))
        if a >= F(1,2) and b <= 2:
            check("log", x.log(), hull(log(u), log(v)))
        if max(abs(a),abs(b)) > 222:
            continue
        # For tiny dyadics use an absolute error adapted to their scale.
        if a == b and 0 < abs(a) < F(1,1 << 260):
            s, c = x.sin_cos()
            r = 2*a**4
            for label, value, ref in (("sin", s, a - a**3/6),
                                      ("cos", c, 1 - a*a/2),
                                      ("exp", x.exp(), 1 + a + a*a/2 + a**3/6)):
                check(label, value, ref-r, ref+r)
            continue
        check("exp", x.exp(), hull(exp(u), exp(v)))
        c_range, s_range = trig_image(a,b)
        s, c = x.sin_cos()
        check("sin", s, s_range)
        check("cos", c, c_range)


def polynomial_checks(audit, trial):
    check = audit.check
    # At full Laurent length stress both the FFT-sized product and the tail.
    # U,V are signed exact dyadics, distinct ball radii tested separately.
    d = 1 << 160
    n = 1024
    u = [trial[abs(i) % len(trial)] for i in range(-n, n+1)]
    v = [trial[(37*abs(i)+19) % len(trial)] for i in range(-n, n+1)]
    p, q = [arb_poly([arb((a,-160)) for a in row]) for row in (u,v)]
    pq = p*q
    # Kronecker substitution with nonnegative digit offsets. Every coefficient
    # of the shifted product is bounded by N * max_digit**2.
    shift = 1 << max(abs(a).bit_length() for a in u+v)
    block = ((len(u)*(2*shift)**2).bit_length()+7)//8

    def pack(row):
        return int.from_bytes(b"".join((a+shift).to_bytes(block, "little") for a in row), "little")
    data = (pack(u)*pack(v)).to_bytes((4*n+1)*block, "little")
    offsets = [0]
    for a,b in zip(u,v):
        offsets.append(offsets[-1] + shift*(a+b+shift))
    for i in range(4*n+1):
        digit = int.from_bytes(data[block*i:block*(i+1)], "little")
        exact_value = digit - (offsets[min(i+1,2*n+1)] - offsets[max(0,i-2*n)])
        check("dense-product", pq[i], F(exact_value,d*d))
    for name, out, src in [("derivative", p.derivative(), u), ("integral", q.integral(),v)]:
        if name == "integral":
            check(name, out[0], 0)
            for i,a in enumerate(src, 1):
                check(name, out[i], F(a,i*d))
        else:
            for i,a in enumerate(src[1:], 1):
                check(name, out[i-1], F(i*a,d))
    # All four corners per coefficient pair. Distinct coefficient intervals
    # enter each fixed output coefficient independently.
    def signed_boxes(offset):
        return [((13*i+offset)%61 - 30, 1+(7*i+offset)%5) for i in range(257)]
    left, right = signed_boxes(5), signed_boxes(36)
    f, g = [arb_poly([arb((m,-11),(r,-11)) for m,r in row]) for row in (left,right)]
    for row, poly in ((left,f), (right,g)):
        scaled = -2*poly
        for i,(m,r) in enumerate(row):
            check("poly-input", poly[i], F(m-r,2048), F(m+r,2048))
            check("negative-scale", scaled[i], F(-2*(m+r),2048), F(-2*(m-r),2048))
    prod = f*g
    lo, hi = [0]*513, [0]*513
    for i,(a,b) in enumerate(left):
        for j,(c,e) in enumerate(right):
            ends = ((a-b)*(c-e), (a-b)*(c+e), (a+b)*(c-e), (a+b)*(c+e))
            lo[i+j] += min(ends)
            hi[i+j] += max(ends)
    for i in range(513):
        check("interval-product", prod[i], F(lo[i],1<<22), F(hi[i],1<<22))


def transform_checks(audit, trial):
    check = audit.check
    n = 96
    matrix = arb_mat.dct(n)
    ring = circle(2*n)
    scales = [rational(j,n).square_root() for j in (1,2)]
    for j in range(n):
        for k in range(n):
            check("DCT-II",matrix[j,k], scales[int(j!=0)]*ring[j*(2*k+1)%(4*n)][0])
    for n in (768, 1024):
        ring = circle(n)
        for j,(c,s) in enumerate(ring):
            ss, cc = (arb(j)/n).sin_cos_pi()
            check("Lobatto-cos", cc, c)
            check("Lobatto-sin", ss, s)
        # Even extension of 2*n1. DFT should evaluate the cosine series.
        row = [arb(0)]*(2*n)
        row[0] = arb((trial[0],-159))
        for j,a in enumerate(trial[1:],1):
            row[j] = row[-j] = arb((a,-160))
        out = acb.dft(row)
        for j,r in enumerate(out):
            lo = hi = 0
            for k,a in enumerate(trial):
                c = ring[(j*k)%(2*n)][0]
                if a < 0:
                    lo += a*c.hi
                    hi += a*c.lo
                else:
                    lo += a*c.lo
                    hi += a*c.hi
            audit.check("trial-DFT-real",r.real,F(lo,S<<159),F(hi,S<<159))
            audit.check("trial-DFT-imag",r.imag,0)
        for j,r in enumerate(acb.dft([z.real for z in out])):
            k = min(j, 2*n-j)
            a = trial[k] if k < len(trial) else 0
            check("trial-interpolation",r.real/(2*n),F(a, 1 << (159 if k==0 else 160)))
            check("trial-interpolation-imag",r.imag,0)
        # An asymmetric input detects complex conjugation and permuted bins.
        row = [0]*(2*n)
        row[1] = acb(-2, 3)
        for j,r in enumerate(acb.dft(row)):
            c,s = ring[j]
            check("signed-DFT-real",r.real,s.scale(3)-c.scale(2))
            check("signed-DFT-imag",r.imag,c.scale(3)+s.scale(2))
    n = 16384
    for j,(c,_) in enumerate(circle(n)[:n+1]):
        check("fine-grid-cos", (arb(j)/n).cos_pi(), c)


def matrix_intervals(audit):
    n = 36

    def cells(offset):
        return [[((i*33+11*j+offset)%43-21,(i+j+offset)%5+1)
                 for j in range(n)] for i in range(n)]
    a,b = cells(1), cells(19)

    def balls(rows):
        return arb_mat([[arb((m,-12),(r,-12)) for m,r in row] for row in rows])

    result = balls(a)*balls(b)
    for i in range(n):
        for j in range(n):
            lo = hi = 0
            for k in range(n):
                x,h = a[i][k]
                y,r = b[k][j]
                p = ((x-h)*(y-r), (x-h)*(y+r), (x+h)*(y-r), (x+h)*(y+r))
                lo += min(p)
                hi += max(p)
            audit.check("interval-matrix",result[i,j],F(lo,1<<24),F(hi,1<<24))


def nonlocal_checks(audit, trial):
    check = audit.check
    d = 1 << 160
    n = len(trial)-1

    def moment(i):
        return F(0) if i%2 else F(1,1-i*i)

    # Exact norm by the Chebyshev product identity. Test the alternative
    # implementation using the shifted Laurent square, including its top term.
    weights = [moment(j) for j in range(2*n+1)]
    anchor = F(sum(trial[::2])-sum(trial[1::2]),d)
    mass = sum(a*b*(weights[i+j]+weights[abs(i-j)]) for i,a in enumerate(trial)
               for j,b in enumerate(trial))/(2*d*d)
    coeff = [arb((a,-160)) for a in trial]
    p = arb_poly([x/2 for x in reversed(coeff[1:])] + [coeff[0]] +
                 [x/2 for x in coeff[1:]])
    q = p*p
    val = sum(q[j]/(1-(j-2*n)**2) for j in range(0,4*n+1,2))
    check("trial-anchor",p(-1),anchor)  # n even
    check("trial-mass",val,mass)
    check("trial-square-root",(val+p(-1)**2).sqrt(),fixed(mass+anchor**2).square_root())

    # Synthetic monomial input with signed coefficients drawn from the trial.
    # Solve the triangular Hardy identity in Arb. Compare with beta moments.
    for k in (0,1,2,3):
        y = [arb(0)]*(n+2)
        for i in range(n,-1,-1):
            y[i] = (coeff[i]+(i+1)*y[i+1])/(i+k+1)
            truth = sum(F(a*comb(j,i)*factorial(k+i)*factorial(j-i),
                          d*factorial(k+j+1)) for j,a in enumerate(trial) if j>=i)
            check("Hardy-coefficient", y[i],truth)
        h = arb_poly(y)
        discrepancy = (k+1)*h - arb_poly([1,-1])*h.derivative()-arb_poly(coeff)
        for i in range(n+1):
            check("Hardy-residual",discrepancy[i],0)
