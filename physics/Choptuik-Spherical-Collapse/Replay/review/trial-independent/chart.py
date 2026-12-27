"""Independent RT-to-trial chart, launch and signed terminal residual.

Arb balls are carried at the level of functions. No imports from either
of the project verifiers. See chart.md for the mathematical argument.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path
from time import perf_counter

from flint import acb, arb, arb_mat, arb_poly, ctx
import phase

ROOT = Path(__file__).resolve().parents[2]
MODE = ROOT / "plan/centre_cone/results/bondi_stage4_refined_mode.json"
MODE_SHA256 = '02cf6b1db42259bf997f7b5268712dada586768a2b50c47d91ff2a57f5503018'
SLABS = ROOT / "tmp/stage4-shape/lin"
TARGET = "100.15346556405219474910905"
DEG = 1024
GRID = 768
TMAX, RMAX = 250, 500
ERR_RT = 277


def require(flag, why):
    if not flag:
        raise ArithmeticError(why)


def ub(x, digits=21):
    """Decimal with at least `digits` significant figures rounded up."""
    x = arb(x).abs_upper()
    if x.is_zero():
        return '0'
    require(x.is_finite(), 'nonfinite bound')
    # The logarithm chooses only a scale. Ceiling uses exact integer division.
    e = int(x.log_base(10).upper().floor().unique_fmpz()) - digits
    a, b = map(int, x.man_exp())
    numerator = (a << max(b, 0)) * 10**max(-e, 0)
    denominator = (1 << max(-b, 0)) * 10**max(e, 0)
    n = -(-numerator//denominator)
    return str(n) + 'e' + str(e)


def dct(values):
    """Shifted Chebyshev coefficients on a descending Lobatto grid."""
    n = len(values) - 1
    a = acb.dft(values + values[-2:0:-1])
    return [z.real/(2*n if i in (0, n) else n) for i, z in enumerate(a[:n+1])]


def samples(c, n):
    require(len(c) <= n+1, "insufficient sample grid")
    h = [x/2 for x in c[1:]]
    h += [arb(0)] * (n-len(h))
    b = acb.dft([c[0]] + h[:-1] + [2*h[-1]] + h[-2::-1])
    return [z.real for z in b[:n+1]]


def diff(c):
    """Coefficients of d/dx for a polynomial in T_j(2x-1)."""
    n = len(c) - 1
    if n == 0:
        return [arb(0)]
    a = [arb(0)] * (n+2)
    for k in range(n-1, -1, -1):
        a[k] = 4*(k+1)*c[k+1]+a[k+2]
    a[0] /= 2
    return a[:n]


def primitive(c, start=0):
    """Exact primitive in shifted Chebyshev basis, zero at start."""
    a = [arb(0)] * (len(c)+1)
    a[1] += c[0]/2
    for j in range(1, len(c)):
        a[j+1] += c[j]/(4*(j+1))
        if j != 1:
            a[j-1] -= c[j]/(4*(j-1))
    a[0] = -sum(v if start == 1 or j % 2 == 0 else -v for j, v in enumerate(a[1:], 1))
    return a


def times_x(c):
    a = list(c) + [arb(0)]
    a[1] += c[0]
    for j in range(1, len(c)):
        a[j+1] += c[j]/2
        a[j-1] += c[j]/2
    return [x/2 for x in a]


def chebyshev(t, n):
    # A balanced addition chain limits dependency growth in interval arithmetic.
    a = [1+t*0, t]
    for j in range(2, n+1):
        a.append(2*a[j//2]*a[(j+1)//2]-a[j%2])
    return a[:n+1]


def norm1(c):
    return sum((v.abs_upper() for v in c), arb(0)).upper()


class Band:
    """Even trigonometric polynomial on the unit circle with ball coefficients.

    The admissible coefficient choice may depend on x, so any nonlocal
    operation first separates a fixed polynomial and an L-infinity remainder.
    """
    __slots__ = ('p',)

    def __init__(self, c):
        if isinstance(c, arb_poly):
            self.p = c
        else:
            if not isinstance(c, list):
                c = [arb(c)]
            pad = DEG + 1 - len(c)
            require(pad >= 0, 'excess degree')
            half = [arb(v)/2 for v in c[1:]] + [arb(0)]*pad
            self.p = arb_poly(half[::-1] + [c[0]] + half)

    def coeffs(self):
        return [self.p[DEG]] + [self.p[DEG+j]+self.p[DEG-j] for j in range(1, DEG+1)]

    def split(self):
        c = self.coeffs()
        return [x.mid() for x in c], sum(x.rad() for x in c).upper()

    def wider(self, radius):
        require(radius.is_finite(), 'nonfinite function error')
        return Band(self.p + arb_poly([arb(0, radius.abs_upper())]).left_shift(DEG))

    def norm(self):
        return norm1(self.p.coeffs())

    def val(self, end):
        require(end in (0, 1), 'endpoint')
        return self.p(arb(2*end-1)) * (-1 if end == 0 and DEG % 2 else 1)

    def __neg__(self):
        return Band(-self.p)

    def __add__(self, other):
        return Band(self.p + (other if isinstance(other, Band) else Band(other)).p)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if not isinstance(other, Band):
            return Band(self.p*arb(other))
        v = self.p * other.p
        lost = norm1(v.truncate(DEG).coeffs()) + norm1(v.right_shift(3*DEG+1).coeffs())
        return Band(v.right_shift(DEG).truncate(2*DEG+1)).wider(lost)

    __rmul__ = __mul__

    def integral(self, start=0):
        p, e = self.split()
        a = primitive(p, start)
        return Band(a[:-1]).wider(e + a[-1].abs_upper())

    def mean(self, k):
        """Integral t^k f(1+t*(x-1)), by a verified differential identity."""
        p, _ = self.split()
        # Solve ((k+1)q - (1-x)q')=p by integrating p*(1-x)^k,
        # divide (1-x)^(k+1) using Chebyshev long division.
        for _ in range(k):
            p = [x-y for x,y in zip(p+[arb(0)], times_x(p))]
        a = [-v for v in primitive(p, 1)]
        for _ in range(k+1):
            b = [arb(0)]*(len(a)-1)
            for j in range(len(b)-1, 0, -1):
                b[j] = -4*a[j+1]
                a[j] -= b[j]/2
                a[j-1] += b[j]/4
            b[0] = -2*a[1]
            a = b
        q = [v.mid() for v in a]
        Q = Band(q)
        residual = Q*(k+1)-Band([arb(1)/2, -arb(1)/2])*Band(diff(q))-self
        return Q.wider(residual.norm()/(k+1))

    def inv(self):
        p, _ = self.split()
        v = samples(p, DEG)
        require(all(not x.contains(0) for x in v), 'sampled pole')
        q = Band([x.mid() for x in dct([1/a for a in v])])
        r = (1-self*q).norm()
        require(r < 1, 'inverse validation')
        return q.wider(q.norm()*r/(1-r))

    def exp(self):
        p, e = self.split()
        # Bound the analytic function exp(p) directly on an ellipse.
        # The error e is needed on the real interval only.
        best = None
        for d in (25, 22, 19, 16, 13, 10):
            R = 1+arb(d)/100
            z = arb(0)
            for x in p[::-1]:
                z = z*R+x.abs_upper()
            if z < 500:
                b = 4*z.exp()*R**(-DEG)/(R-1)
                if best is None or b < best:
                    best = b
        require(best is not None, 'ellipse bound for exp')
        q = Band(dct([x.exp() for x in samples(p, DEG)])).wider(best)
        return q.wider(q.norm()*e.expm1())

    def lower(self, n=16384):
        c, e = self.split()
        values = samples(c, n)
        lip = sum(i*v.abs_upper() for i,v in enumerate(c))
        return min(x.lower() for x in values) - lip*arb.pi()/(2*n) - e

    def l2sq(self):
        p, e = self.split()
        f = Band(p)
        v = f.p*f.p
        # Parseval with the physical integration measure dx.
        s = v[2*DEG]
        for j in range(2, 2*DEG+1, 2):
            s += (v[2*DEG-j]+v[2*DEG+j])/(1-j*j)
        return s, e


def B(f, g):
    """Upper bound on sqrt(|f(0)|^2 + int_0^1 |g|^2)."""
    s,e = g.l2sq()
    return ((f.val(0).abs_upper()**2+s).upper().sqrt()+e).upper()


def compose(arg, *polys):
    """Enclose each ordinary polynomial P(arg) using balanced Chebyshev products."""
    n = max(len(p) for p in polys) - 1
    table = chebyshev(2*arg-1, n)
    return [sum((a*v for a,v in zip(table,p) if not v.is_zero()), Band(0)) for p in polys]


def compress(arg, *bands):
    """Enclose f(arg*x) by exact interpolation of the fixed part."""
    n = DEG
    nodes = [arg*((arb(i)/n).cos_pi()+1)-1 for i in range(n+1)]
    matrix = arb_mat([chebyshev(x,n) for x in nodes])
    parts = [b.split() for b in bands]
    values = matrix*arb_mat([c for c,e in parts]).transpose()
    return [Band(dct([values[i,j] for i in range(n+1)])).wider(e)
            for j,(_,e) in enumerate(parts)]


def weights(R, nu):
    p = 1 - (R+1/R-2)/4
    wt = ((R-1/R)/(8*p*nu)).exp()
    z = (R+1/R-2)/(p*p)
    wr = (1+z).sqrt()+z.sqrt()
    return wt, wr


def pullback(raw, nu, phi):
    """Enclose the first four ordinary derivative orders of each pulled field."""
    require(nu > 0 and 0 <= GRID <= DEG, 'pullback inputs')
    N = GRID
    R = arb(13)/10
    wt, wr = weights(R,nu)
    tx = [wt**j for j in range(450)]
    rx = [wr**j for j in range(1350)]
    M = {f:arb(0) for f in (2,4)}
    omitted = {2:0,4:0}
    for (f,m,j),(a,b) in raw.items():
        if f == 0:
            continue
        coeff = (abs(a)+abs(b)) * (2 if m else 1) * (2 if j else 1)
        M[f] += coeff * tx[m] * rx[j]
        if j > RMAX or m > TMAX:
            omitted[f] += coeff
    R0 = arb(201)/200
    t0,r0 = weights(R0,nu)
    require(t0 < arb(65)/64 and r0 < arb(5)/4, 'RT correction domain')
    delta = (R0+1/R0-2)/4

    x = [((arb(i)/N).cos_pi()+1)/2 for i in range(N+1)]
    labels = arb_mat([chebyshev((a-1)/(a+1),RMAX) for a in x]).transpose()
    turns = [(phi-(a+1).log()/nu)/2 for a in x]
    basis = [((f,m,s),[
        (raw.get((f,m,j),(0,0))[s] * (2 if j else 1) * (2 if m else 1))
        for j in range(RMAX+1)]) for f in (2,4) for m in range(int(f==4),TMAX+1,2)
        for s in (0,1)]
    data = arb_mat([c for _,c in basis])*labels
    values = {f: [arb(0) for _ in x] for f in (2,4)}
    for i,t in enumerate(turns):
        for k in range(0,len(basis),2):
            (f,m,s),_ = basis[k]
            sn,cs = (m*t).sin_cos()
            values[f][i] += data[k,i]*cs-data[k+1,i]*sn
    fields = {}
    for f in (2,4):
        p = dct([v/phase.DEN + arb(0,arb(omitted[f])/phase.DEN) for v in values[f]])
        jets = []
        h = N+1
        for k in range(4):
            gap = 1-((arb(h+1)/h)**(2*k))/R
            require(gap > 0, 'geometric tail')
            tail = 4*M[f]/phase.DEN * (2*h*h)**k * R**(-h) / gap
            # k! covers the unscaled derivative in the Cauchy bound.
            adj = arb((1,1,2,6)[k]) / (2**ERR_RT * delta**k)
            jets.append(Band(p).wider(tail+adj))
            p = diff(p)
        fields[f] = jets
    return fields


def chart(fields, nu):
    X = Band([arb(1)/2, arb(1)/2])
    Y0 = 1-X
    den = (1+X).inv()
    def quotient(F, scale):
        out = []
        for k,f in enumerate(F):
            v = f*scale if k == 0 else f*scale-k*out[-1]
            out.append(v*den)
        return out
    h,h1,h2,h3 = quotient(fields[2], 1/nu)
    q,q1,q2,q3 = quotient(fields[4], -1/(nu*arb(2).sqrt()))
    s = (-h.integral()).exp()
    Y = Y0*s
    J = s+Y*h
    j1 = -s*h-J*h+Y*h1
    j2 = s*(h*h-h1)-j1*h-2*J*h1+Y*h2
    j3 = s*(3*h*h1-h*h*h-h2)-j2*h-3*j1*h1-3*J*h2+Y*h3
    require(J.lower()>0, 'nonpositive optical Jacobian')
    r = J.inv()
    n = r*q
    n1 = r*(q1-j1*n)
    n2 = r*(q2-2*j1*n1-j2*n)
    n3 = r*(q3-3*j1*n2-3*j2*n1-j3*n)
    w = 2*n-Y*n1*r
    wx = 3*n1 - Y*n2*r + Y*n1*j1*r*r
    wxx = 4*n2 - n1*j1*r - Y*n3*r + Y*(2*n2*j1+n1*j2-2*n1*j1*j1*r)*r*r
    wy = -wx*r
    wyx = -wxx*r+wx*j1*r*r

    u = 2*Y*n*n*J
    g = (-u.integral(1)).exp()
    b0 = (g*J).mean(0)*s.inv()
    gc = b0.val(0)
    require(gc>0, 'normalization g')
    b = b0*(1/gc)
    G = g*(1/gc)
    Gx = -u*G
    F = 2*s*s*n*n*G*J
    Fx = F*(-2*h-u)+2*s*s*G*(2*n*n1*J+n*n*j1)
    factor = (s*s).inv()
    H2 = F.mean(2)
    by = Y0*H2*factor
    byx = factor*((2*Y0*h-1)*H2+Y0*Fx.mean(3))
    C = b*wy+by*(2*w-3*n)+2*Y*n*n*n*G
    Cx = (-J*by*wy+b*wyx + byx*(2*w-3*n) + by*(2*wx-3*n1)
          +2*((-J*G+Y*Gx)*n*n*n+3*Y*n*n*n1*G))
    return Y,J,j1,w,wx,wy,wyx,C,Cx

def read_slab(root, slab, hashes):
    data = []
    for z in range(-2, 3):
        path = Path(root)/str(z)/f"{slab:03}.gz"
        binary = gzip.decompress(path.read_bytes())
        hashes[f'{z}/{slab:03}'] = hashlib.sha256(binary).hexdigest()
        raw = json.loads(binary)
        require(len(raw)==7, 'seven fields')
        for field in raw[:2]:
            require(len(field)==24 and all(1<=len(row)<=273 for row in field), 'degree')
            require(all(type(x) is int for row in field for x in row), 'integral raw')
        data.append(raw[:2])
    return data


def extract(data, col, coord, tangent):
    wt = (1,-8,0,8,-1) if tangent else (0,0,1,0,0)
    den = 12*2**137 if tangent else 2**164
    n = max(len(row) for p in data for row in p[col])
    res = [arb(0) for _ in range(n)]
    for i in reversed(range(24)):
        exact = [0]*n
        for fac,p in zip(wt,data):
            for j,x in enumerate(p[col][i]):
                exact[j] += fac*x
        res = [a*coord+b for a,b in zip(res,exact)]
    return [v/den for v in res]


def launch(data, mode, chart_data):
    Y,J,j1,w,wx,wy,wyx,C,Cx = chart_data
    c = mode['n_chebyshev']
    den = mode['denominator']
    require(len(c)==193 and all(type(i) is int for i in c)
            and type(den) is int and den==2**160, 'dyadic trial')
    n = [arb(a)/den for a in c]
    W = [2*a+b for a,b in zip(n,times_x(diff(n)))]
    P = extract(data,1,arb(-1),False)
    Wval,Wy,Pval,Py = compose(Y,W,diff(W),P,diff(P))
    D = J*J*Wval
    Dx = 2*J*j1*Wval-J*J*J*Wy
    fees = {'launch_base':(Pval-w).norm(), 'launch_base_y':(Py-wy).norm(),
            'D':B(D,Dx)}
    for k,name,ref,slope in [(0,'L_base',[arb(1)],False),
                             (0,'L_tangent',[],True),
                             (1,'tangent',W,True)]:
        row = extract(data,k,arb(-1),slope)
        require(len(row)>=len(ref),'unexpected radial degree')
        for i,x in enumerate(ref):
            row[i]-=x
        fees['launch_'+name] = norm1(row)
        fees['launch_'+name+'_y'] = norm1(diff(row))
    return D,Dx,fees


def derivative_check(f, fx):
    """Sanity check. No derivative bound is inferred from this test."""
    mismatch = (f - f.val(0) - fx.integral()).norm()
    require(mismatch < arb(2)**-120, 'inconsistent derivative formulas')


def terminal(data, T, nu, chart_data, D, Dx, signs=(1,1,1,1)):
    Y,J,j1,w,wx,wy,wyx,C,Cx = chart_data
    rho = (-2*arb.pi()*nu).exp()
    require(rho>0 and rho<1, 'compression')
    yr,k,k1 = compress(rho,Y,J,j1)
    a = 1-yr.val(1)
    coord = -500*a.log()-257
    require(coord>-1 and coord<1, 'terminal slab interior')
    E = (-T).exp()/a
    scale = T.exp()*rho
    eta = (yr-yr.val(1))*(1/a)
    etax = k*(-rho/a)
    kx = k1*rho
    v = extract(data,0,coord,True)
    u = extract(data,1,coord,True)
    primitive_v = primitive(v)
    Ie = sum(primitive_v)
    V,Ve,U,Ue,I = compose(eta,v,diff(v),u,diff(u),primitive_v)
    alpha = (E*scale**2)*k*k
    ax = (2*E*scale**2)*k*kx
    beta = (2*scale)*J*k*w
    bx = (2*scale)*(j1*k*w+J*kx*w+J*k*wx)
    sigma = (1/E)*J*J*wy
    sx = (1/E)*(2*J*j1*wy+J*J*wyx)
    chi = (-1/E)*J*J*C
    cx = (-1/E)*(2*J*j1*C+J*J*Cx)
    m = arb(TARGET)
    A1,A2,A3,A4 = signs
    r = A1*alpha*U + A2*beta*V + A3*sigma*I + A4*chi*Ie + m*D
    rx = (A1*(ax*U+alpha*Ue*etax)+A2*(bx*V+beta*Ve*etax)
          +A3*(sx*I+sigma*V*etax)+A4*cx*Ie+m*Dx)
    for f,fx in ((D,Dx), (alpha,ax), (beta,bx), (sigma,sx), (chi,cx), (r,rx)):
        derivative_check(f, fx)
    zero = Band(0)
    # Split I_e at eta, then integrate the squared kernel in the variation label.
    weighted = (sx+cx)*(sx+cx)*eta + cx*cx*(1-eta)
    integral2 = (sigma+chi).val(0)**2 + weighted.integral().val(1)
    require(integral2 > 0, 'combined integral gain')
    bounds = {
        'nominal': B(r,rx),
        'anchor': r.val(0).abs_upper(),
        'gain_V': B(beta,bx+sigma*etax)+B(sigma,sx)+B(chi,cx),
        'gain_V_combined': B(beta,bx+sigma*etax)+integral2.sqrt(),
        'gain_U': B(alpha,ax),
        'gain_V_eta': B(zero,beta*etax),
        'gain_U_eta': B(zero,alpha*etax),
        'abs_normalized_time': coord.abs_upper(),
    }
    return bounds


def run(root=SLABS, reference=phase.REFERENCE, *, precision=384, progress=False):
    start = perf_counter()
    def stamp(msg):
        if progress:
            import sys
            print(f'{perf_counter()-start:.2f}s {msg}', file=sys.stderr, flush=True)
    with ctx.workprec(precision):
        require(precision >= 320, 'at least 320 bits required')
        raw = phase.read(reference)
        nu,T,phi = phase.run(raw)
        stamp('phase')
        jets = pullback(raw,nu,phi)
        chart_data = chart(jets,nu)
        stamp('optical chart')
        binary = MODE.read_bytes()
        hashes = {'mode':hashlib.sha256(binary).hexdigest(), 'RT':phase.RAW_SHA256}
        require(hashes['mode'] == MODE_SHA256, 'trial input identity')
        D,Dx,fees = launch(read_slab(root,0,hashes),json.loads(binary),chart_data)
        stamp('launch '+str({k:ub(v,6) for k,v in fees.items()}))
        fees.update(terminal(read_slab(root,128,hashes), T,nu,chart_data,D,Dx))
        stamp('signed terminal')
        result = {k:ub(v) for k,v in fees.items()}
        result['input_sha256'] = hashes
        result['degree'] = DEG
        result['precision'] = precision
        result['trial_m'] = TARGET
        result['rt_error_exponent'] = ERR_RT
        return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--slabs',type=Path,default=SLABS)
    parser.add_argument('--reference',type=Path,default=phase.REFERENCE)
    parser.add_argument('--bits',type=int,default=384)
    args = parser.parse_args()
    print(json.dumps(run(args.slabs,args.reference,precision=args.bits,progress=True),indent=2))
