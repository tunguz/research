"""Validated composition, exact-moment norms and the physical half-return."""
from fractions import Fraction
from math import comb, isqrt
from calculus import (S, Model, require, scalar, up, near, interval, exp_positive,
                      minus_log, from_ratio, convolution)

M_TRIAL = '100.15346556405219474910905'


def compose(y, *functions):
    """Precondition: the true argument has range in [0,1]. Return C^1 models."""
    z = 2*y-1
    z = Model(z.a, z.e[:2])
    steps = max(len(f.a) for f in functions)
    one = Model([S], (0, 0))
    polys = [one.a]
    errors = [(0, 0)]
    v, dv = 0, 0
    for j in range(1, steps):
        if j == 1:
            p = z
        else:
            p = 2*z*Model(polys[-1], (0, 0))-Model(polys[-2], (0, 0))
        last, dlast = errors[-1]
        v += p.e[0]
        dv += p.e[1] + up(2*z.cap(1)*last)
        errors.append((v+last, dv+dlast))
        polys.append(p.a)

    def apply(f):
        a = [0]*len(max(polys[:len(f.a)], key=len))
        e, d = 0, 0
        for c, poly, (ev, ed) in zip(f.a, polys[:len(f.a)], errors[:len(f.a)], strict=True):
            if c:
                for i, t in enumerate(poly):
                    a[i] += c*t
                e += abs(c)*ev
                d += abs(c)*ed
        return Model([near(x) for x in a],
                     (up(e)+len(a)+f.e[0],
                      up(d+f.e[1]*y.cap(1))+len(a)*2*(len(a)-1)**2))

    return [apply(f) for f in functions]


def moment_bounds(c):
    lower = upper = c[0]
    for j in range(2, len(c), 2):
        v = -c[j]
        lower += v//(j*j-1)
        upper += up(v, j*j-1)
    return lower, upper


def ceilroot(n):
    require(n >= 0, 'negative squared norm')
    return isqrt(n-1)+1 if n else 0


def sob(f, g):
    """Interval for sqrt(|f(0)|^2 + integral g^2), in grid units."""
    a = f.at(0)
    lo, hi = max(0, abs(a.a[0])-a.e[0]), a.cap()
    q = convolution(g.a, g.a)
    q[0] //= 2
    lower, upper = moment_bounds(q)  # units 1/(2*S*S)
    return (max(0, isqrt(max(0, lower//2)+lo*lo)-g.e[0]),
            ceilroot(up(upper, 2)+hi*hi)+g.e[0])


def pairing(D, anchor):
    require(len(anchor) == 81 and all(type(c) is int for c in anchor), 'anchor tuple')
    ss = sum(c*c for c in anchor)
    require(ss > 0, 'zero anchor')

    def weight(k, d):
        a = isqrt((k*S*S)//ss)
        return d*scalar(a, 1)

    p = scalar(0)
    for j, d in enumerate(anchor[1:]):
        a = [0]*(j+1)
        for i in range(j+1):
            a[abs(j-2*i)] += comb(2*i, i)*comb(2*j-2*i, j-i)*(S >> (2*j))
        p += weight(2*j+1, d)*Model(a)
    q = p*D.dx()
    lo, hi = moment_bounds(q.a)
    z = weight(1, anchor[0])*D.at(0)
    return z.a[0]+lo-z.e[0]-q.e[0], z.a[0]+hi+z.e[0]+q.e[0]


def gains(alpha, beta, sigma, chi, eta):
    d = eta.dx()
    core = sob(beta, beta.dx()+sigma*d)[1]
    mix = (sigma+chi)
    v = eta*mix.dx()*mix.dx()+(1-eta)*chi.dx()*chi.dx()
    integral = moment_bounds(v.a)[1]+v.e[0]
    zero = scalar(0)
    return dict(V=core+sob(sigma, sigma.dx())[1]+sob(chi, chi.dx())[1],
                V_combined=core+ceilroot(mix.at(0).cap()**2 + S*integral),
                U=sob(alpha, alpha.dx())[1],
                Vy=sob(zero, beta*d)[1], Uy=sob(zero, alpha*d)[1])


def assemble(rays, fields, anchor):
    nu, T, rho = (scalar(*rays[key]) for key in ('nu', 'T', 'rho'))
    q2, q4 = (Model(*rays[key]) for key in ('q2', 'q4'))
    require(0 < rho.a[0]-rho.e[0] and rho.cap() < S, 'contraction range')
    x = Model([S//2, S//2])
    v = (nu*(1+x)).inv()
    h = q2*v
    s = (-h.primitive()).exp_integral(0)
    Y = (1-x)*s
    J = s+Y*h
    invJ = J.inv()
    # The endpoints of Y are exactly 1 and 0, J>0 by the reciprocal test.
    n = -q4*scalar(isqrt(S*S//2), 1)*v*invJ
    w = 2*n-Y*n.dx()*invJ
    wy = -w.dx()*invJ
    g = (2*Y*n*n*J).primitive(1).exp_integral(1)
    si = s.inv()
    bar = (g*J).hardy(0)*si
    igc = bar.at(0).inv()
    b, G = bar*igc, g*igc
    by = (1-x)*(2*s*s*n*n*G*J).hardy(2)*si*si
    C = b*wy+by*(2*w-3*n)+2*Y*n*n*n*G
    den = fields['denominator']
    W = from_ratio(fields['W'], den)
    start = {name: from_ratio(a, den) for name, a in fields['start'].items()}
    M, My, pull = compose(Y, start['M'], start['M'].dx(), W)
    launch = dict(M=(M-w).cap(), My=(My-wy).cap())
    for name, exact in [('L', 1), ('V', 0), ('U', W)]:
        diff = start[name]-exact
        launch[name], launch[name+'y'] = diff.cap(), diff.cap(1)
    D = J*J*pull

    Z, k = compose(rho*x, Y, J)
    a = 1-Z.at(1)
    require(a.cap() < S and a.a[0] > a.e[0], 'time domain')
    tau = minus_log(a)
    time = 500*tau-257
    require(time.cap() < S, 'wrong slab')
    eta = (Z-Z.at(1))*a.inv()
    # By monotonicity and the exact Y endpoints, eta has range [0,1].
    et = exp_positive(T)
    lam, E = rho*et, (a*et).inv()
    alpha, beta = E*lam*lam*k*k, 2*lam*J*k*w
    sigma, chi = J*J*wy*et*a, -J*J*C*et*a

    def face(key):
        q = scalar(0)
        for row in reversed(fields['end'][key]):
            q = time*q+from_ratio(row, den)
        return q

    U, V = face('U'), face('V')
    I = V.primitive()
    u, v, integral = compose(eta, U, V, I)
    m = Fraction(M_TRIAL)
    terms = (alpha*u, beta*v, sigma*integral, chi*I.at(1))
    r = sum(terms, interval(m, m)*D)
    wrong = [(r-2*t).at(0) for t in terms]
    # Check two differential identities and exact endpoints as diagnostics.
    checks = [Y.at(0)-1, Y.at(1), eta.at(0)-1, eta.at(1), Y.dx()+J,
              eta.dx()+rho*k*a.inv(), integral.dx()-v*eta.dx()]
    for p in checks:
        require(max(map(abs, p.a)) <= 2*p.e[0], 'inconsistent differential identity')
    return dict(
        launch=launch, gains=gains(alpha, beta, sigma, chi, eta),
        nominal=sob(r, r.dx()), anchor_error=r.at(0).cap(),
        flipped_lower=[abs(f.a[0])-f.e[0] for f in wrong],
        norm_D=sob(D, D.dx()), ell_D=pairing(D, anchor),
        J_floor=S*S//invJ.cap(),
        scalars={name: [u.a[0]-u.e[0], u.a[0]+u.e[0]]
                 for name, u in zip(('a', 'tau', '500tau-257', 'E', 'lambda', 'gc'),
                                    (a, tau, time, E, lam, bar.at(0)), strict=True)},
        remainder={name: u.e for name, u in
                   dict(s=s, Y=Y, J=J, n=n, w=w, wy=wy, g=g, b=b, by=by, C=C,
                        k=k, eta=eta, D=D, alpha=alpha, beta=beta, sigma=sigma,
                        chi=chi, response=r).items()})
