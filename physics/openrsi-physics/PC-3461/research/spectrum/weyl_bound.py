"""Arb trial for Fourier (2,-2), even n=1 W'(0)=4 background.

Requires python-flint. Pair this with audit_existence.certify(4) to
validate the input tube. See weyl.md for the analytic pole cancellation.
"""
from flint import arb, arb_series, arb_poly, ctx
from audit_bound import HERE, polynomials, polynomial, derivative

if not __debug__:
    raise RuntimeError("Interval checks require Python assertions. Disable -O.")

# Real and imaginary monomial coefficients, helicities -2,-1,0,1,2.
# Trial for Y itself in the k = -d/dphi1 convention.
TRIAL = (
    ((-334, 626, -508, 1073, -456, -182, 125, -219, -11, 78),
     (1476, -2252, 203, -166, -225, 320, -143, -36, 135, -45)),
    ((-934, 2821, -109, 1005, -580, -324, 129, -311, -40, 141),
     (761, -2297, 236, 293, -772, 219, -163, 1, 147, -44)),
    ((0, 4084, 2, 643, -6, -358, -1, -363, 1, 169),
     (0, -20, 504, -3, -1151, 2, -134, 2, 125, -1)),
    ((-941, -2844, -112, -1002, -572, 326, 131, 311, -41, -141),
     (-751, -2269, -234, 303, 777, 216, 162, -2, -147, -43)),
    ((349, 648, 510, 1075, 454, -186, -126, -219, 12, 78),
     (1473, 2246, 198, 156, -229, -318, -142, 38, 135, 44)))


def prepare(tube):
    pol, k = polynomials('n1_4_N80', HERE/'fourier_profiles.json')
    g, gp, _, b, bp, p, pp = [arb_poly(row) for row in pol]
    for a in (g, b, p):
        assert all(a[i].is_zero() for i in range(1, a.length(), 2))
    rad = arb(0, tube)
    ell = (g(1)+rad)*(p(1)+rad).sqrt()/(b(1)+rad)
    l2 = g(1)**2*p(1)/b(1)**2
    assert ell > 0
    # N = G^2 P - ell^2 B^2 vanishes at both endpoints.
    # Polynomial H = N/(1-x^2) for the central profile.
    n = g*g*p-l2*b*b
    h = [sum(-n[j] for j in range(i+2, n.length(), 2)) for i in range(n.length()-2)]

    def size(a):
        return sum(abs(c) for c in a.coeffs())

    def change(*args):
        nominal, perturbed = arb(1), arb(1)
        for a in args:
            norm, delta = (l2, abs(ell**2-l2)) if a is None else (size(a), arb(tube))
            nominal *= norm
            perturbed *= norm+delta
        return perturbed-nominal

    # sup |Delta H| <= sup |Delta N'| by using the nearer endpoint.
    err = 2*change(g, gp, p)+change(g, g, pp)+2*change(None, b, bp)
    return pol, k+rad, ell, h, arb(0, err), rad


def tensor(real, imag):
    """Real part of the helicity sum, in radial, fibre, horizontal order."""
    a = real[2]/arb(6).sqrt()
    b = (real[0]+real[4])/2
    c, e, j = (real[1]+real[3])/2, (imag[1]-imag[3])/2, (imag[0]-imag[4])/2
    return ((-a+b, c, j), (c, 2*a, e), (j, e, -a-b))


def integrands(theta, data):
    pol, k, ell, h, hrad, rad = data
    x, s = theta.sin_cos()
    d = s*s
    G,g,gg,B,b,P,p = [polynomial(f, x)+rad for f in pol]
    assert G[0] > 0 and P[0] > 0 and B[0] > 0 and k > 0
    v, t = (B/G).sqrt(), P.sqrt()
    dv = v*(b/B-g/G)/2
    alpha = v*p/(2*P)
    gamma = d*(dv-alpha)-x*v
    F = k.sqrt()/(2*G*P)
    w = -v*g/G
    dw = -dv*g/G-v*(gg/G-(g/G)**2)
    ric = (d*w*w/2-v*(d*dw-x*w)-1, P/(2*G*G)-d*alpha*w-1, -gamma*w-1)
    r12 = -F*s*w
    beta = (s*w*G, -t, 0)
    V = t/(ell*v)
    Z = v*(polynomial(h, x)+hrad)/(ell*B*(G*t+ell*B))
    # Endpoint weights, theta derivatives, and the diagonal part of D_2.
    u, z = 1+x, 1-x
    weights = (u*u, s*u, d, s*z, z*z)
    slopes = (2*s*u, d-x*u, -2*s*x, -d-x*z, -2*s*z)
    phase = (2*s*((Z+dv-alpha)*u*u+v*u), (2*V+gamma)*u, 2*s*V,
             (2*V-gamma)*z, 2*s*((Z-dv+alpha)*z*z+v*z))
    coeff = [[polynomial(p[i], x) for p in TRIAL] for i in range(2)]
    slope = [[polynomial(derivative(p[i]), x) for p in TRIAL] for i in range(2)]
    # Remaining connection matrices. The singular e0,e2 rotation in
    # Gamma_2 is already included in phase via the helicity eigenvalue.
    A = s*alpha
    gam = (((0, 0, 0), (0, 0, -F), (0, F, 0)),
           ((0, -A, -F), (A, 0, 0), (F, 0, 0)),
           ((0, -F, 0), (F, 0, 0), (0, 0, 0)))

    def dot(a, b):
        return sum(x*y for x,y in zip(a,b))

    def component(c, cp):
        y = tensor(*[[w*t for w,t in zip(weights, row)] for row in c])
        y0 = tensor(*[[v*(dw*t+s*w*dt) for dw,t,w,dt in zip(slopes,row,weights,dr)]
                       for row,dr in zip(c,cp)])
        y2 = tensor([-w*t for w,t in zip(phase, c[1])], [w*t for w,t in zip(phase, c[0])])
        mass = sum(dot(row, row) for row in y)
        curvature = sum(r*dot(row, row) for r,row in zip(ric,y))+2*r12*dot(y[1], y[2])
        energy = (6-4*P/G+2*G+G*sum(ric))*mass + 6*G*curvature
        for i,M in enumerate(gam):
            def entry(a,b):
                e = y0[a][b] if i == 0 else y2[a][b] if i == 2 else 0
                return e+dot(M[a],y[b])+dot(M[b],y[a])
            D = [[entry(a,b) for b in range(3)] for a in range(3)]
            energy += G*sum(dot(row, row) for row in D)
            energy += 2*sum(dot(row, beta)*dr[i]-row[i]*dot(dr, beta)
                            for row, dr in zip(y, D))
        return energy, mass

    a,b = component(coeff,slope)
    # The imaginary part of Y is the real part of -i Y.
    c,f = component([coeff[1], [-x for x in coeff[0]]], [slope[1], [-x for x in slope[0]]])
    return s*G*G*(a+c), s*G*G*(b+f)


def bound(tube='1e-9', cells=64, order=8):
    ctx.prec = 160
    ctx.cap = order+1
    data = prepare(tube)
    h = arb.pi()/(2*cells)
    total = [arb(0), arb(0)]
    for i in range(cells):
        mid = (2*i+1-cells)*h
        at = integrands(arb_series([mid, 1]), data)
        whole = integrands(arb_series([mid+arb(0,h), 1]), data)
        for j in range(2):
            for k in range(order+1):
                c = whole[j][k] if k == order else at[j][k]
                if k%2:
                    c = arb(0, c.rad())
                total[j] += 2*h**(k+1)*c/(k+1)
    assert total[1] > 0
    return total[0], total[1], total[0]/total[1]


if __name__ == '__main__':
    for tube in ('0', '1e-9'):
        energy, mass, quotient = bound(tube)
        print(tube, 'energy', energy, 'mass', mass, 'quotient upper bound', quotient.upper())
        assert quotient < arb('-.250787')
