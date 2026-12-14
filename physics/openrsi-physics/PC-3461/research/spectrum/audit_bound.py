"""Conditional upper bound from a fixed regular test tensor and Arb.

The input box concerns values of G,G',G'',B,B',P,P',K independently.
No ODE existence assertion for this box. See audit.md.
"""
import json
from pathlib import Path
from flint import arb, arb_series, ctx

if not __debug__:
    raise RuntimeError("Interval checks require Python assertions. Disable -O.")

HERE = Path(__file__).resolve().parent
PROFILE = HERE/'audit_profiles.json'
WITNESS = ((0, -830, 0, 1449, 0, -359, 0, 349), (-465, 0, 2412, 0, -419, 0, 727),
           (-384, 0, 1837, 0, -203, 0, 241), (0, 497, 0, -154, 0, 414),
           (0, 1810, 0, -137, 0, 313))


def polynomial(a, x):
    p = a[-1]
    for c in reversed(a[:-1]):
        p = p*x+c
    return p


def derivative(a):
    return [i*c for i,c in enumerate(a) if i]


def chebyshev(a):
    """Chebyshev to monomial coefficients by the three-term recurrence."""
    n = len(a)
    left, right = [1]+[0]*(n-1), [0,1]+[0]*(n-2)
    out = [arb(0)]*n
    for c in a:
        out = [v+arb(c)*z for v,z in zip(out,left)]
        left,right = right, [2*u-v for u,v in zip([0]+right[:-1],left)]
    return out


def polynomials(name, profile=PROFILE):
    row = json.loads(Path(profile).read_text(), parse_float=str)[name]
    g,b,p = [chebyshev(row[k]) for k in ('G','B','P')]
    return (g, derivative(g), derivative(derivative(g)),
            b, derivative(b), p, derivative(p)), arb(row['K'])


def integrands(theta, data, rad, witness=WITNESS):
    """Smooth expressions after x = sin(theta), s = cos(theta)."""
    x,s = theta.sin_cos()
    d = s*s
    pol, k0 = data
    G,g,gg,B,b,P,p = [polynomial(f,x)+rad for f in pol]
    K = k0+rad
    assert G[0]>0 and P[0]>0 and B[0]>0 and K>0
    v,k = (B/G).sqrt(),P.sqrt()
    dv = v*(b/B-g/G)/2
    # A=s*alpha and C=gamma/s in the frame-connection formulas.
    alpha = v*p/(2*P)
    gamma = d*(dv-alpha)-x*v
    F = K.sqrt()/(2*G*P)
    w = -v*g/G
    dw = -dv*g/G-v*(gg/G-(g/G)**2)
    R0 = d*w*w/2-v*(d*dw-x*w)-1
    R1 = P/(2*G*G)-d*alpha*w-1
    R2 = -gamma*w-1
    R12 = -F*s*w
    W = (s*w*G, k, 0)
    A,C,E,H,J = [polynomial(f,x) for f in witness]
    aa,cc,ee,hh,jj = [polynomial(derivative(f),x) for f in witness]
    def sym(r,t,u,y,z,q):
        return ((r,y,z), (y,t,q), (z,q,u))
    Y = sym(-A+d*H,2*A,-A-d*H,s*C,d*J,s*E)
    # Components of D_i Y with apparent 1/s poles cancelled algebraically.
    h1 = d*hh-2*x*H
    D0 = sym(s*v*(-aa+h1), s*(2*v*aa-2*F*E), s*(-v*(aa+h1)+2*F*E),
             v*(d*cc-x*C)-F*d*J, s*(v*(d*jj-2*x*J)+F*C),
             v*(d*ee-x*E)+F*(3*A+d*H))
    D1 = sym(-2*d*(alpha*C+F*J), 2*d*alpha*C, 2*d*F*J,
             s*(alpha*(-3*A+d*H)-F*E), d*(-alpha*E+2*F*H), s*(d*alpha*J+F*C))
    D2 = sym(-2*s*(F*C+gamma*J), 2*s*F*C, 2*s*gamma*J,
             F*(-3*A+d*H)-gamma*E, s*(-F*E+2*gamma*H), F*d*J+gamma*C)
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))
    def norm(T):
        return sum(dot(row,row) for row in T)
    ric = R0*dot(Y[0],Y[0])+R1*dot(Y[1],Y[1])+R2*dot(Y[2],Y[2])+2*R12*dot(Y[1],Y[2])
    val = (6-4*P/G+2*G+G*(R0+R1+R2))*norm(Y)+6*G*ric
    for i,D in enumerate((D0,D1,D2)):
        val += G*norm(D)+2*sum(dot(row,W)*dr[i]-row[i]*dot(dr,W) for row,dr in zip(Y,D))
    return s*G*G*val, s*G*G*norm(Y)


def bound(name='n1_-6_N64', tube='1e-8', cells=64, order=8, profile=PROFILE, witness=WITNESS):
    ctx.prec = 144
    ctx.cap = order+1
    data = polynomials(name, profile)
    rad = arb(0,tube)
    h = arb.pi()/(2*cells)
    total = [arb(0),arb(0)]
    for i in range(cells):
        mid = (2*i+1-cells)*h
        at = integrands(arb_series([mid,1]),data,rad,witness)
        whole = integrands(arb_series([mid+arb(0,h),1]),data,rad,witness)
        for j in range(2):
            # At each point freeze its errors as constants. Taylor coefficients
            # then vary over balls. Odd coefficients contribute their radii.
            for k in range(order+1):
                c = whole[j][k] if k==order else at[j][k]
                if k%2:
                    c = arb(0,c.rad())
                total[j] += 2*h**(k+1)*c/(k+1)
    assert total[1]>0
    return total[0], total[1], total[0]/total[1]


if __name__ == '__main__':
    for err in ('0', '1e-8'):
        e,m,q = bound(tube=err)
        print(err, 'energy', e, 'mass', m, 'quotient upper bound', q.upper())
        assert q < arb('-.25045')
