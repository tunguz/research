"""Constrained even ADM potential at s=7/5, with common positive factors removed.

The inputs are an exact real/complex number, interval or symbolic variable x
and five (value, x-derivative) pairs. Keep all arithmetic rational.
"""


def constraint_factor(z):
    """Coefficient of radial shift after eliminating its derivative, z=1/x."""
    numerator = (5859375 + 27000000*z + 85203125*z**2 + 67032000*z**3
                 + 294079625*z**4 - 115279213*z**6)
    return -168*numerator / (125*(125 + 931*z**2)*(375 + 931*z**2))


def energy(x, data, dual_bound=False):
    s = (0*x + 7)/5
    d = s*s*(1 + 2*s)
    e = 2*d*s*(1 + s)**2
    X = x/4
    Y = x + d/x
    f = 4*(x - s)**2*(x + 1 + 2*s)/x
    fp = 8*(x - s)*(x + 1 + 2*s)/x - 4*(x - s)**2*(1 + 2*s)/x**2
    u = 1/(2*x)
    v = (1 - d/x**2)/(2*Y)
    k = 2*u + v
    g = Y/(8*X**2)
    W = e/(2*X**2*Y**2)
    H = 2/X - g + 12 - W
    (m, mp), (b, bp), (D, Dp), (j, jp), (l, lp) = data
    S = (2*W*(j + 2*b) - 2*H*m + 4*f*(u - v)*bp - 2*k*f*mp
         - 8*g*b + (16*b - 12*m)/X - 24*g*D)
    L = -S/constraint_factor(1/x)
    a = m + 6*L/k
    if dual_bound:
        # Angular average in the dual Cauchy-Schwarz estimate in growth.md.
        metric = X*Y/f * (4*a**2 + 24*b**2 + 12*X*f*L**2 + 12*Y/X*D**2)
        stream = 2*e/f * (j**2/(6*Y) + 3*(l + j/12)**2/(2*X))
        return metric + stream
    mom = W*((a + 4*b)**2/2 + 2*j*(a + 4*b) + j**2 + 6*Y/X*(l - D)**2
             + f*(X*(jp + 6*L)**2/6 + 3*Y*(lp + jp/12)**2/2))
    ang = ((a**2 - 16*a*b - 20*b**2)/X
           - g*((a - 8*b)**2/2 - 24*D*(a - 8*b) + 144*D**2) + 6*a**2)
    rad = (H*a**2/2 + f*(4*(u - v)*a*bp - 6*bp**2 - 3*Y/X*(Dp - L/2)**2
                          - 12*bp*L + 6*L**2 + 24*(u - v)*L*b - 12*u*a*L)
           - 6*fp*a*L)
    return x*(mom - ang - rad)
