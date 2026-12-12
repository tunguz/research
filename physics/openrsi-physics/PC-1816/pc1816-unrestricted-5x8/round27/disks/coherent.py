"""Exact interval tests for a marginal whose common perpendicular is an eigenray."""
from fractions import Fraction as F


def cauchy(x, X, y, Y, e, E, L, M, h):
    """One weighted sum of the disk inequalities; inputs are rational endpoints."""
    if min(x, y, h) <= 0 or not 0 <= e <= E < 1:
        return False
    f = F(1)-e*e
    C = f*Y*L*L/x - x-e*e*y
    D = f*X*M*M/y - y-e*e*x
    if min(C, D) < 0:
        return True
    lower = max(0, 2*h-E*(1+h*h))
    return 2*f*(h**4*C+D) < lower**2


def chord(x, X, y, Y, e, E, L, M, zminus, zplus=None):
    """Check one linear upper bound. Fraction inputs include finite width upper bounds.

    zminus and zplus are the split points at the two signed-coherence endpoints.
    Omitting zplus specifies a constant split. True excludes the entire closed box.
    """
    if zplus is None:
        zplus = zminus
    if min(x, y) <= 0 or not 0 <= e <= E < 1 or not (0 < zminus < 1 and 0 < zplus < 1):
        return False
    # F(1) makes divisions exact also for pure-integer inputs.
    f = F(1)-e*e
    low_f = F(1)-E*E
    ku, kv = f*L*L/x, f*M*M/y
    low_u, low_v = low_f*L*L/X, low_f*M*M/Y
    vals = []
    for z, lower_phase, upper_phase in ((zminus, -E, -e), (zplus, e, E)):
        p = F(1)-z
        d = z+e*e*p+lower_phase
        b = p+e*e*z+lower_phase
        if min(d, b) <= 0:
            return False
        height = max(ku*p*p/d-p, kv*z*z/b-z)
        # The slopes at interior signed coherence values are linear-fractional
        # functions with positive denominators. Their minima occur at an endpoint.
        uslope = (low_u+low_f)*p/(z+E*E*p+upper_phase)
        vslope = (low_v+low_f)*z/(p+E*E*z+upper_phase)
        vals.append((height, uslope, vslope))
    (h0, u0, v0), (h1, u1, v1) = vals
    mean_split = (zminus+zplus)*F(1, 2)
    mean_lo = F(x)/(x+Y)
    mean_hi = F(X)/(X+y)
    bound = ((h0+h1)/2 - min(u0, u1)*max(0, mean_lo-mean_split)
             - min(v0, v1)*max(0, mean_split-mean_hi))
    return f*(X+Y)*bound < 1


def suggest(x, X, y, Y, e, E, L, M):
    """Propose rational splits by bisection on a grid with denominator 4096."""
    xmid, ymid, emid = (F(a+b, 2) for a,b in ((x,X),(y,Y),(e,E)))
    if min(xmid, ymid) <= 0 or not 0 <= emid < 1:
        return []
    en, ed = emid.as_integer_ratio()
    k, l = (1-emid**2)*L**2/xmid, (1-emid**2)*M**2/ymid
    k_scale = ed**2*k.numerator*l.denominator
    l_scale = ed**2*l.numerator*k.denominator
    common = k.denominator*l.denominator

    def crossing(sign):
        low, high = 0, 4096
        while low < high:
            mid = (low+high)//2
            # Compare the two heights at the midpoint between two grid values.
            t = 2*mid+1
            s = 8192-t
            phase = sign*8192*en*ed
            d = t*ed**2+s*en**2+phase
            b = s*ed**2+t*en**2+phase
            if d <= 0 or (b > 0 and
                    k_scale*s*s*b - l_scale*t*t*d + common*(t-s)*d*b >= 0):
                low = mid+1
            else:
                high = mid
        return F(low,4096)

    a,b,c = (crossing(sign) for sign in (-1,1,0))
    return list(dict.fromkeys([(a,b),(c,c),(a,a),(b,b),(F(1,2),F(1,2))]))
