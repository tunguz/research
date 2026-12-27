"""Exact scalar comparisons for the global Cauchy supplement.

The input JSON files supply enclosures. This script checks the implications
used here, not the analytic provenance of the input enclosures.
"""
import json
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path

REVIEW = Path(__file__).resolve().parents[2] / "review"


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def read_inputs():
    def load(name, digest):
        data = (REVIEW / name).read_bytes()
        require(sha256(data).hexdigest() == digest, name)
        return json.loads(data)

    edge = load("escape-independent/boundary/edge.json",
                "34e8cf4777c17745e5b98a49c674480ef90b7c955a0ee4ceb49ce6133d33e911")
    axis = load("retention-independent/axis.json",
                "db903ab581274258511eee2f4c854221a369ddbeb1d70cf9998f8582e64bf4e5")
    return edge, axis


def exp_bounds(x, n):
    # Taylor remainder bounded by a geometric series starting at term n+1.
    require(0 <= x < n+2, "Taylor ratio")
    lo = sum(x**j/factorial(j) for j in range(n+1))
    hi = lo+x**(n+1)/factorial(n+1)/(1-x/(n+2))
    return lo, hi


def cone(edge, axis):
    for key in ("T", "phi", "nu"):
        a, b = map(Q, edge[key])
        x, y = map(Q, axis[key])
        require(a <= x <= y <= b or x <= a <= b <= y, "turn "+key)
    bounds = {"f": ("-.183093429", "-.183093428"),
              "fy": (".659035442", ".659035443"),
              "q": (".087619201", ".087619202"),
              "k": (".430966162", ".430966163")}
    for name, (low, high) in bounds.items():
        x, y = map(Q, edge["turn"][name])
        require(Q(low) < x <= y < Q(high), name)
    p, c, delta, slope = map(Q, ("4e-90", "1e-50", "4e-86", "4e-54"))
    require(Q(edge["initial"]["join_width"]) == c
            and Q(edge["initial"]["max_parameter"]) >= p, "taper window")
    for region in ("core", "collar"):
        value, deriv = map(Q, edge["direction"][region])
        require(0 <= value*p <= delta and 0 <= deriv*p <= slope, "direction "+region)
    require(0 < Q(edge["turn"]["fyy"]) <= 10**34, "second derivative")
    u0, u1 = map(Q, bounds["f"])
    f0, f1 = map(Q, bounds["fy"])
    q0, q1 = map(Q, bounds["q"])
    k0, k1 = map(Q, bounds["k"])
    require(-Q(".01821") < 7*u0/2+f0 <= 7*u1/2+f1 < Q(".01821"), "cancellation")
    r = 1+2*c
    drift = 2*c*f1+2*c*c*10**34+delta
    lip = r**4*(Q(".01821")+7*drift/2+2*c*f1+r*(2*c*10**34+slope))
    B = Q(".038")*c+delta
    require(lip < Q(".019") and delta < Q(".019")*c/(1+c)
            and -u0+B < Q(".184"), "join")
    require(2*Q(".019")/5+Q(".184")/(exp_bounds(Q(10), 26)[0]-1)
            < Q(".0077"), "divided estimate")
    # The number 3.84 is the assumed reference core bound.
    change = 2*(Q("3.84")+delta/4)*delta
    mult = exp_bounds(change, 1)[1]
    k_lo, k_hi = (1+k0)/mult-1, (1+k1)*mult-1
    m_lo, m_hi = k_lo/(2*(1+k_lo)), k_hi/(2*(1+k_hi))
    # The quadratic for the squared L2 norm is convex in (q_*, u).
    # Its maximum on the rectangle is attained at a vertex.
    eps = delta/2+2*B/3-2*u0/3/exp_bounds(Q(6), 24)[0]
    require(eps < Q(".00031"), "integral error")
    for u in (u0, u1):
        b = 2*u/3
        for q in (q0, q1):
            a = q+b
            require(abs(a)+eps < Q(".035"), "constant tail")
            square = a*a-4*a*b/5+b*b/4
            # Compare (sqrt(square)+eps)^2 without taking square roots.
            gap = Q(".1522")-m_hi-square-eps**2
            require(0 < gap and 0 <= 4*square*eps**2 < gap**2, "initial mass")
    require(m_lo > Q(".1505"), "mass floor")


def end():
    # Each coefficient is a nonnegative majorant. The suffix _d bounds
    # directional variation for a perturbation of sup norm at most one.
    V = 1024
    lower, high, wave = Q(3, 4), Q(5, 4), Q(9, 4)
    trace = 1+2+Q(8, V)
    require(trace == Q(385, 128) and 1-2*trace/V > Q(".99"), "trace")
    mass = trace+Q(1, 4)
    inv, inv_d = 1/lower, 1/lower**2
    dif = 2*mass*inv/V
    d, floor = 1+dif, 1-dif
    d_d = 2*(inv+mass*inv_d)/V
    require(floor == Q(16245, 16384), "metric floor")
    h = 2*high**2*mass*inv**2/floor
    h_d = h*(2/high+1/mass+2*inv_d/inv+d_d/floor)
    y = h*wave*inv/2
    y_d = y*(h_d/h+1/wave+inv_d/inv)
    w = y/V+high*wave*inv
    w_d = y_d/V+(high+wave)*inv+high*wave*inv_d
    m = d*inv*w**2
    m_d = m*(d_d/d+inv_d/inv+2*w_d/w)
    require((h, h_d) == (Q(177920, 9747), Q(15508480, 185193)), "mixed source")
    require((y, y_d) == (Q(88960, 3249), Q(96832000, 555579)), "wave source")
    require(m < 20 and m_d < 126, "mass source")
    require(max(h, y, m)/V == Q(695, 25992) < Q(".027") < Q(1, 4), "displacement")
    require(max(h_d, y_d, m_d)/V == Q(189125, 1111158) < Q(".171") < 1, "Lipschitz")
    require(2 < 4*lower**2/d and 4*high**2/floor < 7, "lapse")
    # 28/(sqrt(3) V^(3/2)) compared with the remaining L2 budget.
    room = Q(".001")-Q(1, 4096)
    require(0 < y < 28 and room > 0 and 28**2 < 3*V**3*room**2, "ADM excess")


def outcomes(axis):
    require(Q(axis["windows"]["interior"]) > Q("1.40438")
            and 4*Q("1.40438")**2 > Q("7.88"), "critical curvature")
    require(2*Q(".35")**2 == Q(".245") and 8*Q(".35")**2 < 1, "barrier")
    require(4*exp_bounds(Q("3.02")*Q(".1522"), 6)[1] < Q("6.34"), "critical time")
    t, y, b = map(Q, (".921955", ".009134556062110", ".001408916300719"))
    require(t*t > Q(".0034")/Q(".004") and 0 < b < y < Q(".01"), "flux factors")

    def diff(x, n):
        return -sum((-2*x)**j/factorial(j) for j in range(1, n+1))

    yp = y-b*(1-t)
    require(0 < yp < y and diff(y, 4) > 0 and
            Q("533813.399")*diff(yp, 3) < Q("527445.473")*diff(y, 4), "mass rescaling")


if __name__ == "__main__":
    edge_data, axis_data = read_inputs()
    cone(edge_data, axis_data)
    end()
    outcomes(axis_data)
    print("PASS_GIVEN_INPUTS  cone, quadrant, ADM, critical bounds and mass rescaling")
