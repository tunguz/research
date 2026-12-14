"""Exact checks for ORDER_ZERO_WINDOW.md. Only standard-library rationals."""

from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

EPS = F(1, 70)
g_lo, g_hi = F(1, 5), F(8, 35)
q_lo, q_hi = F(11, 35), F(2, 5)
v = F(2, 5)
theta = F(3, 8)
# Third-derivative oscillation from the two half-interval bounds.
osc = 192 * EPS * (g_hi / g_lo - (1-theta)**2) / ((1-theta) * (1-theta/2))


def check_mode():
    def h(t):
        return (F(1, 4) - F(3, 5)*t + t*t/2 - t**3/7) / (1-t)**4

    grid = [F(i, 512) for i in range(1, 257)]
    integral = sum(h(t) * (1 + 6*EPS*t/q_lo)**3 for t in grid) / 512
    assert v * integral / q_lo < theta


def inverse_bernstein(n):
    """Values at i/n -> Bernstein controls of a polynomial of degree <= n."""
    grid = [F(i, n) for i in range(n+1)]
    mat = [
        [comb(n, j) * x**j * (1-x)**(n-j) for j in range(n+1)]
        + [F(int(j == i)) for j in range(n+1)]
        for i, x in enumerate(grid)
    ]
    for j in range(n+1):
        mat[j] = [a / mat[j][j] for a in mat[j]]
        for i in range(n+1):
            if i != j:
                mat[i] = [a - mat[i][j]*b for a, b in zip(mat[i], mat[j])]
    return [row[n+1:] for row in mat]


nodes = (F(0), F(1, 4), F(3, 4), F(1))
# Coefficients of X, X^2, X^3 in the four cardinal polynomials.
lag = [tuple(F(c, 3) for c in row)
       for row in [(-19, 32, -16), (24, -56, 32), (-8, 40, -32), (3, -16, 16)]]
for i, (a, b, c) in enumerate(lag):
    for j, u in enumerate(nodes):
        assert int(i == 0) + a*u + b*u*u + c*u**3 == int(i == j)


def vector(x, which, slot, subdivisions):
    """List whose absolute sum bounds the indicated differential functional."""
    d = x * (1-x)
    u, v2 = (1 - 2*x, d) if which == 0 else (F(1), F(0))
    weights = [u*(a+2*b*x+3*c*x*x) + v2*(2*b+6*c*x) for a, b, c in lag]
    out = [EPS * c for c in weights]
    # Keep this slot even at endpoints, where two knots can coincide.
    knots = [*nodes[:slot], x, *nodes[slot:]]
    for i, (start, end) in enumerate(zip(knots, knots[1:])):
        for j in range(subdivisions):
            a = start + (end-start)*j/subdivisions
            b = start + (end-start)*(j+1)/subdivisions
            for l, r in ((a, a), (a, b), (b, b)):
                # The middle Bernstein coefficient of (t-s)_+^2 is
                # (t-a)_+ (t-b)_+ on a knot-free interval [a,b].
                value = -sum(w * max(F(0), t-l) * max(F(0), t-r)
                             for w, t in zip(weights, nodes)) / 2
                if i < slot:
                    value += u * (x-(l+r)/2) + v2
                out.append(osc * (b-a) * value / 6)
    return out


def check_interpolation():
    # Each vector coordinate has degree <= 6 on each x-cell:
    # cubic weight times two affine factors times one affine length.
    inverse = inverse_bernstein(6)
    cells, subdivisions = 32, 3
    worst = F(0)
    for i in range(cells):
        left = F(i, cells)
        right = F(i+1, cells)
        slot = sum(t <= left for t in nodes)
        assert nodes[slot-1] <= left < right <= nodes[slot]
        grid = [left+(right-left)*j/6 for j in range(7)]
        upper = []
        for k in (0, 1):
            values = [vector(x, k, slot, subdivisions) for x in grid]
            columns = list(zip(*values))
            upper.append(max(sum(abs(sum(r*y for r, y in zip(row, column)))
                                 for column in columns) for row in inverse))
        x = min(right, max(F(1, 2), left))
        d_max = x*(1-x)
        bound = q_hi * upper[0] + 6*EPS*d_max*upper[1] + q_hi*d_max*upper[1]**2/g_lo
        worst = max(worst, bound)
    assert worst < F(7, 50), worst
    return worst


def check_coercivity():
    L_min, L_max = F(9, 10), F(23, 10)
    err = F(7, 50)
    for g in g_lo, g_hi:
        assert 2-2*g-err/g >= L_min
        assert 2-2*g+err/g <= L_max
    K_max = 8*g_hi**3*(1-g_hi)**2*(1-2*g_hi)
    J_max = K_max/(g_lo**3 * L_min**2)
    U = (g_hi/g_lo)**2 * L_max/L_min
    sigma = v/(8-24*g_hi)
    angle = 4*U*(1-sigma**2)/(U+1+(U-1)*sigma)**2
    A = 4-20*g_hi+F(4, 5)-(10-20*g_hi-L_min)/(25*L_min)
    Y = (6-20*g_hi)*angle + 4-20*g_hi - J_max/(25*L_min-1)
    assert 25*L_min > 1 and A > F(1, 40) and Y > F(1, 40), (A, Y)


def check_projection():
    # Power coefficients of the shifted degree-0 through degree-3 Legendre basis.
    basis = [[1], [-1, 2], [1, -6, 6], [-1, 12, -30, 20]]
    # Project (x-t)_+^2 / 2 in x. Dictionary keys are powers of (x,t).
    kernel = {}
    for j, p in enumerate(basis):
        for k, c in enumerate(p):
            for i, a in enumerate(p):
                for l, b in enumerate([1, -2, 1]):
                    power = i+3-l
                    term = F((2*j+1)*c*a*b, 2*power)
                    for exponent, coeff in ((l, term), (i+3, -term)):
                        key = (k, exponent)
                        kernel[key] = kernel.get(key, 0) + coeff
    # Integrate the square of the residual in t. The mixed integral over
    # [0,x] uses int_0^x (x-t)^2 t^l dt = 2 x^(l+3)/((l+1)(l+2)(l+3)).
    coeffs = [F(0)] * 13
    coeffs[5] = F(1, 20)
    for (k, l), u in kernel.items():
        coeffs[k+l+3] -= 2*u/((l+1)*(l+2)*(l+3))
        for (a, b), w in kernel.items():
            coeffs[k+a] += u*w/(l+b+1)
    controls = [sum(c * F(comb(i, j), comb(24, j)) for j, c in enumerate(coeffs))
                for i in range(25)]
    assert max(controls) == F(1, 90090)

    e, m = F(1, 300), F(3, 14)
    q0, q1 = F(5, 14)-7*e/2, F(5, 14)+7*e/2
    assert 4*F(1, 4)-16*F(1, 4)**3+F(64, 3)*F(1, 4)**5 < F(4, 5)
    tau = 28 * F(4, 5) * q1**3 / q0**4 * e
    assert tau < 1 and 7*F(379, 1000)**2 > 1 and 109**2 < 12012
    maximum = 6*e*F(379, 1000)/((1-tau)*(m/140-e/109))
    assert 4*e + maximum*(e + m*tau/2)/300 < EPS


if __name__ == "__main__":
    check_mode()
    worst = check_interpolation()
    check_coercivity()
    check_projection()
    print("Mode, interpolation, coercivity and projection checks passed.")
    print("Rational interpolation upper bound:", worst)
