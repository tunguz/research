"""Exact identities for POSITIVE_ISOMETRIES.md, with mean warp normalized to one.

The symbolic calculations use the open orbit interval. The geometric
extension across the two axes and the isometry arguments are in the note.
"""
from sympy import Matrix, cancel, diag, diff, symbols


def check(expr, label):
    residual = cancel(expr)
    if residual != 0:
        raise ArithmeticError(f"{label} has residual {residual}")


def check_matrix(expr, label):
    for i in range(expr.rows):
        for j in range(expr.cols):
            check(expr[i, j], f"{label} ({i},{j})")


x, s, t, L = symbols("x s t Lambda")
G = 1 + s*x
A = (1-x**2)*(t + 3*L + L*s*x)/G
P = t*G + (t + 2*L)*(1-s**2)/G
K = 8*(1-s**2)*(t + 2*L)*((t + L)**2 - L**2*s**2)


def fields(a, p, w, g, dg):
    # Coordinate order (x, phi1, phi2), w = omega.
    eta = Matrix([0, 1, w])
    gamma = diag(1/a, 0, a/p) + p*eta*eta.T
    h = Matrix([-dg/g, 0, 0]) + p/g*eta
    return gamma, h


def intrinsic_scalar():
    # First invert the metric before imposing the affine solution.
    a, p, w = symbols("A P omega")
    gamma, h = fields(a, p, w, G, s)
    check(gamma.det() - 1, "metric determinant")
    norm = cancel((h.T*gamma.inv()*h)[0])
    check(norm - (a*s**2 + p)/G**2, "one-form norm")
    numerator = L*s**2 + 2*t + 3*L
    check((norm.subs({a: A, p: P}) + L)*G**2 - numerator, "intrinsic scalar")
    check(numerator - L*(1+s)**2 - 2*(t - L*(s-1)), "positive lower bound")
    check(norm.subs({p: P}).subs(s, 0) - 2*(t+L), "constant warp")
    print("PASS  intrinsic norm, positive numerator and homogeneous limit")


def single_rotation():
    edge = {t: L*(s-1)}
    check(K.subs(edge), "single-rotation twist constant")
    check(P.subs(edge).subs(x, 1), "right axis")
    check(diff(P.subs(edge), x).subs(x, 1) + 2*L*s*(1-s), "right axis slope")
    check(P.subs(edge).subs(x, -1) - 4*L*s, "left axis length squared")
    # At zero twist, omega = 0 in the chosen shear. The sole possibly
    # nonzero component of dh is (P/G)' dx wedge dphi1.
    gamma, h = fields(A.subs(edge), P.subs(edge), 0, G, s)
    check(diff(h[1], x) + 2*s*L*(1+s)*(1-s**2)/G**3, "single-rotation dh")
    flip = diag(1, 1, -1)
    check_matrix(flip.T*gamma*flip - gamma, "second angle reflection")
    check_matrix(flip.T*h - h, "one-form reflection")
    print("PASS  single rotation, axis limits, nonzero dh and angular reflection")


def homogeneous_sphere():
    # Positive u,v absorb the two square roots in the period generators.
    # u^2 = 2(t+Lambda), v^2 = 2(t+2 Lambda).
    u, v = symbols("u v", positive=True)
    params = {s: 0, t: u**2 - v**2/2, L: (v**2-u**2)/2}
    d0 = cancel((t+3*L).subs(params))
    b = v/u**2
    check(P.subs(params) - u**2, "homogeneous P")
    check(K.subs(params) - (b*u**4)**2, "homogeneous omega slope")
    gamma, h = fields(A.subs(params), u**2, b*x, 1, 0)
    # Columns are partial_x, v_minus and v_plus in the original basis.
    rods = Matrix([[1, 0, 0], [0, u*b/d0, -u*b/d0], [0, u/d0, u/d0]])
    round_metric = diag(1/(4*(1-x**2)), (1+x)/2, (1-x)/2)
    alpha = Matrix([0, (1+x)/2, -(1-x)/2])
    vertical = alpha*alpha.T
    hopf = 4/d0*(round_metric-vertical) + 4*v**2/d0**2*vertical
    check_matrix(rods.T*gamma*rods - hopf, "homogeneous Hopf metric")
    check_matrix(rods.T*h - 2*u*v/d0*alpha, "homogeneous contact form")
    print("PASS  round metric and contact form in the ordered axis angles")


def lens_weights():
    # Work in the integer polynomial ring. Reducing these identities
    # modulo any p gives the congruences on q and q' for a deck generator.
    q, other = symbols("q qprime", integer=True)
    weights = Matrix([1, q])
    check_matrix(diag(-1, 1)*weights + Matrix([1, -q]), "single-spin sign")
    # In complex coordinates (z1, conjugate(z2)), the weights are (1,-q).
    # The first component fixes the generator exponent, 1 or -q.
    eig = Matrix([1, -q])
    target = Matrix([1, -other])
    swap = Matrix([[0, 1], [1, 0]])
    check_matrix(eig - target - Matrix([0, other-q]), "ordered unitary conjugacy")
    check_matrix(swap*eig + q*target - Matrix([0, 1-q*other]), "unitary swap")
    print("PASS  deck-generator congruences for reflection and unitary interchange")


if __name__ == "__main__":
    intrinsic_scalar()
    single_rotation()
    homogeneous_sphere()
    lens_weights()
