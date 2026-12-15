"""Audit the Kerr mode by geometry at the two ends, without solver imports."""
from pathlib import Path

import numpy as np
import sympy as sy


def exact():
    """Transform the equal-spin BL metric to the affine chart."""
    s, R, C, y = sy.symbols("s R C y", positive=True)
    OH = sy.sqrt(1 + 1 / (2 * s))
    mass = 2 * s * (1 + s)**2
    a = s * OH / (1 + s)
    D = 1 + R**2 - mass * (1 - a**2) / R**2 + mass * a**2 / R**4
    B = 1 + mass * a**2 / R**4
    W = mass * a / (R**4 * B)
    assert sy.simplify(D - (R**2 - s)**2 * (R**2 + 1 + 2*s) / R**4) == 0
    assert sy.simplify(W.subs(R, sy.sqrt(s)) - OH) == 0
    # BL coframe dT,dR,eta-W dT in the basis (dv,drho,eta).
    J = sy.Matrix([[C, -B/(C*D), 0], [0, sy.sqrt(B)/C, 0],
                   [C*(OH-W), 0, 1]])
    G = J.T @ sy.diag(-D/B, 1/D, R**2 * B) @ J
    expected = sy.Matrix([
        [C**2 * (R**2-s)**2 / (2*s*R**2), 1, C*OH*(R**2-s**2/R**2)],
        [1, 0, 0],
        [C*OH*(R**2-s**2/R**2), 0, R**2+s**2*(1+2*s)/R**2]])
    assert all(sy.simplify(e) == 0 for e in (G-expected))
    # Angular eigenvalue on CP1 with curvature 4.
    Y = (3*y**2 - 1) / 2
    assert sy.expand(4*sy.diff((1-y**2)*sy.diff(Y, y), y) + 24*Y) == 0
    # Completing the square in the radial electric field of a massive vector.
    assert sy.simplify(R*B*sy.diff(W, R) + 4*W) == 0
    cost = R**2 * (R**4 + mass*a**2)**2 * (8 + 24/R**2 - 16*W**2)
    poly = sy.Poly(sy.cancel(cost).subs(R, sy.sqrt(y+s)).subs(s, sy.Rational(7, 5)), y)
    assert poly.degree() == 5 and all(v > 0 for v in poly.all_coeffs())
    print("Proca positivity coefficients", poly.all_coeffs())


def read(filename):
    with np.load(filename) as f:
        assert f['tau'] == 0 and list(f['degrees']) == [2]
        assert f["points"][0] == 0 and f["points"][-1] == 1
        assert f["om"].real == 0 and f["om"].imag > 0
        a = f["values"].real
        assert np.max(abs(f["values"].imag)) == 0
        # Evaluate the left-Radau polynomial at the missing right endpoint
        # using discrete Chebyshev orthogonality on a reflected grid.
        n = int(f["counts"][-1])
        t = np.pi * np.arange(n) / (2*n-1)
        weights = 2*(-1.)**(n-1+np.arange(n)) / ((2*n-1)*np.cos(t))
        weights[0] *= 0.5
        assert np.max(abs(weights @ np.polynomial.chebyshev.chebvander(
            -np.cos(2*t), n-1) - 1)) < 1e-12
        return float(f["scale"]), float(f["om"].imag), a[0], weights @ a[-n:]


def check(A, sigma, h, H):
    # P2 normalized to unit L^2(dmu). Archive indices 0,5,6,7 give vv,
    # eta^2, horizontal trace/sqrt(2), and v-mu (before normalization).
    s = 7/5
    C = 2*np.sqrt(2*s*(1+s))*(2/s - 1/(1+s))
    lam = C*sigma
    X = s
    B = 2*s*(1+s)
    Xz = 2*np.sqrt(s)*A*np.sqrt(2*(1+s))/C
    Bz = -2*s*Xz
    displacement = -h[0]/(2*A*lam)
    length = h[5] + displacement*Bz
    shear = lam*length/2
    # Trace of the perturbed horizon deformation tensor. Only the mu
    # component of the angular drift contributes to the divergence.
    terms = np.array([shear/B, lam*(4*h[6]/np.sqrt(2) + displacement*Xz)/X,
                      24*h[7]/(np.sqrt(12)*X), 24*A*displacement/X])
    anisotropy = (A/C)**2*(H[5]-4*H[6]/np.sqrt(2))
    assert abs(length) > 0.1*(abs(h[5]) + abs(displacement*Bz))
    assert abs(terms.sum()) < 1e-6*abs(shear/B)
    assert abs(length/anisotropy - 3.620644) < 1e-5
    print(f"boundary growth   {sigma:.14g}")
    print(f"affine growth     {lam:.14g}")
    print(f"displacement      {displacement:.14g}")
    print(f"fibre metric      {length:.14g}")
    print(f"fibre deformation {shear:.14g}")
    print(f"Raychaudhuri trace / sum(abs(terms))    {terms.sum()/abs(terms).sum():.9g}")
    print(f"Raychaudhuri trace / fibre deformation  {terms.sum()/(shear/B):.9g}")
    print(f"FG anisotropy     {anisotropy:.14g}")
    print(f"fibre metric / FG anisotropy    {length/anisotropy:.14g}")


if __name__ == "__main__":
    exact()
    check(*read(Path(__file__).resolve().parents[1]/"qnm_axis"/"axis_0.0.npz"))
