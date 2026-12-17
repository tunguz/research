"""Exact coefficient checks for tilt_zero.md. No numerical data are used."""

import sympy as sp


def zero(expr):
    assert sp.cancel(expr) == 0


def angular():
    M = sp.Symbol("M", positive=True)
    K = 8 * M**3 * (1 - M) ** 2 * (1 - 2 * M)
    Z = -2 * sp.log(8 * M**3 * (1 - M))
    d2 = 4 * sp.pi**2 * (3 * M - 1) / (25 - 35 * M)
    end = {M: sp.Rational(1, 2)}
    zero((Z.diff(M) / K.diff(M)).subs(end) - 16)
    zero((d2.diff(M) / (2 * d2 * K.diff(M))).subs(end) + sp.Rational(32, 3))
    print("PASS double-end logarithm and phase derivative")


def affine():
    a, L, l, K = sp.symbols("a L l K", positive=True)
    m, q = (2 * L - 1) / (6 * L), (2 * a - 1) / (2 * L)
    H = 8 * m * (m - q) * (1 - 2 * m) * ((1 - m) ** 2 - q**2) / (3 * L)
    zero(m + q - (L - 2 + 3 * a) / (3 * L))
    zero(H.subs({L: 2, a: 0}) - sp.Rational(1, 24))
    # First law at U_L,tau=l and U_R,tau=2+16K.
    length = sp.Rational(3, 2) * (l * a + (1 - a) * (2 + 16 * K)) - 1
    Ka = (length - 2 + 3 * a) * H.subs(L, length)
    origin = {K: 0, a: 0}
    zero(Ka.subs(origin))
    zero(Ka.diff(K).subs(origin) - 1)
    zero(Ka.diff(a).subs(origin) - l / 16)
    print("PASS affine coefficients on all four rows")


def saddle():
    l, gamma = sp.symbols("l gamma", positive=True)
    z = sp.Symbol("z", real=True)
    r, B, T = sp.symbols("r B T", real=True)
    a = 1 / (1 + sp.exp(r))
    zero(sp.log(a * (1 - a)).diff(r) - (2 * a - 1))
    # log a = -T-B, z = log(K/a), T = N*d(0).
    scaled = z - T - B - gamma * (-T - B + sp.log(sp.exp(z) + l / 16)) + T + B
    f = z - gamma * sp.log(sp.exp(z) + l / 16)
    zero(scaled - gamma * T - gamma * B - f)
    at = {sp.exp(z): l / (16 * (gamma - 1))}
    zero(f.diff(z).subs(at))
    zero(f.diff(z, 2).subs(at) + (gamma - 1) / gamma)
    print("PASS slope term, scaled comparison and radial Hessian")


if __name__ == "__main__":
    angular()
    affine()
    saddle()
