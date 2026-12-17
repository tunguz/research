"""Exact local identities in contact_geometry.md. Run with Python and SymPy."""

import sympy as sp


def check(expr):
    if isinstance(expr, sp.MatrixBase):
        for term in expr:
            check(term)
    elif sp.factor(expr) != 0:
        raise ArithmeticError(expr)


def coordinates():
    g, P, r, V, C = sp.symbols("g P r V C", positive=True)
    a, d, sigma = sp.symbols("a d sigma")
    M = sp.Matrix
    # (k,c,V) -> (k,log B,log g). The entries a,d are k derivatives.
    left = M([[1, 0, 0], [a, 0, -1], [d, -V, -sigma]])
    check(left.det() + V)
    # (k,log B,log g) -> (g,S,r), using dP/P=dlogB-2dlogg,
    # dr/r=dk-dlogB and S=2(1-g)(P-g)-gr.
    dk, db, dg0 = sp.symbols("dk db dg0")
    dg, dp, dr = g * dg0, P * (db - 2 * dg0), r * (dk - db)
    ds = 2 * (1 - g) * (dp - dg) - 2 * (P - g) * dg - g * dr - r * dg
    right = M([dg, ds, dr]).jacobian([dk, db, dg0])
    check(right.det() + 2 * g * (1 - g) * P * r)
    check((right * left).det() - 2 * g * (1 - g) * P * r * V)
    check((right * left)[2, 2] - r)
    # Positive multipliers for the vertical derivative and the k component.
    alpha = 2 * (1 - g) / g
    check(right * M([1 / r + 1 / (alpha * P), 1 / (alpha * P), 0]) - M([0, 0, 1]))
    Fr, Frr, WC, kr = sp.symbols("Fr Frr WC kr")
    J = C * Fr
    L_at_zero = (WC * Fr + C * Frr / kr).subs(Fr, 0)
    check(J - C / alpha * (alpha * Fr))
    check(L_at_zero - C / (kr * alpha**2) * (alpha**2 * Frr))


def gauss():
    a, b, eta, kr, rc = sp.symbols("a b eta kr rc")
    M = sp.Matrix
    Rc = M([a, b, rc])
    Rk = eta * Rc + M([0, 0, 1 / kr])
    N = Rk.cross(Rc)
    check(kr * N - M([-b, a, 0]))
    kk, kc, cc = [M(sp.symbols(name + "1:4")) for name in ("A", "B", "C")]
    det = lambda U, V: U[0] * V[1] - U[1] * V[0]
    Jk = det(kk, Rc) + det(Rk, kc)
    Jc = det(kc, Rc) + det(Rk, cc)
    L = Jk - eta * Jc
    Omega = det(Rc, cc)
    II = M([[N.dot(kk), N.dot(kc)], [N.dot(kc), N.dot(cc)]])
    check(kr**2 * II.det() + Jc**2 + Omega * L)
    # Change of angle around the critical locus, with tangent (-J_c,J_k).
    check(-Jc * det(Rc, kc) + Jk * Omega - (Jc**2 + Omega * L))
    check(-Jc * Rk[:2, :] + Jk * Rc[:2, :] - L * Rc[:2, :])


def frame():
    # Resolve projected derivatives in the positive orthonormal basis (e,n).
    M = sp.Matrix
    b, bc, h, hc, hk, eta, etac, omega = sp.symbols("b bc h hc hk eta etac omega")
    # b=sqrt(q). Z_k=eta*b*e-h*n. Differentiate at fixed k.
    zcc = M([bc, b * omega])
    zkc = M([etac * b + eta * bc + h * omega, eta * b * omega - hc])
    check((zkc - eta * zcc)[1] / b + hc / b)
    ellc = sp.Symbol("ellc")
    # W log(ell_c)=eta_c and W log(sqrt(q))=(Z_kc-eta*Z_cc).e/b
    kappa = omega / b
    check((zkc - eta * zcc)[0] / b - etac - h * kappa)
    lam = b / ellc
    T_ell = (hk - eta * hc) * ellc
    T_theta = -hc * zkc[1] / b + hk * omega
    check(T_theta - hc**2 / b - lam * kappa * T_ell)


if __name__ == "__main__":
    coordinates()
    gauss()
    frame()
    print("PASS coordinate, curvature and angle identities")
