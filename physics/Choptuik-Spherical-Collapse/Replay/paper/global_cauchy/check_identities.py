"""Exact differential checks for selected formulas of the Cauchy supplement.

The calculations use formal first jets with the stated equations substituted.
No other code from the project or stored comparison output is used.
"""
import sympy as S


def verify(label, expr):
    remainder = S.cancel(expr)
    if remainder != 0:
        raise ArithmeticError(f"{label}: {remainder}")
    return 1


def along(expr, rule):
    missing = expr.free_symbols.difference(rule)
    if missing:
        raise ValueError(f"missing derivative rule for {missing}")
    return sum(expr.diff(var)*rule[var] for var in expr.free_symbols)


def bondi():
    # r differentiation at fixed central proper time U.
    r, g, b, n, l, nu, alpha, bu = S.symbols("r g b n l n_r alpha b_U")
    br = (g-b)/r
    lr = (2*b*n+r*(br*n+b*nu)-2*l)/(2*r)
    radial = {r: 1, g: 2*r*g*n*n, b: br, n: nu, l: lr,
              alpha: 4*r*n*lr, bu: (g*alpha-bu)/r}
    beta = (br+2*r*b*n*n)/2
    count = verify("Ur equation", along(beta-alpha, radial)+2*beta/r-4*l*n)
    count += verify("UU propagation", along(r*(bu-b*alpha-4*r*l*(l-b*n)), radial))
    # Differentiate h_t=bw+b_r r n at fixed radius, with t=U/2.
    w = 2*n+r*nu
    count += verify("wave", br*w+along(br*r*n, radial)-(2*w-3*n)*br-2*r*g*n**3)
    # At fixed diagonal time U_r = -1/b. Substitute the UU equation.
    b_time = b*alpha+4*r*l*(l-b*n)
    P_r = (2*r*n*n-alpha/b-(br-b_time/b)/b)/2
    D_r = (br-b_time/b)/b+b_time/b**2
    count += verify("diagonal lapse", r*D_r-(g/b-1))
    count += verify("diagonal metric",
                    2*r*P_r+r*D_r-2*r**2*((n-l/b)**2+(l/b)**2))
    return count


def interior():
    # t, v at r>0. L and E track radial constraints even off constraint.
    r, a, k, m, z, w, L, E, kv, at = S.symbols("r a k m z w L E k_v a_t")
    d = 1-2*m/r
    B = 2*k*m/r**2
    C = 2*z**2/(r*a)
    dt = {r: a, a: at, k: k*C, m: d*z**2/a, w: -k*d*z/r}
    dv = {r: k*d+L, a: a*B, k: kv, m: w**2/k+E, z: -a*w/r}
    count = verify("L evolution", a*B-along(k*d, dt))
    count += verify("E evolution", along(dt[m], dv)-along(w**2/k, dt)-C*(m*L/r-E))
    regular = {L: 0, E: 0}
    count += verify("scalar closed",
                    (along(w/r, dt)-along(z/r, dv)).subs(regular))
    count += verify("mixed Ricci",
                    (along(B, dt)+along(C, dv)).subs(regular)+4*a*k*m/r**3+4*z*w/r**2)
    om = -4*a*k
    count += verify("incoming focusing", along(a/om, dt)+2*z**2/(r*om))
    count += verify("outgoing focusing",
                    along(k*d/om, dv).subs(regular)+2*w**2/(r*om))
    count += verify("angular equation", r*a*B+om/4+a*k*d)
    return count


def added():
    # s increases to the past. T is the radial derivative on the graph.
    r, a, lam, m, Z, w, F, E, a_s, lam_v = S.symbols("r a l m Z w F E a_s l_v")
    d = 1-2*m/r
    H = 2*a*lam*m/(r*r*d)
    ds = {r: a, a: a_s, lam: H, m: d*Z**2/a+E, w: -lam*Z/r, F: Z+a*F/r}
    dv = {r: lam, a: H, lam: lam_v, m: d*w**2/lam, Z: -a*w/r, F: w+lam*F/r}
    count = verify("earlier constraint",
                   along(dv[m], ds)-along(ds[m]-E, dv)+2*w**2*E/(r*lam))
    count += verify("F_sv", along(ds[F], dv)-H*F/r)
    count += verify("F_vs", along(dv[F], ds)-H*F/r)
    off = 2*a*lam/d
    D_s = along(off, ds).subs(E, 0)/off
    D_v = along(off, dv)/off
    count += verify("s connection", D_s-a_s/a-2*Z**2/(r*a))
    count += verify("v connection", D_v-lam_v/lam-2*w**2/(r*lam))
    mixed = along(H/a, ds).subs(E, 0)+along(2*Z**2/(r*a), dv)
    count += verify("mixed connection", mixed+2*H/r+4*Z*w/r**2)
    count += verify("earlier angular equation", 1-d-2*r*H/off)
    T = (1/(2*a), 1/(2*lam))
    # N divided by sqrt(d).
    U = (-1/(2*a), 1/(2*lam))

    def inner(A, B):
        return off*(A[0]*B[1]+A[1]*B[0])

    count += verify("radial metric", inner(T, T)-1/d)
    count += verify("normal", inner(U, U)+1/d)
    count += verify("orthogonal", inner(T, U))
    acc = [T[0]*along(X, ds)+T[1]*along(X, dv)+C*X**2
           for X, C in zip(T, (D_s, D_v))]
    Upsi, Tpsi = (-Z/a+w/lam)/(2*r), (Z/a+w/lam)/(2*r)
    count += verify("radial K", d*inner(U, acc)+2*r*Upsi*Tpsi)
    count += verify("mass along graph",
                    (T[0]*ds[m]+T[1]*dv[m]).subs(E, 0)-r*r*d*(Upsi**2+Tpsi**2))
    return count


def gaussian():
    # Time components of Ric_ij for a general symmetric spatial metric.
    # H=spatial metric, L=H'/2. Compute the time-symbol contributions.
    # Use symmetric matrices for the inverse spatial metric, its second
    # fundamental form and the time derivative of that form.
    def sym(name):
        x, y, z, t, u, v = S.symbols(f"{name}0:6")
        return S.Matrix([[x, y, z], [y, t, u], [z, u, v]])

    inverse, L, Ldot = map(sym, ("i", "L", "Q"))
    shape = inverse*L
    count = 0
    for i in range(3):
        for j in range(i, 3):
            ric = Ldot[i, j]+L[i, j]*S.trace(shape)
            ric -= sum(shape[k, i]*L[j, k]+L[i, k]*shape[k, j] for k in range(3))
            count += verify(f"Gaussian {i}{j}",
                            ric-Ldot[i, j]-S.trace(shape)*L[i, j]+2*(L*inverse*L)[i, j])
    return count


if __name__ == "__main__":
    for block in (bondi, interior, added, gaussian):
        print(f"PASS  {block.__name__}  {block()} identities")
