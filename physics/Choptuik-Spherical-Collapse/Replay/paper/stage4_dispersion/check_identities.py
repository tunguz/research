"""Exact local identities for the dispersion proof. Requires SymPy.

The Ricci computation uses the four-dimensional metric in coordinates
(U,r,theta,phi). The second block checks constraint propagation before
the original cone. No program or saved estimate from the packet is read.
"""
from functools import lru_cache
import sympy as S


def check(name, expr):
    residue = S.cancel(S.trigsimp(expr))
    if residue != 0:
        raise ArithmeticError(f"{name}: {residue}")


def geometry():
    u, r, theta, phi = x = S.symbols("U r theta phi")
    g, b, f = (S.Function(name)(u, r) for name in ("g", "b", "psi"))
    metric = S.diag(-g*b, 0, r*r, r*r*S.sin(theta)**2)
    metric[0, 1] = metric[1, 0] = -g
    inverse = metric.inv()
    coords = range(4)

    @lru_cache(None)
    def conn(k, i, j):
        return S.cancel(sum(inverse[k, a]*(metric[i, a].diff(x[j])
                          + metric[j, a].diff(x[i])-metric[i, j].diff(x[a]))
                          for a in coords)/2)

    def ricci(i, j):
        return sum(conn(k, i, j).diff(x[k])-conn(k, k, i).diff(x[j])
                   + sum(conn(k, k, a)*conn(a, i, j)-conn(k, j, a)*conn(a, i, k)
                         for a in coords) for k in coords)

    n, l = f.diff(r), f.diff(u)
    h = f+r*n
    w = h.diff(r)
    q = r*n
    k = g/b-1

    def D(y):
        return 2*y.diff(u)-b*y.diff(r)

    box = sum(inverse[i, j]*(f.diff(x[i], x[j])
              -sum(conn(a, i, j)*f.diff(x[a]) for a in coords))
              for i in coords for j in coords)
    check("wave", g*r*box+D(h)-b.diff(r)*q)
    gr, br = 2*g*r*n*n, (g-b)/r
    # Highest jets first. The mixed scalar derivative is fixed by the wave.
    lr = (b*w+br*q-2*l)/(2*r)
    rel = [(b.diff(r, r), br.diff(r)), (g.diff(u, r), gr.diff(u)),
           (g.diff(r, r), gr.diff(r)), (b.diff(u, r), br.diff(u)),
           (b.diff(r), br), (g.diff(r), gr), (l.diff(r), lr)]
    last = b.diff(u)-b*g.diff(u)/g-4*r*l*(l-b*n)
    for i in coords:
        for j in range(i, 4):
            eq = ricci(i, j)-4*f.diff(x[i])*f.diff(x[j])
            check(f"Ricci {i}{j}", (eq-(last/r if i == j == 0 else 0)).subs(rel))
    check("propagate time equation", (r*last).diff(r).subs(rel))
    m = r*(1-b/g)/2
    check("radial mass", (m.diff(r)-b*q*q/g).subs(rel))
    check("incoming mass", (g*D(m)+(r*D(f))**2+r*last).subs(rel))
    rhs = (2*w-3*n)*br+2*r*g*n**3
    check("w transport", (D(w)-(D(h)-b.diff(r)*q).diff(r)-rhs).subs(rel))
    check("Q transport", r*(r*rhs-b*w)/b-((2*k-1)*r*w+2*(1+k)*q**3-3*k*q))
    # Compactified H equation, still using physical radius.
    check("H transport", (D(r*r*h)-r*r*(D(h)-br*q)-2*g*m*q+2*b*r*h))
    P, V, W = S.symbols("P V W")
    E = g*(b*P+V)
    norm = -g*b*P**2-2*g*P*V+W
    check("energy", E**2-g**2*V**2-g*b*(W-norm))
    vel = [P, V, S.Symbol("p_theta"), S.Symbol("p_phi")]
    acc = [-sum(conn(a, i, j)*vel[i]*vel[j] for i in coords for j in coords)
           for a in (0, 1)]
    check("energy derivative", sum(v*E.diff(z) for z, v in zip((u, r, P, V), [P, V]+acc))
          -(g*b).diff(u)*P**2/2-g.diff(u)*P*V)


def past():
    r, m, a, L, Z, T, ms = S.symbols("r m a L Z theta m_s")
    d = 1-2*m/r
    H = 2*a*L*m/(r*r*d)
    mv = d*T**2/L
    # Differentiate m_v in s and d Z^2/a in v using the two null equations.
    msv = sum(mv.diff(var)*jet for var, jet in
              ((r, a), (m, ms), (L, H), (T, -L*Z/r)))
    flux = d*Z**2/a
    fluxv = sum(flux.diff(var)*jet for var, jet in
                ((r, L), (m, mv), (a, H), (Z, -a*T/r)))
    check("past constraint", msv-fluxv+2*T**2*(ms-flux)/(r*L))
    check("past lapse", (H/a-(d.diff(r)*L+d.diff(m)*mv)/d)/L-2*(T/L)**2/r)


if __name__ == "__main__":
    geometry()
    past()
    print("PASS exact field, mass, transport, energy and earlier constraint identities.")
