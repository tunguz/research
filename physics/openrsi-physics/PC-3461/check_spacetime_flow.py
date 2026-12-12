"""Check the five-dimensional Einstein equation against Lean's InteriorFlow.

Use exact SymPy expressions on the open interval where G, P, Q are positive.
The first-order equations alone leave one radial residual. Its numerator
vanishes by InteriorFlow.energy_zero in lean/Interior.lean.inc.
"""

from functools import lru_cache
from itertools import combinations_with_replacement

from sympy import Matrix, S, cancel, diag, diff, symbols


G, P, Q, R, u, v, omega, k, c, L, r = symbols("G P Q R u v omega k c Lambda r")
# u and v are the logarithmic derivatives of G and P with respect to x.
H1 = P/G - 2*c - 2*L*G
H2 = k**2/(G*P**2) - P/G - 2*L*G
flow = {
    G: G*u, P: P*v, Q: R, R: -2*c - 6*L*G,
    u: (H1 - R*u)/Q, v: (H2 - R*v)/Q, omega: k/(G*P**2),
}
energy = R*(2*u + v) - Q*(u**2 + u*v + v**2) - 2*H1 - H2

# Coordinate order (advanced time, radius, orbit coordinate, two angles).
coords = ("v", "r", "x", "phi1", "phi2")
indices = range(len(coords))
theta = Matrix([r, 0, 0, 1, omega])
metric = diag(-G*c*r**2, 0, G/Q, 0, Q/(G*P)) + P*theta*theta.T
metric[0, 1] = metric[1, 0] = G
inverse = metric.inv().applyfunc(cancel)


@lru_cache(None)
def partial(expr, i):
    if i == 1:
        return diff(expr, r)
    if i == 2:
        return cancel(sum(diff(expr, var)*rate for var, rate in flow.items()))
    return S.Zero


@lru_cache(None)
def christoffel(i, a, b):
    return cancel(sum(
        inverse[i, j] * (partial(metric[j, a], b) + partial(metric[j, b], a)
                         - partial(metric[a, b], j))
        for j in indices
    ) / 2)


def ricci(a, b):
    C = christoffel
    return cancel(sum(
        partial(C(i, a, b), i) - partial(C(i, a, i), b)
        + sum(C(j, i, j)*C(i, a, b) - C(i, a, j)*C(j, b, i) for j in indices)
        for i in indices
    ))


def normal_curvature(i, j):
    # At r=0, l=partial_v, n=partial_r/G. Since g_vr=G and the other
    # components g_va vanish there, R(l,n,i,j) equals R^r_{r i j}.
    C = christoffel
    return (partial(C(1, j, 1), i) - partial(C(1, i, 1), j)
            + sum(C(1, i, m)*C(m, j, 1) - C(1, j, m)*C(m, i, 1)
                  for m in indices)).subs(r, 0)


def check_zero(expr, label):
    residual = cancel(expr)
    if residual != 0:
        raise ArithmeticError(f"{label} has residual {residual}")


def main():
    check_zero(metric.det() + G**2, "metric determinant")
    print("PASS  det(g5) = -G^2")
    for a, b in combinations_with_replacement(indices, 2):
        expected = energy/(2*Q) if a == b == 2 else S.Zero
        check_zero(ricci(a, b) - L*metric[a, b] - expected,
                   f"Einstein equation ({coords[a]}, {coords[b]})")
    print("PASS  all 15 components give Ric(g5) - Lambda g5 = energy dx^2/(2Q)")

    h = {2: -u, 3: P/G, 4: P*omega/G}
    dh = {(i, j): partial(h[j], i) - partial(h[i], j)
          for i in h for j in h if i < j}
    for (i, j), value in dh.items():
        check_zero(normal_curvature(i, j) - value/2, f"normal curvature ({i},{j})")
    twist = h[2]*dh[3, 4] - h[3]*dh[2, 4] + h[4]*dh[2, 3]
    check_zero(twist + k/G**3, "signed twist")
    print("PASS  R(l,n,i,j) = dh(i,j)/2 and signed twist = -k/G^3")


if __name__ == "__main__":
    main()
