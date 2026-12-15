"""Exact checks for the odd ADM Hessian on a two-torus invariant four-slice."""
import sympy as s


def mat(prefix):
    return s.Matrix(2, 2, s.symbols(prefix + '0:4'))


def symmetric(prefix):
    a, b, c = s.symbols(prefix + '0:3')
    return s.Matrix([[a, b], [b, c]])


def momentum():
    # Work in separate orthonormal bases. C is the spatial connection matrix.
    C = mat('C')
    E = s.eye(4)
    E[2:, :2] = C.T
    H = E.T * E
    pi = s.zeros(4)
    p, j, r = symmetric('p'), mat('j'), symmetric('r')
    pi[:2, :2] = p
    pi[2:, 2:] = r
    pi[:2, 2:] = j
    pi[2:, :2] = j.T
    U = E*pi*E.T
    m = U[:2, :2]
    v = U[2:, 2:]
    L = 2*U[:2, 2:]
    # Check the coefficient of each independent velocity, including mixed rows.
    dS, dV, dC = symmetric('dS'), symmetric('dV'), mat('dC')
    dE = s.zeros(4)
    dE[2:, :2] = dC.T
    dh = E.T*s.diag(dS, dV)*E + dE.T*E + E.T*dE
    diff = s.trace(pi*dh)-s.trace(m*dS)-s.trace(v*dV)-s.trace(L.T*dC)
    assert s.expand(diff) == 0
    # Total momentum trace and norm in the new coordinates.
    assert s.expand(s.trace(pi*H)-s.trace(m)-s.trace(v)) == 0
    diff = (s.trace((pi*H)**2)-s.trace(m*m)-s.trace(v*v)-s.trace(L.T*L)/2)
    assert s.expand(diff) == 0


def curvature():
    # Gauge C=0 at a point. By fibre inversion R is even in C and its jets.
    # Only products of two first derivatives contribute there. Set the base
    # and fibre metrics constant and compute the full coordinate Ricci scalar.
    dC = [mat('d0_'), mat('d1_'), s.zeros(2), s.zeros(2)]
    dH, ddH = [s.zeros(4) for _ in range(4)], {}
    indices = range(4)
    for i in indices:
        dH[i][:2, 2:] = dC[i]
        dH[i][2:, :2] = dC[i].T
        for j in indices:
            ddH[i, j] = s.zeros(4)
            ddH[i, j][:2, :2] = dC[i]*dC[j].T + dC[j]*dC[i].T

    def low(d, k, i, j):
        return (d[i][k, j]+d[j][k, i]-d[k][i, j])/2

    def gamma(k, i, j):
        return low(dH, k, i, j)

    def dg(x, k, i, j):
        rows = [ddH[x, a] for a in indices]
        return low(rows, k, i, j)-sum(dH[x][k, l]*gamma(l, i, j) for l in indices)

    R = 0
    for i in indices:
        for k in indices:
            R += dg(k, k, i, i)-dg(i, k, k, i)
            for l in indices:
                R += gamma(k, k, l)*gamma(l, i, i)-gamma(k, i, l)*gamma(l, k, i)
    F = dC[0][1, :]-dC[1][0, :]
    assert s.expand(R+F.dot(F)/2) == 0


if __name__ == '__main__':
    momentum()
    curvature()
    print('PASS canonical one-form, momentum trace and norm, torus curvature term')
