"""Endpoint jet checks for the inhomogeneous estimate in quadratic.md."""
from pathlib import Path
import sys
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import axes_transfer as transfer


def jet(blocks, start):
    """Coefficients of u(1-u)v' - A(u)v through order three."""
    a, b, c = blocks
    I = sp.eye(a.rows)
    mat = sp.zeros((4-start)*a.rows)
    for i in range(start, 4):
        row = (i-start)*a.rows
        for j, value in enumerate([i*I-a, -(i-1)*I-b, -c]):
            col = row-j*a.rows
            if col >= 0:
                mat[row:row+a.rows, col:col+a.rows] = value
    return mat


def check():
    transfer.ctx.prec = 256
    H, O = transfer.system()
    roots, _ = transfer.hroots(H[0])
    assert roots[-1] < 3.5
    transfer.outer(O)
    h, o = jet(H, 0), jet(O, 1)
    assert h.shape == (72, 72) and o.shape == (54, 54)
    k, = h.nullspace()
    assert k[4] and len(h.col_join(sp.eye(72)[4, :]).rref()[1]) == 72
    Y = sp.Matrix(3, 3, k[:9]) * (-2/k[4])
    assert Y.is_lower and Y.diagonal() == sp.Matrix([[1, -2, 1]])
    assert len(o.rref()[1]) == 45
    print("Endpoint ranks 71, 45. With horizon amplitude fixed, rank 72.")
    print("Normalized leading Y in balanced frame", Y)
    # Linear coefficient of b/b0 with tau=(G'''/G)'(0).
    mu = sp.symbols("mu")
    s = transfer.s0
    m = s/(1+3*s)
    dG = m*mu**4/24
    Q = (1-3*m)*(1-mu**2)
    db = (sp.diff(Q*sp.diff(dG, mu), mu)+(2-4*m)*dG)/(2*m*(1-m))
    project = lambda v: 9*sp.integrate(v*sp.legendre(4,mu), (mu,-1,1))/2
    assert project(dG/m) == sp.Rational(1,105)
    assert project(db) == -sp.Rational(2,105)
    print("PASS  index gap, coupled jets and first-order Hopf coefficient", project(db))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
