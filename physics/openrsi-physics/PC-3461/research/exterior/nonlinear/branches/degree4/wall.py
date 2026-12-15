"""Degree-four linear interface map at the first even resonance, s = 7/5."""
import sys
from pathlib import Path
from functools import lru_cache
import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import axes_transfer as tr
import response as eq

s = tr.s0
y = eq.y
L = 20
c = 1+3*s
x = y+s
M = 2*s*(1+s)**2
d = s**2*(1+2*s)
e = M*d
B = y**2*(y+c)
D = B/x
balance = sp.diag(sp.Rational(1,32),1,sp.Rational(1,4))


def clean(A):
    return A.applyfunc(sp.cancel)


@lru_cache(maxsize=1)
def wall():
    """Return the 11 by 19 rational matrix on balanced (Y,P) and graph shift r.

    Rows 0..3 enforce symmetry and trace. 4..9 match the induced metric.
    Row 10 gives the scalar mean curvature divided by 2 sqrt((y+c)/x).
    """
    T = sp.symbols('v:19')
    r = T[-1]
    H,_ = tr.system()
    t = y/(y+c)
    op = H[0]+t*H[1]+t*t*H[2]
    def mat(a):
        return clean(sp.Matrix(a).jacobian(T))
    def apply(A):
        return A*sp.Matrix(T)
    def deriv(A):
        # Rows of A are linear forms with r coefficient zero.
        assert A[:,18].is_zero_matrix
        return clean(y*A.diff(y)+(A[:,:18]*op).row_join(sp.zeros(A.rows,1)))
    def dot(a):
        return apply(deriv(mat(a)))
    Y = balance.inv()*sp.Matrix(3,3,T[:9])*balance
    Z = eq.operators()[0].subs({eq.s:s,eq.t:t})
    S = eq.S.subs(eq.s,s)
    X = S.inv()*Y*S
    w = sp.Matrix([-1/x,-x+d/x])
    gram = sp.Matrix([[(-x-1+M/x)/e,-1/x],[-1/x,x+d/x]])
    z = w.col_join(sp.Matrix([-1]))
    h = clean(S.inv().T*(sp.diag(gram,0)-z*z.T/D)*S.inv())
    asym = h*Y-Y.T*h
    physical = mat([Y.trace(),asym[0,1],asym[0,2],asym[1,2]])
    dl = gram*(X[:2,:2]+X[:2,2:]*w.T)
    dw = D*gram*X[:2,2:]
    ell = (w.T*X[:2,2:])[0]-X[2,2]
    # kdot is y times the radial derivative of the angular trace variable.
    kdot = -sp.trace(Z*Y)/2
    kddot = dot([kdot])[0]
    k = ((3*y+2*c)*2*kdot+(y+c)*(kddot-kdot)+6*x*ell)/(L-2)
    a = -x*gram.inv()*(dot(dw)/y-(ell-k)*w.diff(y)+dl[:,1]/x)/(2*L)
    C = sp.Matrix([[1/y,0],[1/((s*s+d)*y),1]])
    g = C.T*(dl+y*r*gram.diff(y))*C
    a = C.inv()*a
    metric = mat([g[0,0],g[0,1],g[1,1],k+(2+t)*r,a[0],a[1]])
    U = 1+(t+y/x)/2
    bend = y*U.diff(y)+(t-y/x)*U/2+L/(y+c)
    scalar = mat([kdot-dot([ell])[0]/2+U*ell/2+bend*r])
    W = physical.col_join(metric).col_join(scalar)
    assert W.shape==(11,19)
    assert not W.subs(y,0).has(sp.zoo,sp.nan)
    return W


def seed_at_zero():
    H,_ = tr.system()
    v, = H[0].nullspace()
    return -2*v/v[4]


if __name__ == '__main__':
    W = wall()
    print('Wall map dimensions', W.shape)
    print('Origin data for unit horizon amplitude',
          (W.subs(y,0)[:,:18]*seed_at_zero()).T)
    print('Largest polynomial degree',
          max(sp.degree(q,y) for a in W for q in sp.fraction(a)))
