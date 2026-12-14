"""Direct five-dimensional check of the stationary response.

Build the metric and perturbation, take coordinate derivatives, and
contract Christoffels. No reduction, gauge, or twist equations are
used in computing the Einstein residual.
"""
from functools import lru_cache
import flint
import sympy as sp
from lift import s, y, c, R, L, solution

u, W, V = sp.symbols('u W V')  # cos(theta), P_ell(u), P_ell'(u)
indices = range(5)  # scaled time, psi, phi, y, u


symbols = s, y, R, u, W, V
if hasattr(flint.fmpz_mpoly_ctx, 'get'):
    polys = flint.fmpz_mpoly_ctx.get(tuple(map(str,symbols))).gens()
else:
    polys = flint.fmpz_mpoly.gens(len(symbols))
one = polys[0]**0


@lru_cache(None)
def polynomial(f):
    """Convert a SymPy integer polynomial into sparse FLINT form."""
    if f.is_Integer:
        return one*int(f)
    if f.is_Symbol:
        return polys[symbols.index(f)]
    if f.is_Pow and f.exp.is_Integer and f.exp>=0:
        return polynomial(f.base)**int(f.exp)
    if f.is_Mul or f.is_Add:
        p = polynomial(f.args[0])
        for arg in f.args[1:]:
            p = p*polynomial(arg) if f.is_Mul else p+polynomial(arg)
        return p
    raise ValueError(f)


class Fraction:
    """Rational function, with exact cancellation to keep degrees small."""
    def __init__(self,n,d=one):
        if not d:
            raise ZeroDivisionError
        if not n:
            self.n, self.d = one*0, one
            return
        a = n.gcd(d)
        self.n, self.d = n//a, d//a

    def __add__(self,b):
        if not b.n:
            return self
        if not self.n:
            return b
        return Fraction(self.n*b.d+self.d*b.n,self.d*b.d)

    def __sub__(self,b):
        if not b.n:
            return self
        return Fraction(self.n*b.d-self.d*b.n,self.d*b.d)

    def __mul__(self,b):
        if not self.n or not b.n:
            return zero
        return Fraction(self.n*b.n,self.d*b.d)


@lru_cache(None)
def convert(q):
    n,d = q.as_numer_denom()
    return Fraction(polynomial(n),polynomial(d))


zero = convert(sp.S.Zero)
two = convert(sp.Integer(2))
four = two+two
half = convert(sp.S.Half)


def derivative(q, i):
    if i < 3 or not q:
        return sp.S.Zero
    if i == 3:
        return q.diff(y) + q.diff(R)*(y**3/(3*(y+c)**3)-R)/y
    return q.diff(u) + V*q.diff(W) + (2*u*V-L*W)*q.diff(V)/(1-u**2)


def metrics():
    gram, D, dl, dd, k, da = solution()[:6]
    x = y+s
    eta = sp.Matrix([[1,0,0,0,0],[0,1,u/2,0,0]])
    d_eta = da * sp.Matrix([[0,0,-(1-u**2)*V,0,0]])
    sphere = sp.diag(0,0,x*(1-u**2)/4,0,x/(4*(1-u**2)))
    radial = sp.diag(0,0,0,1/(4*D),0)
    g = eta.T*gram*eta + sphere + radial
    h = W*(eta.T*dl*eta + (k-dd)*sphere - dd*radial)
    cross = eta.T*gram*d_eta
    return g, h+cross+cross.T


def check():
    metric, fluctuation = metrics()
    print('Constructed the metric and its variation',flush=True)
    def array(f):
        return {(i,j):convert(f[i,j]) for i in indices for j in indices}
    g,h = array(metric),array(fluctuation)
    inv = array(metric.inv())
    def dot(a,b):
        return {(i,j):sum((a[i,k]*b[k,j] for k in indices),zero)
                for i in indices for j in indices}

    di = dot(dot(inv,h),inv)  # minus the variation of the inverse

    @lru_cache(None)
    def derivatives(change,i,j,a):
        if a<3:
            return sp.S.Zero
        return derivative((fluctuation if change else metric)[i,j],a)

    @lru_cache(None)
    def lower(change,i,j,k,b):
        def term(a,i,j):
            v = derivatives(change,min(i,j),max(i,j),a)
            return convert(v if b is None else derivative(v,b))
        return half*(term(j,i,k)+term(k,i,j)-term(i,j,k))

    @lru_cache(None)
    def gamma(i,j,k,b=None):
        # Split the derivative into that of the inverse and
        # that of the lower-index connection. A derivative of the
        # inverse gives -g^(-1) (partial g) Gamma.
        q,r = zero,zero
        if b is not None and b<3:
            return q,r
        for a in indices:
            z = lower(False,a,j,k,b)
            dz = lower(True,a,j,k,b)
            if b is not None:
                for t in indices:
                    ga,dga = gamma(t,j,k)
                    dg = convert(derivatives(False,a,t,b))
                    dh = convert(derivatives(True,a,t,b))
                    z = z-dg*ga
                    dz = dz-dg*dga-dh*ga
            q = q+inv[i,a]*z
            r = r+inv[i,a]*dz-di[i,a]*z
        return q,r

    for i in indices:
        for j in range(i,5):
            e,de = four*g[i,j],four*h[i,j]
            for a in indices:
                q,r = gamma(a,i,j,a)
                z,dz = gamma(a,i,a,j)
                e,de = e+q-z,de+r-dz
                for b in indices:
                    A,dA = gamma(a,a,b)
                    B,dB = gamma(b,i,j)
                    C,dC = gamma(a,j,b)
                    D,dD = gamma(b,i,a)
                    e = e+A*B-C*D
                    de = de+dA*B+A*dB-dC*D-C*dD
            if e.n or de.n:
                raise ArithmeticError(i,j,e.n,de.n)
        print('PASS  exact Einstein and first variation through row',i,flush=True)


if __name__ == '__main__':
    check()
