"""Independent rational checks of the native primitives, sweep and Jacobian."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class R:
    """Exact rational endpoints. Multiplication enumerates the four corners."""
    lo: F
    hi: F

    def __post_init__(self):
        object.__setattr__(self, "lo", F(self.lo))
        object.__setattr__(self, "hi", F(self.hi))
        if self.lo > self.hi:
            raise ValueError("ordered endpoints required")

    def __add__(self, x):
        x = point(x)
        return R(self.lo+x.lo, self.hi+x.hi)

    __radd__ = __add__

    def __neg__(self):
        return R(-self.hi, -self.lo)

    def __sub__(self, x):
        return self + (-x)

    def __mul__(self, x):
        x = point(x)
        v = [a*b for a, b in product((self.lo, self.hi), (x.lo, x.hi))]
        return R(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = point(x)
        if x.lo <= 0:
            raise ValueError("nonpositive")
        return self*R(1/x.hi, 1/x.lo)

    def hull(self, x):
        x = point(x)
        return R(min(self.lo, x.lo), max(self.hi, x.hi))

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def mig(self):
        if self.lo <= 0 <= self.hi:
            return F(0)
        return min(abs(self.lo), abs(self.hi))

    def sq(self):
        return R(self.mig()**2, self.mag()**2)


def point(x):
    return x if isinstance(x, R) else R(x, x)


def flatten(data):
    if isinstance(data, R):
        yield data.lo
        yield data.hi
    elif isinstance(data, (int, F, float)):
        if F(float(data)) != data:
            raise ValueError(f"test fixture not dyadic {data}")
        yield F(data)
    else:
        for item in data:
            yield from flatten(item)


def direct_block(cells, i, j):
    """Integral majorants, recomputed for each i,j without kernel histories."""
    dx = F(1, len(cells))
    L, K, radius, U, N, G, b, d, J, Y = cells[i]
    Ls, _, rs, Us, _, _, _, _, _, Ys = cells[j]
    axis = cells[0][0].hi
    P = G*N.sq()
    source = N*(2*radius*P-3*d)
    rows = [[], []]
    for channel in (0, 1):
        H = weighted = point(0)
        for k in range(j, i+1):
            l, _, r, u, n, _, lapse, _, _, y = cells[k]
            if k:
                q = rs/r
                rho = R(q.lo, min(q.hi, 1))
            else:
                rho = R(0, 1)
            if channel:
                V = rho/Ls
                A = 4*n*l*V
            else:
                term = rho*(Us+Ys)
                V = (y-2*n-term)*Ls
                A = 4*n*l*(y-u-term)*Ls
            length = R(0, dx) if k in (i, j) else point(dx)
            H += A*length
            weighted += A*r*lapse*length
        if i == 0:
            B = R(0, F(1, 2))*A*K*b/K.sq()
        else:
            B = weighted/radius.sq()
        dvar = d*H+B
        fvar = (6*P-3*J)*V + source*H - 3*N*B
        if channel == 0:
            dvar += 2*Ls*(P-J)
            fvar += (2*N*P*(1+2*(radius*N).sq())-6*N*(P-J))*Ls
        rows[0].append(dx*axis*dvar.mag())
        rows[1].append(dx*axis*L.hi**2*fvar.mag())
    if j == 0:
        rows[0][0] += axis*d.hi
        rows[1][0] += axis*L.hi**2*source.mag()
    if i == j:
        rows[1][0] += 2*axis*L.hi**2*source.mag()
    return rows[0]+rows[1]


def jac_fixture(n, seed):
    # Synthetic signed boxes, including sign-straddling inputs. Both
    # constant and variable lapse-density ranges exercise the two histories.
    rng = Random(seed)
    def signed():
        x = rng.randint(-20,20)
        return R(F(x-1, 16), F(x+1, 16))
    def positive():
        x = rng.randint(10,20)
        return R(F(x, 16), F(x+1, 16))
    k = R(F(15,16), F(17,16)) if seed % 2 else point(1)
    return [(k, k, k*R(F(i, n), F(i+1, n)), signed(), signed(),
             positive(), positive(), positive(), positive(), signed()) for i in range(n)]


def exp_negative(x):
    terms = [(-x)**j/factorial(j) for j in range(22)]
    return R(sum(terms), sum(terms[:-1]))


def take(it, n):
    return [next(it) for _ in range(n)]


def pair(it):
    return next(it), next(it)


class Native(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="negative-probe-", dir="/tmp")
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.exe = Path(cls.tmp.name) / "probe"
        subprocess.run(["clang++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-fno-fast-math",
                        "-ffp-contract=off", "-frounding-math", str(HERE/"probe.cpp"),
                        "-o", str(cls.exe)], check=True)

    def probe(self, mode, n, rows, failure=None):
        values = list(flatten(rows))
        data = struct.pack(f"<{len(values)}d", *values)
        resp = subprocess.run([self.exe, mode, str(n)], input=data, capture_output=True)
        if failure is not None:
            self.assertNotEqual(resp.returncode, 0)
            self.assertIn(failure, resp.stderr.decode())
            return
        self.assertEqual(resp.returncode, 0, resp.stderr.decode())
        return iter([F(v) for (v,) in struct.iter_unpack("<d", resp.stdout)])

    def contains(self, it, expected):
        expected = point(expected)
        lo, hi = pair(it)
        self.assertLessEqual(lo, expected.lo)
        self.assertGreaterEqual(hi, expected.hi)

    def test_all_signs(self):
        examples = [R(-2,-1), R(-3,0), R(-1,2), R(0,1), R(3,4), point(0),
                    R(-0.1,0.7), R(1.1,1.2), R(-1.1,-0.9),
                    R(-2**-1074,2**-1074), R(-2**-1022,0)]
        rows = list(product(examples, examples, [R(0.3,0.6)], [-2,-0.3,0,0.75]))
        it = self.probe("arithmetic", len(rows), rows)
        for x, y, z, c in rows:
            for v in (x+y, x-y, x*y, x*F(c), x.sq(), x/z, x/z.hi, x.hull(y), x.hull(0)):
                self.contains(it, v)
            self.assertEqual(pair(it), (x.mag(), x.mig()))
            self.contains(it, point(1)/z)
        self.assertEqual(list(it), [])

    def test_reject(self):
        self.probe("damp", 1, [R(0, 1)], "duration")
        self.probe("arithmetic", 1, [point(1), point(1), point(0), -2], "denominator")

    def test_attenuation(self):
        xs = [point(F(i, 4096)) for i in range(65)]+[R(0.001,0.002), R(0, F(1,64))]
        it = self.probe("damp", len(xs), xs)
        for x in xs:
            self.contains(it, exp_negative(x.hi).hull(exp_negative(x.lo)))
            self.assertGreaterEqual(next(it), x.hi/(1-x.hi))
        self.assertEqual(list(it), [])

    def test_moments(self):
        rng = Random(42)
        data = [R(*sorted([rng.uniform(-3,2), rng.uniform(-2,3)])) for _ in range(1024)]
        it = self.probe("moment", len(data), data)
        mass = [point(0) for _ in range(4)]
        for i, x in enumerate(data):
            for p in (1,2,3):
                def primitive(end):
                    if end == 0:
                        return x/p
                    return (mass[p]+x*(end**p-i**p)/p)/end**p
                self.contains(it, primitive(i).hull(primitive(i+1)))
                mass[p] += x*((i+1)**p-i**p)/p
        self.assertEqual(list(it), [])

    def test_incidence(self):
        data = []
        for n in (8,512,1024):
            for i in range(n):
                for a,b in [(point(1),point(1)), (point(F(3,4)), point(F(1,2))),
                            (R(0.71,0.72),R(0.70,0.71))]:
                    data.append((n,n*4,i,a,b))
        it = self.probe("feet", len(data), data)
        for n,o,i,a,b in data:
            lo, hi = pair(it)
            x = o*(1-a.hi*F(n-i,n))
            y = o*(1-b.lo*F(n-i-1,n))
            first, last = max(0,-((-x)//1)-1), min(o-1,y//1)
            self.assertTrue(0 <= lo <= first <= last <= hi < o)
            if a.hi == a.lo and b.hi == b.lo:
                self.assertEqual((lo,hi), (first,last))
        self.assertEqual(list(it), [])

    def test_jacobian(self):
        for seed in range(5):
            data = jac_fixture(8, seed)
            it = self.probe("jacobian", len(data), data)
            for i in range(len(data)):
                for j in range(i+1):
                    ref = direct_block(data, i, j)
                    for calc, exact in zip(take(it,4),ref,strict=True):
                        self.assertGreaterEqual(calc, exact, (seed,i,j))
                        self.assertLessEqual(calc-exact, (1+exact)/10**12, (seed,i,j))
            self.assertEqual(list(it), [])

    def test_both_point_terms(self):
        # R=0, V=H=B=0 in the density input channel, and P=J.
        # An arbitrary nonzero d isolates the two point charges.
        data = [[point(1),point(1),point(0),point(0),point(0),point(1),point(1),
                 point(2),point(0),point(0)]]
        it = self.probe("jacobian",1,data)
        self.assertEqual(next(it), 2)
        # Nonzero F. The exact rational oracle includes both m,z charges at the axis.
        data = jac_fixture(1,55)
        it = self.probe("jacobian",1,data)
        self.assertGreaterEqual(take(it,4)[2],direct_block(data,0,0)[2])

    def test_column(self):
        # Verify the witness and the endpoint update, independently of the
        # native choice of iterate. Closed incidence sets overlap.
        n, o = 8, 32
        rng = Random(7)
        step = F(1,128)
        def sample(k):
            return [F(rng.randrange(1,9),16) for _ in range(k)]
        blocks = [[sample(4) for j in range(i+1)] for i in range(n)]
        cover = [(max(0,4*i-1),min(o-1,4*i+4)) for i in range(n)]
        start, force = [sample(2) for _ in range(o)], [sample(2) for _ in range(n)]
        it = self.probe("column",n,[point(step),blocks,cover,start,force])
        self.assertGreater(next(it), 1)
        maximum = pair(it)
        trial, accepted, terminal = [[pair(it) for _ in range(n)] for _ in range(3)]
        rates, final = [[pair(it) for _ in range(o)] for _ in range(2)]
        self.assertEqual(accepted, terminal)
        self.assertEqual(maximum, tuple(map(max,zip(*accepted))))
        for k in range(2):
            rows = [force[i][k]+sum(b[2*k+h]*trial[j][h]
                                    for j,b in enumerate(row) for h in range(2))
                    for i,row in enumerate(blocks)]
            for j in range(o):
                self.assertGreaterEqual(rates[j][k], max(rows[i] for i,(a,b) in
                                                         enumerate(cover) if a<=j<=b))
                u = start[j][k]
                if k:
                    e = exp_negative(step)
                    endpoint = e.hi*u+(1-e.lo)*rates[j][k]
                else:
                    endpoint = u+step*rates[j][k]
                self.assertGreaterEqual(final[j][k], endpoint)
            for i,(lo,hi) in enumerate(cover):
                need = max(v[k] for v in start[lo:hi+1])+step*max(v[k] for v in rates[lo:hi+1])
                self.assertLessEqual(need, accepted[i][k])
                self.assertLessEqual(accepted[i][k], trial[i][k])
        self.assertEqual(list(it), [])

    def test_constraints(self):
        # For constant L and M, K=L, U=Y=M/L^2, N=U/2. Integrate G,
        # b and J with positive Taylor coefficients, no transport program.
        n = 8
        for alpha,guard in product((F(1,8),F(-1,8)), (F(0),F(1,1024))):
            prices = [0,0,0,alpha**2,alpha**2,0,abs(2*alpha),0,0,0,0]
            raw = list(map(point,(1,2*alpha,2*alpha,1,alpha,1,0)))
            it = self.probe("constraint",n,[guard,prices,[raw]*n])
            for i in range(n):
                vals = [R(*pair(it)) for _ in range(10)]
                source = pair(it)
                for y,sign in product([F(i,n),F(2*i+1,2*n),F(i+1,n)],[-1,1]):
                    L = 1+sign*guard/2
                    M = 2*alpha-sign*guard
                    U = M/L**2
                    N = U/2
                    r = L*y
                    z = (r*N)**2
                    self.assertLess(z, F(1,8))
                    def series(k):
                        # int_0^1 x^k exp(z x^2) dx, or just exp(z) for k=-1.
                        low = sum(z**j/(factorial(j)*(2*j+k+1 if k>=0 else 1))
                                  for j in range(12))
                        return R(low,low+2*z**12/factorial(12))
                    g, b = series(-1), series(0)
                    J = 2*N**2*series(2)
                    d = r*J
                    true = [L,L,r,U,N,g,b,d,J,U]
                    for actual, exact in zip(vals,true,strict=True):
                        self.assertLessEqual(actual.lo, point(exact).lo)
                        self.assertGreaterEqual(actual.hi, point(exact).hi)
                    if not guard:
                        self.assertGreaterEqual(source[0], d.mag())
                        self.assertGreaterEqual(source[1], (2*r*g*N**3-3*d*N-2*alpha).mag())
            self.assertEqual(list(it), [])


if __name__ == "__main__":
    unittest.main()
