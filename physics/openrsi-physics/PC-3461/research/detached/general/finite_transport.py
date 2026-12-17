"""Validated finite forward flow and curvature. See finite_transport.md."""

from hashlib import sha256
from pathlib import Path
from subprocess import run
from fractions import Fraction as Q
from tempfile import TemporaryDirectory
from flint import arb as A, ctx
import halfline_vertex as hv
import finite_tail
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
from math import isfinite
from argparse import ArgumentParser
import core_graph

budget_for = lru_cache(None)(finite_tail.budget)
table = [
    list(map(float, row.strip("{},").split(",")))
    for row in core_graph.TABLE.splitlines()
]

HEADER = r"""
#include <algorithm>
#include <array>
#include <cfloat>
#include <cassert>
#include <cmath>
#include <iostream>
#include <iomanip>
using namespace std;
"""
MAIN = r"""
using namespace raw;
I volumeUpper(I K){
  double a=11./32,b=.5;
  for(int i=0;i<24;i++){
    double t=(a+b)/2;
    I m=t;
    if((8*m*m*m*sq(1-m)*(1-2*m)).hi()<K.lo()) b=t;
    else a=t;
  }
  I m=b;
  return 2*m*m*m*(1-m);
}
int countsteps=0;
bool band(double g,double p,double d,double b,double c,double rx,double ry,
          double left,double right,int level){
  // Endpoints and the sum with d must be representable exactly.
  if(level>8)return false;
  try{
    const double offset=(right+left)/2, k=(right-left)/2;
    const double center=d+offset;
    assert(center-d==offset && offset-k==left && offset+k==right);
    Box v=seed(I(g,rx),I(p,ry),I(center,k),30,.25,b,c);
    I x(0,rx), y(0,ry), t(offset,k);
    I cap=volumeUpper(2*g*(1+x/2)*(p+y)*(d+b*x+c*y+t));
    for(int i=0;i<=340;i++){
      if(right<0){
        if(v.state()[4].hi()<0)return true;
      } else {
        auto z=v.state();
        I G=z[1],L=z[3];
        if((G*G*G*L).lo()>cap.hi())return true;
      }
      if(i<340){if(maximum(v.r)>1.e10)throw Bad{}; v=advance(v,.125);++countsteps;}
    }
  } catch(const Bad&){}
  double mid=(left+right)/2;
  return band(g,p,d,b,c,rx,ry,left,mid,level+1)
      && band(g,p,d,b,c,rx,ry,mid,right,level+1);
}
int outer(double g,double p,double d,double b,double c,double rx,double ry,
          double left,double right){
  countsteps=0;
  return (band(g,p,d,b,c,rx,ry,left,right,0) &&
          band(g,p,d,b,c,rx,ry,-right,-left,0))?countsteps:-1;
}
int main(){
  using namespace raw;
  double g,p,d,b,c,h,k;
  int steps;
  cout<<setprecision(17);
  while(cin>>g>>p>>d>>b>>c>>h>>k>>steps) {
    try {
      cout<<g<<' '<<p<<' '<<d<<' '<<b<<' '<<c<<' '<<h<<' '<<k<<' '<<steps;
      if(steps<0){
        double rx;
        cin>>rx;
        cout<<' '<<rx<<'\n';
        cout<<outer(g,p,d,b,c,rx,h,k,-steps*k)<<" bracketing"<<'\n';
        cout<<"end\n";continue;
      }
      double hx;
      cin>>hx;
      cout<<' '<<hx<<'\n';
      Box v=seed(I(g,hx),I(p,h),I(d,k),30,.25,b,c);
      for(int i=0;i<=steps;++i){
        if(i%8==0 || i==steps){
          cout<<i;
          for(int j=0;j<6;j++){
            double e=0;
            for(int l=0;l<6;l++) e+=abs(v.b[l][j])*v.r[l];
            cout<<' '<<v.c[j]<<' '<<wide(e);
            for(int l=0;l<9;l++)cout<<' '<<v.a[l][j];
          }
          cout<<'\n';
        }
        if(i<steps){if(maximum(v.r)>1.e10)throw Bad{}; v=advance(v,.125);}
      }
    } catch(const Bad&) {}
    cout<<"end\n";
  }
}
"""


def source():
    s = hv.raw_solver()
    assert (
        sha256(s.encode()).hexdigest()
        == "b0344dc368b17613d840e970f535ed25c9785ce0a50f5842bcd8371c956a3ab2"
    )
    s = hv.sub(s, "I rad,int N,double x)", "I rad,int N,double x,double b,double c)")
    s = hv.sub(s, "u.w={u.slope.mag(),u.dlambda.mag(),u.drad.mag()};", "u.w={0,0,0};")
    s = hv.sub(
        s,
        "D=input(rad,2);",
        """D=input(rad,2);
  G.a[0]=major.x/2;
  D.a[0]=b;D.a[1]=c;
  G.bounds(u);D.bounds(u);""",
    )
    s = hv.sub(
        s,
        "  T mG = gs.finish",
        """  if(!(g[0].x>wide(Gsum-g[0].x+gt+Gsum*0x1p-37) && Qsum+qt<.99)) throw Bad{};
  T mG = gs.finish""",
    )
    return HEADER + s + MAIN


def build(directory):
    p = Path(directory) / "forward.cpp"
    p.write_text(source())
    exe = p.with_suffix("")
    hv.compile_cpp(p, exe)
    return exe


def forward(exe, charts):
    charts = [c if len(c) == 9 else (*c, c[5]) for c in charts]
    data = "".join(" ".join(map(str, c)) + "\n" for c in charts)
    proc = run([exe], input=data, capture_output=True, text=True, check=True)
    blocks = proc.stdout.split("end\n")
    assert len(blocks) == len(charts) + 1 and not blocks[-1]
    for chart, block in zip(charts, blocks[:-1]):
        echoed, *lines = block.splitlines()
        assert list(map(float, echoed.split())) == list(chart)
        out = {}
        for line in lines:
            i, *y = line.split()
            assert len(y) == 66
            assert all(isfinite(float(t)) for t in y)
            out[int(i)] = [list(map(float, y[j : j + 11])) for j in range(0, 66, 11)]
        yield out


def upper(x):
    """Nonnegative rational upper bound, with a modest denominator."""
    v = A(x).abs_upper().fmpq()
    return Q((int(v.p) * 2**52 + int(v.q) - 1) // int(v.q), 2**52)


def around(r):
    return A(0, r)


class Jet:
    """Real value, first derivative and second derivative on a straight line."""

    def __init__(self, x, b=0, c=0):
        self.x, self.b, self.c = map(A, (x, b, c))

    def __neg__(self):
        return Jet(-self.x, -self.b, -self.c)

    def __add__(self, y):
        y = jet(y)
        return Jet(self.x + y.x, self.b + y.b, self.c + y.c)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = jet(y)
        return Jet(
            self.x * y.x,
            self.b * y.x + self.x * y.b,
            self.c * y.x + 2 * self.b * y.b + self.x * y.c,
        )

    __rmul__ = __mul__

    def inv(self):
        a = 1 / self.x
        return Jet(a, -a * a * self.b, a * a * (2 * a * self.b * self.b - self.c))

    def __truediv__(self, y):
        return self * jet(y).inv()

    def log(self):
        b = self.b / self.x
        return Jet(self.x.log(), b, self.c / self.x - b * b)

    def exp(self):
        x = self.x.exp()
        return Jet(x, x * self.b, x * (self.c + self.b * self.b))


def jet(y):
    return y if isinstance(y, Jet) else Jet(y)


def root(K):
    # K(m) strictly decreasing on (1/3,1/2)
    def k(x):
        return 8 * x**3 * (1 - x) ** 2 * (1 - 2 * x)

    left, right = A(".3333333333333334"), A(".5")
    assert 0 < K and K < k(left)
    for direction in [-1, 1]:
        u, v = left, right
        for _ in range(58):
            x = (u + v) / 2
            if k(x) > K if direction == -1 else not k(x) < K:
                u = x
            else:
                v = x
        if direction == -1:
            low = u
        else:
            high = v
    return low.union(high)


def physical(chart, q, box, w):
    g, p, d, b, c, h, k = map(A, chart[:7])
    assert h > 0 and k > 0
    lengths = (A(chart[8]) if len(chart) == 9 else h, h, k)
    gaps = [l - x.abs_upper() for l, x in zip(lengths, box)]
    assert all(x > 0 for x in gaps)
    a = max((abs(v) / l).abs_upper() for v, l in zip(w, gaps))
    z = [Jet(x, v) for x, v in zip(box, w)]
    x, y, t = z
    G = (1 + x / 2) * g
    P = y + p
    D = t + d + x * b + y * c
    K = G * P * D * 2
    mon = z + [u * v for i, u in enumerate(z) for v in z[i:]]

    def model(row):
        mid, err, *co = map(A, row)
        poly = sum((p * v for p, v in zip(mon, co)), Jet(mid))
        return poly + Jet(around(err), around(err * a), around(2 * err * a * a))

    return K, [model(r) for r in q]


def canonical(K, q, m):
    R, G, a, L, F, _ = q
    z = 3 * m - 1
    d = z.sqrt()
    L0 = 2 * (1 - m)
    alpha = 3 * m / (4 - 2 * m)
    beta = alpha**2 / 6 + A(1) / 8
    rho = A(1) / 2 - alpha / 3
    U = (G * G * G * L / (m**3 * L0)).log() / z
    E = (G / m).log() / z - U * rho
    chi = (E * alpha - U * beta) * z
    v = F / L
    e = (a - v * rho) / z
    t = (alpha * e - beta * v / z) * z
    factor = (-chi).exp() * A(2).sqrt()
    return (
        U,
        (R + t) * factor / d,
        E,
        e * factor,
        v * factor / (z * d),
        K / (m**3 * L0**2 * z**2),
    )


def components(V, m, i):
    _, R, E, Z, p, L = V

    def get(x):
        return getattr(x, i)

    y, e, z, u, l = map(get, [R, E, Z, p, L])
    N = (
        (6 - 8 * m) * e.abs_upper() ** 2
        + z.abs_upper() ** 2
        + (3 * m - 1).sqrt() * abs(R.x * e * z).abs_upper()
    ).sqrt()
    return u, (upper(y), upper(N), upper(l))


def zero():
    return (A(0),) * 3


def check(chart, q, rad):
    box = tuple(around(x) for x in rad)
    K, _ = physical(chart, q, box, zero())
    m = root(K.x)

    def data(w):
        return canonical(*physical(chart, q, box, w), m)

    V = data((A(0), A(0), A(1)))
    U = V[0].x
    R = V[1].x
    _, (_, N, _) = components(V, m, "x")

    if not (U > A("-.30") and R > A(".9") and R < A("1.1") and N < Q(1, 10)):
        return
    d = upper((3 * m - 1).sqrt())
    budget = budget_for(Q(-(-N * 200 // 1), 200), Q(-(-d * 20 // 1), 20), ".9", "1.1")
    pd, normal = components(V, m, "b")
    lower = pd.lower() - A(str(budget.linear(*normal)))
    if not lower > 0:
        return
    a, b = around(1 + box[0].abs_upper() / 2), around(1)
    U0 = data((a, b, A(0)))
    pw, co = components(U0, m, "b")
    dw = upper((abs(pw) + A(str(budget.linear(*co)))) / lower)
    tangent = around(A(str(dw)))
    G = A(chart[0]) * (1 + box[0] / 2)
    w = 2 * (1 - G)
    n0 = A(chart[3]) * (1 + box[0] / 2) + tangent
    n1 = A(chart[4]) + tangent
    if not (w - n1 > A(".9") * ((1 + w * w) * (1 + n0 * n0 + n1 * n1)).sqrt()):
        return
    # Increasing K along the stable graph at fixed pressure.
    D = A(chart[2]) + A(chart[3]) * box[0] + A(chart[4]) * box[1] + box[2]
    assert D + 2 * n0 > 0
    T = data((a, b, tangent))
    _, first = components(T, m, "b")
    p2, second = components(T, m, "c")
    lin = budget.linear(*second)
    quad = budget.quadratic(*first)
    result = Q(1, 2) + upper(A(str(upper(p2) + lin + quad)) / lower)
    return result


def fit(i, j, g, p):
    a, b, c, h, k, l = table[12 * i + j]
    x = g - (i + 0.5) / 32
    y = p - (j + 0.5) / 16
    return a + x * (b + h * x + k * y) + y * (c + l * y)


def proposal(exe, g, p):
    # Untrusted predictor only. The actual proof below recomputes enclosures.
    d = fit(int(32 * g), int(16 * p), g, p)
    b = c = 0.0
    for t in (
        (12, 15, 17, 20, 23, 26, 30, 31) if g < 0.095 else (16, 19, 22, 25, 28, 31, 31)
    ):
        row = next(forward(exe, [(g, p, d, b, c, 2**-25, 2**-32, 8 * t)]))[8 * t][4]
        d -= row[0] / row[4]
        b -= row[2] / row[4]
        c -= row[3] / row[4]
    return g, p, round(d * 2**44) * 2**-44, b, c


def geometry(q, rx, ry, l, sign, *, extended=False):
    g, p, d, b, c = map(A, q)
    X = around(rx)
    Y = around(ry)
    G = g * (1 + X / 2)
    P = p + Y
    D = d + b * X + c * Y
    # Every core satisfies the polynomial strip and the outer collar
    # covers all admissible D (also at tile seams).
    for i in range(11):
        if G > A(i + 1) / 32 or G < A(i) / 32:
            continue
        for j in range(3, 8):
            if P > A(j + 1) / 16 or P < A(j) / 16:
                continue
            assert abs(fit(i, j, G, P) - D) + l < A(5) / 8192
    t = D + around(l)
    K = 2 * G * P * t
    s = 2 * (1 - G) * (P - G) - t
    assert A(".0312") < G < A(".3335") and A(".248") < P < 0.5 and A(".134") < t < 0.5
    assert P - G > A(".029") and A(".365") < G + t < A(".532") and G + P + t > A(".746")
    assert (
        A(1) / 140 < K < A(".04388928" if extended else ".043")
        and G * G * P < A(7) / 128
        and A("-.205") < s < A(".268")
    )
    t = D + around(2**-9)
    s = 2 * (1 - G) * (P - G) - t
    assert s > 0 if sign == "+" else s < 0
    assert t > 0 and G * G * P < A(4) / 81
    # Only finite_tiles uses the wider angular bracket. Its outer
    # intervals are conditional on K < K_e, unlike the whole core.
    if not extended:
        assert 2 * G * P * t < A(".043")


def bracket(exe, q, rx, ry, r):
    # Opposite signs, including the two faces of the core.
    rows = []
    while r > 9:
        j = min(r - 9, 3)
        rows.append((*q, ry, 2**-r, -(2**j), rx))
        r -= j
    proc = run(
        [exe],
        input="".join(" ".join(map(str, v)) + "\n" for v in rows),
        capture_output=True,
        text=True,
        check=True,
    )
    outputs = proc.stdout.split("end\n")
    assert len(outputs) == len(rows) + 1 and not outputs[-1]
    total = 0
    for row, block in zip(rows, outputs[:-1]):
        echoed, answer = block.splitlines()
        assert list(map(float, echoed.split())) == list(row)
        n, label = answer.split()
        assert label == "bracketing" and int(n) >= 0
        total += int(n)
    return total


# Each strip tiles a closed interval by equal dyadic cells. The warp
# strips have width 2^-15 in g per cell except for the first negative range.
STRIPS = [
    ("pressure-", 4608, 4864, 14),
    ("pressure+", 6144, 7168, 14),
    ("warp+", 2560, 4096, 15),
    ("warp+", 4096, 5632, 15),
    ("warp-", 7168, 8192, 16),
    ("warp-", 4096, 6144, 15),
]


def certify(args):
    exe, strip, index = args
    name, _, _, j = strip
    ctx.prec = 112
    ry = 2.0**-15
    if name.startswith("pressure"):
        g = 19 / 128
        p = (2 * index + 1) * ry
        u = 14
    else:
        g = (index + 0.5) * 2.0**-j
        p = 25 / 64 if name == "warp+" else 73 / 256
        u = 10 if name == "warp+" and g < 0.125 else 11
    rx = 2.0 ** (-u - 1)
    if name.startswith("warp"):
        assert g * rx >= 2.0**-j
    q = proposal(exe, g, p)
    assert all(isfinite(x) for x in q)
    i = 13 if name == "warp+" else 14
    jj, r, t = i + 8, i + 10, 26
    chart = (*q, 2.0**-i, 2.0**-jj, 8 * t, 2.0**-u)
    data = next(forward(exe, [chart]))
    outcome = check(chart, data[t * 8], (rx, ry, 2.0**-r))
    assert outcome is not None and outcome < 87
    geometry(q, rx, ry, 2.0**-r, name[-1])
    count = bracket(exe, q, rx, ry, r)
    return index, t, i, jj, r, -(-1000 * outcome // 1), count


def worker(args):
    try:
        return certify(args)
    except Exception as e:
        import traceback

        return (args[-1], traceback.format_exc().splitlines()[-2:], repr(e))


def consequences():
    """Check ranges for the fixed-g and fixed-P corollaries."""
    assert all(
        Q(z) == Q(float(z))
        for row in core_graph.TABLE.splitlines()
        for z in row.strip("{},").split(",")
    )
    # At the warp strip ends even allowing the full band, K straddles
    # the given angular interval for every P in the indicated window.
    for lo, hi, pc, k0, k1 in [
        (5 / 64, 11 / 64, 25 / 64, ".021", ".034"),
        (7 / 64, 3 / 16, 73 / 256, ".024", ".033"),
    ]:
        p = A(pc) + around(2**-15)
        for g0, test in [(lo, True), (hi, False)]:
            g = A(g0)
            D = fit(int(32 * g0), int(16 * pc), g, p) + around(1 / 1024)
            K = 2 * g * p * D
            assert K < A(k0) if test else K > A(k1)
    # Possible nonpositive crossings at fixed S all have |S-T_j|<1/2048.
    g = A(19 / 128) * (1 + around(2**-16))
    for j in range(4, 8):
        a, b, c, h, k, l = table[4 * 12 + j]
        x = g - 4.5 / 32
        assert 2 * (1 - g) - (c + x * k + 2 * l * around(1 / 32)) > 0

        def T(p):
            return 2 * (1 - g) * (p - g) - fit(4, j, g, A(p))

        for lo, hi, s0, s1 in [
            (9 / 32, 19 / 64, "-.116", "-.080"),
            (3 / 8, 7 / 16, ".104", ".237"),
        ]:
            if j / 16 <= lo:
                assert T(min((j + 1) / 16, lo)) + 5 / 8192 < A(s0)
            if (j + 1) / 16 >= hi:
                assert T(max(j / 16, hi)) - 5 / 8192 > A(s1)


def main():
    ctx.prec = 112
    consequences()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser()
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = build(tmp)
        missing = 0
        with ProcessPoolExecutor(args.jobs) as pool:
            for strip in STRIPS:
                _, start, stop, _ = strip
                ids = [start, stop - 1] if args.sample else range(start, stop)
                rows = list(
                    pool.map(worker, ((exe, strip, i) for i in ids), chunksize=4)
                )
                assert [r[0] for r in rows] == list(ids)
                errors = [r for r in rows if len(r) != 7]
                if errors:
                    missing += len(errors)
                    print(
                        "FAIL", strip, len(errors), errors[:4], errors[-1], flush=True
                    )
                    continue
                print(
                    "PASS",
                    strip,
                    len(rows),
                    "max |k| (thousandths)",
                    max(r[5] for r in rows),
                    "cuts",
                    sorted({r[1:5] for r in rows}),
                    "collar steps",
                    sum(r[6] for r in rows),
                    flush=True,
                )
        if missing:
            raise RuntimeError(f"{missing} cells not certified")


if __name__ == "__main__":
    main()
