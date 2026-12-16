"""Exact algebra checks and an optional numerical probe for moment_obstruction.md."""

import sys

import sympy as sp


def verify_zero(expr):
    assert sp.factor(expr) == 0, sp.factor(expr)


def derivatives():
    m = sp.Symbol("m", positive=True)
    K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    T = sp.log(K)
    u = sp.log(2 * m**3 * (1 - m))

    def dt(f):
        return sp.factor(f.diff(m) / T.diff(m))

    verify_zero(T.diff(m) - (3 - 4 * m) * (1 - 3 * m) / (m * (1 - m) * (1 - 2 * m)))
    verify_zero(dt(u) + (1 - 2 * m) / (3 * m - 1))
    d2 = (3 * m - 1) * 4 / (25 - 35 * m)
    verify_zero(d2.diff(m) - 160 / (25 - 35 * m) ** 2)
    Hd = T / 6 - sp.log(1 - m)
    verify_zero(dt(Hd) - (7 * m - 3) / (6 * (3 - 4 * m) * (3 * m - 1)))
    center = sp.Rational(3, 7)
    assert K.subs(m, center) == sp.Rational(3456, 117649)
    assert dt(Hd).subs(m, center) == 0
    assert dt(dt(Hd)).subs(m, center) < 0
    g, b, k = sp.symbols("g b k", positive=True)
    F = 4 * (1 - g) * b * (b - g**3) - k * g**3
    on_graph = {k: sp.solve(F, k)[0]}
    denom = 3 * b + g * (b - g**3) / (1 - g)
    verify_zero(
        (-b * F.diff(b) / (g * F.diff(g))).subs(on_graph) - (2 * b - g**3) / denom
    )
    verify_zero((-k * F.diff(k) / (g * F.diff(g))).subs(on_graph) + (b - g**3) / denom)
    print(
        "PASS affine jet and angular derivatives, strict maximum at", K.subs(m, center)
    )


def weights():
    A, B, C, a, b, c, d, w, L, alpha = sp.symbols("A B C a b c d w L alpha")
    du, dh, dt = sp.symbols("du dh dt")
    lam = a + c
    mu = b - c * d
    # First variation in log jets transformed to U,h,T.
    gx, px, dx = du / 2 + dh, -2 * dh, dt - du / 2 + dh
    normal = (
        (2 * B - 4 * A + C) * gx + (2 * B - A - 2 * C) * px + (2 * B + 2 * A + C) * dx
    ) / 3
    verify_zero(normal - (-A * du + 2 * C * dh + (2 * B + 2 * A + C) * dt / 3))
    # w d(log |c| L^alpha), with dV=d*dT-dU and c=w/V.
    obj = (a * du + b * dt - dh) - c * (d * dt - du) - alpha * w * dt / L
    test1 = A - 2 * C * lam
    test2 = 2 * B + 2 * A + C + 6 * C * (mu - alpha * w / L)
    verify_zero(normal + 2 * C * obj - (-test1 * du + test2 * dt / 3))
    matched_dh = sp.solve(normal, dh)[0]
    verify_zero(obj.subs(dh, matched_dh) - (-test1 * du + test2 * dt / 3) / (2 * C))
    # Strict upper bound of the selected central log derivative using pi>3.
    worst = sp.Rational(1, 10)
    assert (1 + worst) / (2 * (1 - worst)) == sp.Rational(11, 18)
    assert sp.Rational(1, 3) - 1 + sp.Rational(11, 18) < 0
    print("PASS adaptive support and central comparison")


def action():
    Q, Qp, Up, hp = sp.symbols("Q Qp Up hp")
    G, L, J = sp.symbols("G L J")
    s, t = sp.symbols("s t")
    xq, xp, xu, xh, xup, xhp = sp.symbols("xq xp xu xh xup xhp")
    vq, vp, vu, vh, vup, vhp, vk = sp.symbols("vq vp vu vh vup vhp vk")

    def potential(u, h, k):
        return sp.Matrix([u / 2 + h, -u / 2 - 3 * h, k - u / 2 + 3 * h])

    X = potential(xu, xh, 0)
    V = potential(vu, vh, vk)
    weights = [6 * G, L, J]
    p = Up + s * xup + t * vup
    y = hp + s * xhp + t * vhp
    density = (
        (Qp + s * xp + t * vp) * p
        - (Q + s * xq + t * vq) * (p**2 / 4 + 3 * y**2)
        + sum(W * sp.exp(s * a + t * b) for W, a, b in zip(weights, X, V))
        - 4
    )
    cubic = (
        sum(W * a * b**2 for W, a, b in zip(weights, X, V))
        - xq * (vup**2 / 2 + 6 * vhp**2)
        - 2 * vq * (xup * vup / 2 + 6 * xhp * vhp)
    )
    verify_zero(density.diff(s, t, t).subs({s: 0, t: 0}) - cubic)
    print("PASS third differential of the action")


# Optional two-double pressure continuation on lower-order fixed-K slices.
DRIVER = r"""
int main() {
    int n; double K,g,p0;
    cout<<setprecision(17);
    while(cin>>n>>K>>g>>p0){
        bool solved=false;
        for(double y=1.e-7; y<.3; y*=3){
            double lo=p0-y,hi=p0+y;
            int i=D::shoot<18>(g,lo,K).rank,j=D::shoot<18>(g,hi,K).rank;
            if(i<0 || j<0 || (i<=n)==(j<=n)) continue;
            Root z=refine(g,K,lo,hi,n,i<=n);
            array<double,3> corr{};double mid=0;
            if(!polish(g,K,lo,hi,z,mid,corr))continue;
            DD P(z.p,corr[0]), d=DD(K)/(2*DD(g)*P), w=P+d;
            Tangent v=terminal<28>(g,d/w,w,12);
            DD dx=DD(g)*v.t[0], dy=P*v.t[2]-P*d/(w*w)*v.t[1], dz=d*v.t[2]+P*d/(w*w)*v.t[1];
            cout<<z.p<<" "<<z.result.g2<<" "<<z.result.p2<<" "<<v.v.a<<" "<<mid<<" "
                <<dx.a<<" "<<dy.a<<" "<<dz.a<<endl;
            solved=true;
            break;
        }
        if(!solved) cout<<"error"<<endl;
    }
}
"""


def probe():
    import csv
    import gzip
    import subprocess
    import tempfile
    from pathlib import Path
    from collections import defaultdict

    HERE = Path(__file__).resolve().parent
    with gzip.open(HERE.parents[1] / "census_roots.csv.gz", "rt") as f:
        data = defaultdict(list)
        for r in csv.DictReader(f):
            n, s, K = int(r["n"]), int(r["initial_sign"]), float(r["K"])
            if n >= 4 and K in (
                0.0001,
                0.001,
                0.004,
                0.010,
                0.016,
                0.024,
                0.032,
                0.036,
                0.04,
            ):
                data[n, s, K].append((float(r["g"]), float(r["p"])))
    assert len(data) == 36
    src = (
        (HERE.parent / "rays.cpp")
        .read_text()
        .split("double bound(")[0]
        .replace("double G,double Q,DD W", "double G,DD Q,DD W")
    )
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "moments"
        subprocess.run(
            [
                "clang++",
                "-std=c++17",
                "-I",
                HERE.parent,
                "-O3",
                "-ffp-contract=off",
                "-x",
                "c++",
                "-",
                "-o",
                exe,
            ],
            input=src + DRIVER,
            text=True,
            check=True,
        )
        with subprocess.Popen(
            [exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        ) as proc:
            try:
                for key, row in sorted(data.items()):
                    # Follow the larger-p candidate of the given sign at each sampled g.
                    trace(key, sorted(dict(sorted(row)).items()), proc)
            finally:
                proc.stdin.close()
                assert proc.wait() == 0


def trace(key, row, proc):
    from math import log
    from scipy.optimize import brentq

    n, s, K = key
    m = brentq(
        lambda m: 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) - K, 1 / 3, 1 / 2, xtol=1e-15
    )
    A = 2 * m**3 * (1 - m)

    def cdata(g, p):
        b = g * g * p
        a = brentq(lambda t: 4 * (1 - t) * b * (b - t**3) - K * t**3, 0, m, xtol=1e-15)
        z = a**3
        den = 3 * b + a * (b - z) / (1 - a)
        w = log(a / g)
        c = w / log(A / b)
        lam = (2 * b - z) / den - 0.5 + c
        mu = -(b - z) / den + c * (1 - 2 * m) / (3 * m - 1)
        return c, w, lam, mu

    i = max(range(len(row)), key=lambda i: s * cdata(*row[i])[0])

    def calc(g):
        j = min(
            max(next((j for j, (x, p) in enumerate(row) if x >= g), len(row) - 1), 1),
            len(row) - 1,
        )
        (x, p), (y, q) = row[j - 1 : j + 1]
        p0 = p + (q - p) * (g - x) / (y - x)
        print(n, K, g, p0, file=proc.stdin, flush=True)
        p, gr, pr, phase, mid, X, Y, Z = map(float, proc.stdout.readline().split())
        c, w, la, mu = cdata(g, p)
        cr = cdata(gr, pr)[0]
        assert s * c > 0 and abs(phase) < 1e-8 and mid < 1e-7
        # Differentiate log|c| at fixed K and fixed g, respectively.
        # X,Y,Z are log g, log p, log D derivatives of the return phase.
        d = (2 * la - (la + 0.5) * (X - Z) / (Y - Z)) / w
        t = (mu - (la + 0.5) * Z / (Y - Z)) / w
        return d, t, c, cr, p

    lo, hi = row[max(i - 1, 0)][0], row[min(i + 1, len(row) - 1)][0]
    if hi == row[i][0] and calc(hi)[0] > 0:
        hi += 0.001
    assert calc(lo)[0] > 0 and calc(hi)[0] < 0
    g = brentq(lambda g: calc(g)[0], lo, hi, xtol=1e-14)
    d, t, c, cr, p = calc(g)
    assert abs(d) < 1e-7 and abs(c) > abs(cr) and t < 0
    print(
        f"n={n} K={K} g={g:.12g} P={p:.12g} cL={c:.9g} cR={cr:.6g} fixed-K derivative={d:.3g} angular derivative={t:.9g}",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    derivatives()
    weights()
    action()
    if "--probe" in sys.argv:
        probe()
