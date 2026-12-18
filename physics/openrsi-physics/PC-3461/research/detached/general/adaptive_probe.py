"""Test the larger-slope and two-moment criteria. See adaptive_probe.md."""

from reversal import B, C, ctx, CENTRE, ray, shoot, axis, complex_step


def propagate(abc, steps, N):
    g, p, D = abc
    mode = -10 * (D - 2 * (1 - g) * (p - g)) / 3
    state = tuple(C(x) for x in (g, p - 2 * g * (1 - g), B(0), B(1), B(1), -B(3) / 10))
    for i, h in enumerate(steps):
        state = complex_step(state, mode, h, N, i == 0)
    G, a, Q, R, W, Y = state
    y = (G, R * a, R**2 * Y * mode)
    t = Q / R**2
    H = R * W / Y
    assert abs(H) < 4 and abs(t) < B(1) / 80000
    assert all(abs(a) < 1 for a in y)
    return y, t, H


def output(y, t, H):
    z = tuple(a.mid() for a in y)
    for i in range(28):
        *F, e = axis(z, t.mid(), min(58, 8 + 3 * i))
        z = tuple((a + b - c).mid() for a, b, c in zip(z, y, F))
    assert all(abs(a) < 1 for a in z)
    ratio = (1024 * t).abs_upper()
    tail = 320 * ratio**59 / (1 - ratio)
    assert tail < B("1e-105")
    ball = lambda r: C(B(0, r), B(0, r))
    *F, e = [v + ball(tail) for v in axis(z, t, 58)]
    assert abs(F[2]) > B(".1")
    assert all(abs(a - b) < B("1e-98") for a, b in zip(y, F))
    g, a, d = [v + ball("1e-96") for v in z]
    p = a + 2 * g * (1 - g)
    return (2 * g.log() + p.log(), -p.log() / 2, H - e / F[2] + ball("4e-98"))


def certificate():
    """Extension of reversal.strict, assuming that verifier has passed."""
    ctx.prec = 720
    g, j = ray()
    p = B(CENTRE)
    D = p * j
    base = (g, p, D)
    y0, t0, H, steps = shoot(p + B(0, "1e-84"), 112)
    U, h, E = output(*propagate(base, steps, 176))
    assert abs(p * j) < B(".51")
    assert abs(E) < B("2e-79")
    rad = B("1e-44")
    y, t, H = propagate(tuple(C(x + B(0, rad), B(0, rad)) for x in base), steps, 110)
    assert abs(y[0] - B(".00227")) < B("1e-5")
    assert abs(y[0] - g) < B(".0004") and abs(y[1] - B(".19")) < B(".01")
    eps = B("1e-75")
    # Cauchy in both the displacement along the ray and the test parameter.
    rho = rad / 4
    dxmax = B("1e-100")
    assert abs(E) / B("2.642e21") < dxmax
    assert j * rho + (D + j * rho) * rho < rad and rho + 2 * (p + rho) * rho < rad
    assert 64 * (dxmax / rho**2 + eps**2 / rho**3) < B("1e-8")
    # Tail of the inverse axis contraction from the cut to 0.
    bound = 1 / (1 - B(28) / 1024) / 80000
    assert B("1e-5") + 10 * bound < B(".0002")
    assert B(".01") + 220 * bound + 2 * B(".003") * (1 + B(".003")) < B(".02")
    # At the actual root g |W| is larger on the right.
    ptrue = p + B(0, dxmax)
    wl = 10 * (2 * (1 - g) * (ptrue - g) - j * ptrue) / 3
    assert 0 < g * wl < B(".00207") * B(".568")
    rows = []
    for label, dx in zip(
        ("U", "h", "T"), [(B(1) / 2, 0, -B(1) / 2), (1, -2, 1), (0, 0, 1)]
    ):
        jets = tuple(C(x, x * a * eps) for a, x in zip(dx, base))
        out = output(*propagate(jets, steps, 176))
        row = [x.imag / eps + B(0, "1e-8") for x in out]
        print("enclosed direction", label, flush=True)
        rows.append(row)
    x, y, z = rows

    def tangent(r):
        return [r[i] - r[2] / y[2] * y[i] for i in range(2)]

    dUdU, dhdU = tangent(x)
    dUdT, dhdT = tangent(z)
    a = dhdU / dUdU
    b = dhdT - a * dUdT
    assert y[2] > 0 and dUdU < 0
    assert B("-54.557") < a < B("-54.556") and B("109.554") < b < B("109.556")

    kR = -1 / dUdU
    ell = 3 * kR * dUdT / 2 - 1 - kR
    factor = 3 * t0**3 * y0[2] * B(0, 7 * t0).exp()
    u = kR * factor * y[2]
    assert B(".00202735") < kR < B(".00202736") and B("2.016225") < ell < B("2.016226")
    print("PASS k_R", kR, "ell", ell, "a", a, "b", b)
    for arrow, N in [
        ("left", [-u * (2 * a + b), -u * (a + b + B(1) / 2), -u * b]),
        (
            "right",
            [
                factor * (2 * x[2] + z[2]),
                factor * (x[2] - y[2] / 2 + z[2]),
                factor * z[2],
            ],
        ),
    ]:
        if arrow == "left":
            gend = B(".00227", ".0002")
            distance = ell
            kend = kR
        else:
            gend = g
            distance = ell / kR
            kend = 1 / kR
        A = (N[2] - N[0]) / 2
        L = (N[1] + 2 * N[2] - A) / 2
        M = (-A - (6 * gend - 2) * L) / 6
        M1 = distance * M - kend * L / 6
        IL = N[1] + N[2]
        IJ = N[2]
        print(arrow, "I_L", IL, "I_J", IJ, "M0", M, "M1", M1, flush=True)
        assert IL < IJ < 0 and M < 0 and M1 < 0
        if arrow == "left":
            assert all(entry < 0 for entry in N)
            assert -1144 < IL < -1142 and -760 < IJ < -758
            assert -190 < M < -188 and -384 < M1 < -380
        else:
            assert -466300 < IL < -466000 and -310000 < IJ < -308000
            assert -78000 < M < -76000 and -52000000 < M1 < -50000000


DRIVER = r"""
struct Row {
    int n;
    double g,q;
    array<double,12> get(DD w, int degree) const {
        DD G=g, P=(1-DD(q))*w, D=DD(q)*w;
        Tangent gr,pr;
        auto e = degree==28?terminal<28>(g,q,w,12,&gr,&pr):terminal<26>(g,q,w,10,&gr,&pr);
        // x,y,z refer to d_U,d_h,d_T. First form log jet derivatives.
        auto columns=[&](Tangent t){
            DD A=G*t.t[0], B=P*t.t[2]-P*D/(w*w)*t.t[1], C=D*t.t[2]+P*D/(w*w)*t.t[1];
            return array<DD,3>{(A-C)/2,A-2*B+C,C};
        };
        auto a=columns(gr),b=columns(pr),c=columns(e);
        auto tangent=[&](int j){
            DD dlogg=(a[j]-a[1]*c[j]/c[1])/gr.v;
            DD dlogp=(b[j]-b[1]*c[j]/c[1])/pr.v;
            return array<DD,2>{2*dlogg+dlogp,-dlogp/2};
        };
        auto x=tangent(0),z=tangent(2);
        DD k=-1/x[0], len=1.5*k*z[0]-1-k;
        DD u=x[1]/x[0],v=z[1]-u*z[0];
        DD factor=(n%2?1:-1)*c[1];
        DD signL=2*(1-G)*(P-G)-D;
        return {e.v.a,k.a,len.a,gr.v.a,pr.v.a,signL.a,
          (2*c[0]+c[2]).a,(c[0]-.5*c[1]+c[2]).a,c[2].a,
          (-factor*(2*u+v)).a,(-factor*(u+v+.5)).a,(-factor*v).a};
    }
    string run() const{
        Probe probe(n,g,q);
        for(int a=0;a<2&&!probe.valid;a++)probe.solve<28>(0,bound(g,q),true,12,a);
        ostringstream os;
        os<<setprecision(17)<<n<<' '<<g<<' '<<q;
        if(probe.valid){
            DD w(probe.w,probe.low);
            os<<" "<<probe.K<<" "<<probe.w<<" "<<probe.kerr<<" "<<probe.mid;
            for(int d:{28,26})for(double v:get(w,d))os<<" "<<v;
        }
        return os.str();
    }
};
int main(){
    vector<Row> tasks; Row r;
    while(cin>>r.n>>r.g>>r.q)tasks.push_back(r);
    vector<string> output(tasks.size());
    atomic<int> k(0);vector<thread> jobs;
    for(int i=0;i<6;i++)jobs.emplace_back([&]{
      for(;;){
        int t=k++;
        if(t>=tasks.size())return;
        output[t]=tasks[t].run();
      }
    });
    for(auto& j:jobs)j.join();
    for(auto& s:output)cout<<s<<endl;
}
"""


def build(exe):
    import subprocess
    from pathlib import Path

    here = Path(__file__).resolve().parent
    ode = (
        (here.parents[1] / "census.cpp")
        .read_text()
        .replace("int cap=6;", "int cap=32;")
    )
    ray = (here.parent / "rays.cpp").read_text().split("int main(")[0]
    source = ray.replace('#include "../census.cpp"', ode)
    source = source.replace(
        "DD W,double cut) {",
        "DD W,double cut,Tangent* gr=nullptr,Tangent* pr=nullptr) {",
    )
    source = source.replace(
        "return (cut*y.v-e.h*y.u)",
        "if(gr){*gr=ge;*pr=ae+2*ge*(1-ge);}\n        return (cut*y.v-e.h*y.u)",
    )
    subprocess.run(
        [
            "clang++",
            "-std=c++17",
            "-O3",
            "-ffp-contract=off",
            "-x",
            "c++",
            "-",
            "-o",
            exe,
        ],
        input=source + DRIVER,
        text=True,
        check=True,
    )


def candidates():
    import math

    for n in (4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20):
        for g in (0.0002, 0.002, 0.02, 0.1, 0.2, 0.3):
            m = (1 - g) / 2
            k = math.sqrt((25 - 35 * m) / (3 * m - 1)) / 2
            eps = math.exp(-(n + 1) * math.pi / (2 * k))
            mid = 2 * (1 - g) ** 3 / (1 + g) ** 2
            for factor in (-16, -8, -4, -2, 0, 2, 4, 8, 16):
                j = mid * math.exp(factor * eps)
                yield n, g, j / (1 + j)
        for g in (0.00001, 0.002, 0.08, 0.29, 0.38, 0.5, 0.7, 0.95):
            for q in (0.0001, 0.03, 0.22, 0.45, 0.66667, 0.8, 0.97, 0.9999):
                yield n, g, q


def scan():
    """Two degree/cut choices in two-double arithmetic, diagnostics only."""
    import subprocess
    import tempfile
    from pathlib import Path
    import numpy as np

    data = list(candidates())
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "probe"
        build(exe)
        lines = subprocess.check_output(
            [exe], input="".join(f"{n} {g} {q}\n" for n, g, q in data), text=True
        ).splitlines()
    assert len(lines) == len(data)
    rows = [list(map(float, line.split())) for line in lines]
    assert all(
        len(row) in (3, 31) and tuple(row[:3]) == key for row, key in zip(rows, data)
    )
    result = np.array([r for r in rows if len(r) == 31])

    def normalized(raw):
        m = raw.copy()
        with np.errstate(invalid="ignore", divide="ignore"):
            m[:, 1:3] = np.log(m[:, 1:3])
            for i in (6, 9):
                m[:, i : i + 3] /= np.linalg.norm(m[:, i : i + 3], axis=1)[:, None]
        return m

    a, b = normalized(result[:, 7:19]), normalized(result[:, 19:])
    res = np.maximum.reduce(
        [
            abs(a[:, 0]),
            abs(b[:, 0]),
            abs(result[:, 5]),
            abs(result[:, 6]),
            abs(a - b).max(axis=1),
        ]
    )
    mask = (res < 1e-7) & (abs(a[:, 5]) > 1e-14)
    print(
        "attempted",
        len(data),
        "unpolished",
        len(data) - len(result),
        "rejected",
        int(sum(~mask)),
        "retained",
        int(sum(mask)),
    )
    n, g, q, K, w = result[mask, :5].T
    A = a[mask]
    r = A[:, 1]
    print(
        "K range",
        K.min(),
        K.max(),
        "log slope range",
        r.min(),
        r.max(),
        "closest to equal",
        abs(r).min(),
    )
    print(
        "largest residual",
        res[mask].max(),
        "retained under 1e-9",
        int(sum(res[mask] < 1e-9)),
    )
    selected = np.where((r > 0)[:, None], A[:, 6:9], A[:, 9:])
    other = np.where((r < 0)[:, None], A[:, 6:9], A[:, 9:])
    for i in sorted(set(n)):
        group = n == i
        print(
            "order",
            int(i),
            "retained",
            int(sum(group)),
            "opposite",
            int(sum(r[group] < 0)),
        )
    for label, N in (("selected", selected), ("smaller", other)):
        x, y, z = N.T
        ratio = z / (y + z)
        print(
            label,
            "min components",
            N.min(axis=0),
            "ratio range",
            ratio.min(),
            ratio.max(),
            "min moment obstruction",
            np.hypot(x - z, y + 2 * z).min(),
        )
        print("reversed n g q", np.array([n, g, q]).T[(y + z) < 0])
    # g |W| selects the jets in which the normal is taken.
    p, d = (1 - q) * w, q * w
    gr, pr = A[:, 3], A[:, 4]
    dr = K / (2 * gr * pr)
    left = 2 * (1 - g) * (p - g) - d
    right = 2 * (1 - gr) * (pr - gr) - dr
    assert abs(left - A[:, 5]).max() < 1e-13
    assert np.all(np.sign(right) == np.sign(A[:, 5]) * (-1) ** (n + 1))
    use_left = g * abs(left) >= gr * abs(right)
    N = np.where(use_left[:, None], A[:, 6:9], A[:, 9:])
    weight_p = np.where(use_left, d, dr)
    weight_d = 2 * np.where(use_left, (1 - g) * p, (1 - gr) * pr)
    test = weight_p * N[:, 1] + weight_d * N[:, 2]
    print(
        "g |W| left",
        int(sum(use_left)),
        "failed",
        int(sum(test <= 0)),
        "minimum",
        test.min(),
        "weighted average minimum",
        min(test / (weight_p + weight_d)),
    )
    print("different from slope n g q", np.array([n, g, q]).T[use_left != (r > 0)])
    wsmall = np.sign(A[:, 5]) * np.where(r > 0, 1, (-1) ** (n + 1))
    for name, j, u, v in (
        ("negative", -1, g, A[:, 3]),
        ("positive", 1, (1 - q) * w, A[:, 4]),
    ):
        group = wsmall == j
        print(
            "smaller",
            name,
            "count",
            int(sum(group)),
            "larger respective jet",
            int(sum(group & ((u - v) * r > 0))),
        )


if __name__ == "__main__":
    import sys

    if "--scan" in sys.argv:
        scan()
    else:
        certificate()
