"""Closed positive block via quadratic shear. See scale_shear.md."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from itertools import combinations_with_replacement
from subprocess import run
from concurrent.futures import ProcessPoolExecutor
from math import isfinite
from tempfile import TemporaryDirectory
import finite_transport as f
from finite_transport import (
    A,
    Jet,
    around,
    Q,
    budget_for,
    upper,
    components,
    zero,
    root,
    canonical,
)

monomials = [t for d in range(1, 4) for t in combinations_with_replacement(range(3), d)]


def source():
    s = f.source()
    assert (
        sha256(s.encode()).hexdigest()
        == "3bf53952d61d3d4e8b8d1cb5c9efeb07f1939f136472c2438df682e2033cdf24"
    )
    sub = f.hv.sub
    s = (
        s.replace("std::array<double, 9>", "std::array<double, 19>")
        .replace("std::array<V, 9>", "std::array<V, 19>")
        .replace("j < 9;", "j < 19;")
        .replace("i < 9;", "i < 19;")
        .replace("j<9;", "j<19;")
        .replace("l<9;", "l<19;")
    )
    s = sub(
        s,
        "    wr = wide(h);\n    for (int j = 3; j < 19; j++) {",
        """    for (int j=9;j<19;j++) h+=abs(a[j])*u.h[j];
    wr=wide(h);
    for (int j = 3; j < 9; j++) {""",
    )
    terms = []
    for j in range(9, 19):
        terms.append(
            f"    a[{j}] += "
            + " + ".join(
                f"(p.a[{l}]*q.a[{u}]+q.a[{l}]*p.a[{u}])"
                for l in range(3)
                for u in range(3, 9)
                if sorted(monomials[l] + monomials[u]) == list(monomials[j])
            )
            + ";"
        )
    s = sub(
        s,
        "    r += abs(p.x) * q.r + abs(q.x) * p.r + p.yr * q.ql + p.ql * q.yr;",
        "\n".join(terms)
        + """
    r += abs(p.x)*q.r + abs(q.x)*p.r + p.yr*q.wr + p.wr*q.yr + p.ql*q.ql;""",
    )
    s = sub(
        s,
        "    T r = plus(point(A), mul(d, plus(point(B), mul(d, point(C)))));",
        """    I D=C*((I(k)-2)/3.)/c;
    T r = plus(point(A), mul(d, plus(point(B), mul(d, plus(point(C),mul(d,point(D)))))));""",
    )
    s = sub(
        s,
        "(k - 2) / (6 * lo * lo * lo)).mag() *",
        "(k - 2) * (k - 3) / (24 * lo * lo * lo * lo)).mag() * v.yr *",
    )
    s = sub(
        s,
        "  Ring R{u};",
        "\n".join(
            f"  u.h[{i}]=up(u.h[{monomials[i][0]}]*u.h[{monomials.index(monomials[i][1:])}]);"
            for i in range(9, 19)
        )
        + "\n  Ring R{u};",
    )
    s = sub(s, "Box seed(I major", "double C1,C2,C3;\nBox seed(I major")
    s = sub(s, "D.a[0]=b;D.a[1]=c;", "D.a[0]=b;D.a[1]=c;D.a[3]=C1;D.a[4]=C2;D.a[6]=C3;")
    s = sub(s, "(d+b*x+c*y+t)", "(d+b*x+c*y+C1*x*x+C2*x*y+C3*y*y+t)")
    s = sub(
        s,
        "if(v.state()[4].hi()<0)",
        "if(v.state()[4].hi()<0 || v.state()[0].hi()<-.75)",
    )
    s = sub(s, "while(cin>>g", "while(cin>>C1>>C2>>C3>>g")
    s = sub(s, "cout<<g<<", "cout<<C1<<' '<<C2<<' '<<C3<<' '<<g<<")
    s = sub(
        s, "v=advance(v,.125);++countsteps", "v=advance(v,i<16?.125:.25);++countsteps"
    )
    assert (
        sha256(s.encode()).hexdigest()
        == "1fd51244bed248fd08e0c30c5a6b690bbf0f5587fe3a55df6c954338804d7aae"
    )
    return s


def build(exe):
    p = exe.with_suffix(".cpp")
    p.write_text(source())
    f.hv.compile_cpp(p, exe)


def fw(exe, chart):
    proc = run(
        [exe],
        input=" ".join(map(str, chart)) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    a, *rows, end = proc.stdout.splitlines()
    assert end == "end" and list(map(float, a.split())) == list(chart)
    data = {}
    for row in rows:
        i, *z = row.split()
        assert len(z) == 126 and all(isfinite(float(v)) for v in z)
        data[int(i)] = [list(map(float, z[j : j + 21])) for j in range(0, 126, 21)]
    return data


def proposal(exe, g, p):
    q = f.proposal(exe.parent / "forward", g, p)
    chart = (0, 0, 0, *q, 2**-19, 2**-30, 8 * 31, 2**-17)
    z = fw(exe, chart)[8 * 31][4]
    return (-z[5] / z[4], -z[6] / z[4], -z[8] / z[4], *q)


def physical(chart, q, box, w):
    C1, C2, C3 = map(A, chart[:3])
    chart = chart[3:]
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
    D = t + d + x * b + y * c + x * x * C1 + x * y * C2 + y * y * C3
    K = G * P * D * 2
    mon = z + [u * v for i, u in enumerate(z) for v in z[i:]]

    mon += [z[i] * z[j] * z[k] for i, j, k in monomials[9:]]

    def model(row):
        mid, err, *co = map(A, row)
        poly = sum((p * v for p, v in zip(mon, co)), Jet(mid))
        return poly + Jet(around(err), around(err * a), around(2 * err * a * a))

    return K, [model(r) for r in q]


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
    C1, C2, C3 = map(A, chart[:3])
    G = A(chart[3]) * (1 + box[0] / 2)
    w = 2 * (1 - G)
    n0 = (A(chart[6]) + 2 * C1 * box[0] + C2 * box[1]) * (1 + box[0] / 2) + tangent
    n1 = A(chart[7]) + C2 * box[0] + 2 * C3 * box[1] + tangent
    if not (w - n1 > A(".9") * ((1 + w * w) * (1 + n0 * n0 + n1 * n1)).sqrt()):
        return
    # Increasing K along the stable graph at fixed pressure.
    D = (
        A(chart[5])
        + A(chart[6]) * box[0]
        + A(chart[7]) * box[1]
        + box[2]
        + C1 * box[0] * box[0]
        + C2 * box[0] * box[1]
        + C3 * box[1] * box[1]
    )
    # The two signs determine strict increase of K at fixed S as well.
    P = A(chart[4]) + box[1]
    M = 2 * G * (P + 1 - 2 * G)
    N = D * (w * P + M) + 2 * n0 * (P * w + D) + P * n1 * (M - D)
    if not (D + 2 * n0 > 0 and M + 2 * n0 > 0 and D + P * n1 > 0):
        return
    if not (A(".08") < 2 * N / (w - n1) < A(".20")):
        return
    T = data((a, b, tangent))
    _, first = components(T, m, "b")
    p2, second = components(T, m, "c")
    lin = budget.linear(*second)
    quad = budget.quadratic(*first)
    result = Q(1, 2) + upper(A(str(upper(p2) + lin + quad)) / lower)
    return result + upper(2 * (C1 * a * a + C2 * a * b + C3 * b * b))


def geometry(q, rx, ry, l):
    C1, C2, C3, g, p, d, b, c = map(A, q)
    X = around(rx)
    Y = around(ry)
    G = g * (1 + X / 2)
    P = p + Y
    D = d + b * X + c * Y + C1 * X * X + C2 * X * Y + C3 * Y * Y
    # Every core satisfies the polynomial strip and the outer collar
    # covers all admissible D (also at tile seams).
    for i in range(11):
        if G > A(i + 1) / 32 or G < A(i) / 32:
            continue
        for j in range(3, 8):
            if P > A(j + 1) / 16 or P < A(j) / 16:
                continue
            a1, b1, c1, h1, k1, l1 = f.table[12 * i + j]
            m = g - (i + 0.5) / 32
            n = p - (j + 0.5) / 16
            c0 = f.fit(i, j, g, p) - d
            diff = (
                c0
                + X * ((b1 + 2 * h1 * m + k1 * n) * g / 2 - b)
                + Y * (c1 + k1 * m + 2 * l1 * n - c)
                + (h1 * g * g / 4 - C1) * X * X
                + (k1 * g / 2 - C2) * X * Y
                + (l1 - C3) * Y * Y
            )
            assert abs(diff) + l < A(5) / 8192
    t = D + around(l)
    K = 2 * G * P * t
    s = 2 * (1 - G) * (P - G) - t
    assert A(".0312") < G < A(".3335") and A(".248") < P < 0.5 and A(".134") < t < 0.5
    assert P - G > A(".029") and A(".365") < G + t < A(".532") and G + P + t > A(".746")
    assert (
        A(1) / 140 < K < A(".043")
        and G * G * P < A(7) / 128
        and A("-.205") < s < A(".28")
    )
    t = D + around(2**-9)
    s = 2 * (1 - G) * (P - G) - t
    assert s > 0
    assert t > 0 and G * G * P < A(4) / 81
    assert 2 * G * P * t < A(".043")


def bracket(exe, q, rx, ry, r):
    rows = []
    while r > 9:
        j = min(r - 9, 3)
        rows.append((*q, ry, 2**-r, -(2**j), rx))
        r -= j
    proc = run(
        [exe],
        input="".join(" ".join(map(str, y)) + "\n" for y in rows),
        text=True,
        capture_output=True,
        check=True,
    )
    results = proc.stdout.split("end\n")
    assert len(results) == len(rows) + 1
    cnt = 0
    for k, row in enumerate(rows):
        echoed, ans = results[k].splitlines()
        assert list(map(float, echoed.split())) == list(row)
        n, label = ans.split()
        if int(n) < 0:
            return "bad %d" % k
        cnt += int(n)
    return cnt


def block(exe, i, j, depth=0):
    # Each complete warp interval has width six units of 2^-14.
    # Pressure units are 2^-11. The last pressure interval is shorter.
    width = Q(6, 16384)
    ng, lg = Q(i, 16384), width
    np, lp = Q(j, 2048), Q(min(3, 896 - j), 2048)
    return cover(exe, ng, lg, np, lp, depth)


def cover(exe, ng, lg, np, lp, depth):
    g = ng + lg / 2
    p = np + lp / 2
    rx = Q(-(-lg * 2**20 // g), 2**20)
    ry = lp / 2
    assert g * rx >= lg and 2 * ry >= lp
    assert (
        Q(float(g)) == g
        and Q(float(p)) == p
        and Q(float(rx)) == rx
        and Q(float(ry)) == ry
    )
    g, p, rx, ry = map(float, (g, p, rx, ry))
    q = proposal(exe, g, p)
    assert all(map(isfinite, q))
    r = 20 + depth
    rad = (rx, ry, 2 ** (-r - 2))
    geometry(q, *rad)
    hx = rx + 2 ** (-11 - depth // 2)
    hy = ry + 2 ** (-12 - depth // 2)
    chart = (*q, hy, 2**-r, 8 * 28, hx)
    data = fw(exe, chart)
    for t in (24, 25, 23, 26, 27, 22, 28) if g < 0.139 else (26, 27, 25, 28, 24, 23):
        if 8 * t not in data:
            continue
        val = check(chart, data[8 * t], rad)
        if val is not None and val < 110:
            steps = bracket(exe, q, rx, ry, r + 2)
            if type(steps) == int:
                return [(depth, t, -(-1000 * val // 1), steps)]
            break
    assert depth < 4, (ng, lg, np, lp)
    if depth % 2 == 0:
        return cover(exe, ng, lg, np, lp / 2, depth + 1) + cover(
            exe, ng, lg, np + lp / 2, lp / 2, depth + 1
        )
    return cover(exe, ng, lg / 2, np, lp, depth + 1) + cover(
        exe, ng + lg / 2, lg / 2, np, lp, depth + 1
    )


def worker(row):
    f.ctx.prec = 112
    exe, i, j = row
    try:
        return i, j, block(exe, i, j)
    except Exception as e:
        import traceback

        return i, j, repr(e) + " " + str(traceback.format_exc().splitlines()[-3:-1])


def endpoints():
    """Validate S and K ranges by separate polynomial comparisons."""
    f.consequences()  # Includes exact dyadic validation of core_graph.TABLE.
    radius = A(5) / 8192
    for n in range(256):
        g = A(1) / 8 + (A(n) + A(1) / 2 + around(0.5)) * 3 / (64 * 256)
        for i in (4, 5):
            if g > A(i + 1) / 32 or g < A(i) / 32:
                continue
            for j in range(4, 8):
                a, b, c, h, k, l = f.table[12 * i + j]
                x = g - (i + 0.5) / 32
                assert 2 * (1 - g) - (c + x * k + 2 * l * around(1 / 32)) > 0

                def shifted(p):
                    return 2 * (1 - g) * (p - g) - f.fit(i, j, g, A(p)) + 3 * g / 2

                if j / 16 <= 3 / 8:
                    assert shifted(min((j + 1) / 16, 3 / 8)) + radius < A(".329")
                if (j + 1) / 16 >= 7 / 16:
                    assert shifted(max(j / 16, 7 / 16)) - radius > A(".458")
        p = A(3) / 8 + (A(n) + A(1) / 2 + around(0.5)) / (16 * 256)
        for i, g in ((4, A(1) / 8), (5, A(11) / 64)):
            d = f.fit(i, 6, g, p) + around(radius)
            angular = 2 * g * p * d
            assert angular < A(".0297") if i == 4 else angular > A(".0342")


def ring_test(folder):
    """Test each monomial product and scalar accumulation against its index."""
    code = source()
    code = code[: code.index("int main()")]
    labels = [()] + monomials
    mult = []
    for p in labels:
        row = []
        for q in labels:
            row.append(
                labels.index(tuple(sorted(p + q))) if len(p) + len(q) <= 3 else -1
            )
        mult.append("{" + ",".join(map(str, row)) + "}")
    code += "constexpr int mul[20][20]={" + ",".join(mult) + "};\n"
    code += """
int main(){
  Box u{};
  for(int i=0;i<20;i++)for(int j=0;j<20;j++){
    T p{},q{};
    (i?p.a[i-1]:p.x)=1;
    (j?q.a[j-1]:q.x)=1;
    for(auto &x:u.h)x=1.;
    p.bounds(u);q.bounds(u);
    Acc a,b;a.prod(p,q);b.add(2,a);
    T out=b.finish(.5,u);
    assert(out.x==(mul[i][j]==0));
    for(int k=1;k<20;k++)assert(out.a[k-1]==(mul[i][j]==k));
    if(mul[i][j]<0)assert(out.r>=1.);
  }
}
"""
    path = Path(folder) / "monomials.cpp"
    path.write_text(code)
    f.hv.compile_cpp(path, path.with_suffix(""))
    run([path.with_suffix("")], check=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--sample", action="store_true")
    parser.add_argument("--algebra", action="store_true")
    args = parser.parse_args()
    assert args.jobs >= 1
    if not __debug__:
        raise RuntimeError("Enable assertions")
    f.ctx.prec = 112
    endpoints()
    warp = range(2048, 2816, 6)
    pressure = range(768, 896, 3)
    if args.sample:
        warp = [*warp[::16], warp[-1]]
        pressure = [*pressure[::8], pressure[-1]]
    with TemporaryDirectory() as tmp:
        ring_test(tmp)
        if args.algebra:
            print("PASS monomial arithmetic and S,K endpoints")
            return
        exe = Path(tmp) / "cubic"
        f.build(tmp)
        build(exe)
        group = [(exe, i, j) for i in warp for j in pressure]
        with ProcessPoolExecutor(args.jobs) as pool:
            results = []
            missing = []
            for k, (i, j, row) in enumerate(pool.map(worker, group, chunksize=2)):
                assert group[k] == (exe, i, j)
                if isinstance(row, str):
                    missing.append((i, j))
                    print("FAIL", i, j, row, flush=True)
                else:
                    results.extend(row)
                if (k + 1) % 256 == 0:
                    print("checked", k + 1, "of", len(group), "base cells", flush=True)
            assert k + 1 == len(group)
            if missing:
                raise RuntimeError(f"Unverified rectangles {len(missing)}")
            from collections import Counter

            print(
                "PASS",
                len(group),
                len(results),
                max(r[2] for r in results),
                sum(r[3] for r in results),
            )
            print("depths", Counter(z[0] for z in results))
            print("times", Counter(z[1] for z in results))


if __name__ == "__main__":
    main()
