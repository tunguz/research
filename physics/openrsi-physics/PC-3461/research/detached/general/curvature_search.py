"""Vary g at fixed p,D and test the single curvature derivative at every bracket."""

import argparse
from contextlib import contextmanager
import math
from pathlib import Path
import subprocess
import tempfile

import numpy as np

HERE = Path(__file__).resolve().parent


def build(exe):
    flow = (
        (HERE.parents[1] / "census.cpp")
        .read_text()
        .replace("int cap=6;", "int cap=32;")
    )
    ray = (HERE.parent / "rays.cpp").read_text().split("double bound(")[0]
    ray = ray.replace('#include "../census.cpp"', flow)
    ray = ray.replace(
        "double G,double Q,DD W,double cut", "DD G,DD P,DD D,double cut,DD& gr,DD& sr"
    )
    ray = ray.replace(
        "q=Tangent::unit(Q,1), w=Tangent::unit(W,2)",
        "p=Tangent::unit(P,1), d=Tangent::unit(D,2)",
    )
    ray = ray.replace("auto p=(1-q)*w, amp=q*w-", "auto amp=d-")
    ray = ray.replace(
        "return (cut*y.v-e.h*y.u)", "gr=ge.v; sr=-de.v; return (cut*y.v-e.h*y.u)"
    )
    main = Path(__file__).with_suffix(".cpp").read_text()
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
        input=ray + main,
        text=True,
        check=True,
    )


def families():
    # Probe the neighborhood of the independently certified unselected reversal.
    p0 = 0.2538523805108280482
    for j in range(-12, 13):
        p = p0 * (1 + j * 1e-5)
        yield p, p * 1.94672598, 0.002 - 2.96 * (p - p0) + 1e-9
    for g in [0.0, 1e-10, 1e-6, 0.002, 0.03, 0.1, 0.23, 0.3]:
        p = (1 + g) ** 2 / 4
        d = (1 - g) ** 3 / 2
        for j in range(12):
            a = 2 * math.pi * (j + 0.25) / 12
            for i in range(3, 28, 3):
                t = 2.0**-i
                yield p * (1 + t * math.cos(a)), d * (1 + t * math.sin(a)), g
    for p in [
        1e-10,
        1e-6,
        0.0005,
        0.01,
        0.04,
        0.1,
        0.2,
        0.249,
        0.25,
        0.251,
        0.29,
        0.35,
        0.4,
        0.5,
        0.75,
        1.0,
        1.5,
        2.0,
    ]:
        for d in [
            1e-10,
            1e-6,
            0.0005,
            0.01,
            0.04,
            0.1,
            0.2,
            0.35,
            0.45,
            0.49,
            0.499,
            0.5,
            0.501,
            0.51,
            0.55,
            0.7,
            1.0,
            1.5,
            2.0,
            3.0,
        ]:
            yield p, d, 0.0


def report(lines):
    summary = np.array(
        [[int(x) for x in s.split()[1:]] for s in lines if s.startswith("#")]
    )
    print(
        "lines", len(summary), "probes skipped up down unpolished", summary.sum(axis=0)
    )
    rows = np.array(
        [[float(x) for x in s.split()] for s in lines if not s.startswith("#")]
    )
    if rows.size == 0:
        return
    a, b = rows[:, 8:17], rows[:, 17:]
    n, up, p, d, g = rows[:, :5].T
    residual = np.maximum.reduce(
        (
            abs(rows[:, 6]),
            abs(rows[:, 7]),
            abs(a[:, 0]),
            abs(b[:, 0]),
            abs(a - b).max(axis=1),
        )
    )
    keep = (
        np.isfinite(rows).all(axis=1)
        & (residual < 1e-7)
        & (np.sign(a[:, 3]) == np.sign(a[:, 2]) * (-1.0) ** (n + 1))
    )
    print(
        "polished",
        len(rows),
        "accepted",
        keep.sum(),
        "residual<1e-9",
        sum(keep & (residual < 1e-9)),
    )
    if not keep.any():
        return
    score, deriv = a[:, 4], a[:, 5]
    for key, mask in [("selected", keep & (score >= 0)), ("other", keep & (score < 0))]:
        if not mask.any():
            continue
        print(
            key,
            "n",
            sum(mask),
            "reversed",
            sum(mask & (deriv <= 0)),
            "down",
            sum(mask & (up == 0)),
        )
        print(
            "hulls",
            [
                (float(v[mask].min()), float(v[mask].max()))
                for v in [n, g, 2 * g * p * d, score, deriv]
            ],
        )
        print("min partials", a[mask, 6:].min(axis=0))
        print("n p d g score derivative residual")

        def show(q):
            j = np.argmin(np.where(mask, q, np.inf))
            print(n[j], p[j], d[j], g[j], score[j], deriv[j], residual[j])

        show(deriv)
        show(abs(score))
        if min(deriv[mask]) < 0:
            show(np.where(deriv < 0, abs(score), np.inf))
        for order in sorted(set(n[mask])):
            w = mask & (n == order)
            print(
                int(order),
                sum(w),
                sum(w & (deriv < 0)),
                min(deriv[w]),
                min(abs(score[w])),
            )


def tie_system(x, N, rigorous=False):
    from equal_switch import var, data

    f, J, sides = data(x, N, rigorous)
    for i in range(2):
        g, u, k, e = var(x[4 * i : 4 * i + 4])
        score = g * k * k * k * e
        f[6, 0] = (0 if i == 0 else f[6, 0]) + score.v
        for j in range(4):
            J[6, 4 * i + j] = score.d[j, 0]
    return f, J, sides


TRIAL = {
    6: "0.12349533757920564 0.096322289953064466 0.35953229098270389 -11.70678488134587 0.099684016984643409 0.69627593121890963 0.2957739656558907 26.049329111677071",
    8: "0.11438117757188135 0.25308362355600983 0.34099747063069358 -4.5428624412658687 0.10706692163472942 0.42570037755640272 0.32539691696393869 5.5852421276619983",
    0: "0.2337078078860389 -0.21161674294164542 0.76040700847639631 -2.3968122340123816 0.16464202628527344 0.34423814494265037 0.70438267179474767 4.2803459818531842",
    2: "0.21977084756928045 -0.51244792628518954 0.42211658463066248 -25.550996294286634 0.096841611495415425 2.7188531119603887 0.26580236222377424 232.23980186288753",
    4: "0.15470659286053834 -0.2233648353430463 0.37522402990393039 -25.080396943054989 0.085181894374544695 1.9062504071186857 0.23649394944827146 181.93144183872894",
}


@contextmanager
def configure(n):
    import equal_switch
    import verify_odd_peaks
    from equal_switch import B

    initial_steps, initial_sigma = equal_switch.STEPS[:], verify_odd_peaks.SIGMA
    if n == 6:
        equal_switch.STEPS[:] = [4] + [2] * 9 + [1] * 10
        verify_odd_peaks.SIGMA = B(2) ** -32
    elif n == 8:
        equal_switch.STEPS[:] = [16] + [8] * 10 + [4] * 4 + [2] * 4 + [1] * 8
        verify_odd_peaks.SIGMA = B(2) ** -42

    try:
        yield
    finally:
        equal_switch.STEPS[:] = initial_steps
        verify_odd_peaks.SIGMA = initial_sigma


def seek_tie(n):
    """Optional floating starting point refinement. Never used by the proof."""
    with configure(n):
        _seek_tie(n)


def _seek_tie(n):
    from equal_switch import B, col

    x = [B(v).mid() for v in TRIAL[n].split()]
    for N in (
        [28, 36, 48, 64, 84, 104, 120] if n >= 6 else [18, 20, 25, 32, 42, 56, 68, 78]
    ):
        f, J, _ = tie_system(x, N)
        print("residual", N, max(float(abs(v)) for v in f.entries()), flush=True)
        x = (col(x) - J.solve(f)).mid().entries()
    for v in x:
        print(v.str(63, radius=False))


CENTRE = {
    0: """
0.233707807886019500095196216492465519812548770628970640512963806
-0.211616742942326085662423763270470700662709667619822729450194007
0.760407008474016366500909607719820187387208240946934975753440593
-2.39681223403558413136301222187288908015816630894886787323447311
0.164642026285273860959407040215293263752835334217144132138362425
0.344238144943579094083412314854162509998160468768121692403610985
0.704382671792972408598468037491723767438349535711501660562243806
4.28034598188635120291077893553137039042648888446711502513516313
""",
    2: """
0.219770847569261131114954436488659755106797144040430583097551147
-0.512447926284606561625522237608025509851879630053912290727266427
0.422116584631128147662464980121006348927923540744743700119580223
-25.5509962942056968435592206954674002570640473403134636603761227
0.0968416114954154605327027917062792657686499646482421127909062717
2.71885311191093718725120560232993222528030085746692957682422277
0.265802362228644000630753584319255129334760918667279684951266081
232.239801850156259450421458298184203127515408481140405028813252
""",
    4: """
0.154706592860512075878635648234213038622167997312074568837013420
-0.223364835355208547744903695872637146693355313987307896625973354
0.375224029883359511465415006687217954225884690818337550273416300
-25.0803969471830453124813247915895817365301731239443064733589351
0.0851818943745322296220531573168665799062770607475884020608420027
1.90625040687182304040938691951179370467379755365604028896572801
0.236493949478902247687566139953646386504661218564931957462601433
181.931441768031110281416307094398882864437326553514383876470100
""",
    6: """
0.123495337579187429718002751212843178298096985260606173548737871
0.0963222923480933567366710359027420880355580336303213567652476537
0.359532282043223700650683537540805643558601037452024846071206648
-11.7067857545886409062150313300084883375888658230218576591676798
0.0996840169846317009285774022978946293076910544669381305038185297
0.696275910064768727460898685241180879484378801020473366308524591
0.295773974642070152985309627267110888337062445813800844356133464
26.0493267373896724632470320101884685899040329920989722168982678
""",
    8: """
0.114381177571864862337489806515414198353559282283889565980777927
0.253085204504183112095978555906733550033968924567743806966220135
0.340995340520798628522317622087567738983880662816753053993089597
-4.54294757606601682670498992037311387960060627512523132729682802
0.107066921634715699296509739368955694254050684940869877176570659
0.425697590644932608527140620126086166959478425839877413173091566
0.325399047237683140465725152287460985107216385423514387869966649
5.58513243449322564891662961747665146039404213908205015569060144
""",
}


def certify(n):
    """Interval verification independent of the numerical phase scan."""
    with configure(n):
        _certify(n)


def _certify(n):
    from equal_switch import B, Mat, count, eye, midpoint

    N = 132 if n >= 6 else 92
    x = [B(v).mid() for v in CENTRE[n].split()]
    radius = B({6: "1e-28", 8: "1e-32"}.get(n, "1e-22"))
    X = [v + B(0, radius) for v in x]
    assert X[3] < 0 < X[7] and X[2] > X[6] > 0
    assert count(X[:4], N) + count(X[4:], N) == n
    f, J, _ = tie_system(x, N, True)
    C = J.mid().inv()
    assert abs(C.det()) > 0
    eta = max(a.abs_upper() for a in (C * f).entries()) / radius
    _, M, sides = tie_system(X, N, True)
    A = eye(8) - C * M
    L = max(sum(A[i, j].abs_upper() for j in range(8)).abs_upper() for i in range(8))
    print("eta, L", eta.str(7), L.str(7), flush=True)
    assert eta + L < B("1.1e-6")
    q, u, h, r, p, y = midpoint(X[:4], sides[0], 1)
    _, U, H, R, P, Y = midpoint(X[4:], sides[1], -1)
    omega = q * (6 * (Y * h - y * H) - (R - P / 2) * u + (r - p / 2) * U)
    assert omega < 0
    print("omega", omega.str(10))
    T = Mat(8, 2)
    T[6, 0] = 1
    T[7, 1] = B(3) / 125
    V = (C * M).solve(C * T)
    for i, (_, K, P0) in enumerate(sides):
        D = Mat([[V[4 * i + j, t] for t in range(2)] for j in range(4)])
        g = X[4 * i]
        H = -(P0.d.transpose() * D) * (1 / (2 * P0.v))
        U = Mat([[2 * D[0, t] / g for t in range(2)]]) - 2 * H
        assert (2 * i - 1) * U[0, 0] > 0
        a = H[0, 0] / U[0, 0]
        b = H[0, 1] - a * U[0, 1]
        start = X[6 - 4 * i]
        IL = -omega * (a + 2 * b + B(1) / 2) / start
        IJ = -omega * b / start
        d = K.v / (2 * g * P0.v)
        response = d * (IL - IJ) + 2 * (1 - g) * P0.v * IJ
        assert response * X[4 * (1 - i) + 3] < 0
        assert 0 < IJ / IL < 1
        rounded = {
            0: ("-1.093", "1.403"),
            2: ("-24.890", "36.234"),
            4: ("-47.101", "55.187"),
            6: ("-79.568", "91.349"),
            8: ("-247.657", "255.584"),
        }
        assert abs(response - B(rounded[n][i])) < B(".001")
        print(
            "g, k, Uscore, I_L, I_J, response",
            *[v.str(11) for v in [g, X[4 * i + 2], U[0, 0], IL, IJ, response]],
        )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--nmin", type=int, default=4)
    parser.add_argument("--nmax", type=int, default=16)
    parser.add_argument("--mesh", type=int, default=72)
    parser.add_argument("--jobs", type=int, default=5)
    parser.add_argument("--stride", type=int, default=1)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--certify", action="store_true")
    parser.add_argument("--seek", type=int, choices=sorted(CENTRE))
    opts = parser.parse_args()
    if opts.seek is not None:
        return seek_tie(opts.seek)
    if opts.certify:
        for n in CENTRE:
            print("Order", n)
            certify(n)
        return
    if (
        not 0 <= opts.nmin <= opts.nmax < 32
        or min(opts.stride, opts.mesh, opts.jobs) < 1
    ):
        parser.error("need 0 <= nmin <= nmax < 32 and positive stride, mesh and jobs")
    data = list(families())[:: opts.stride]
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "probe"
        build(exe)
        output = subprocess.check_output(
            [exe, str(opts.nmin), str(opts.nmax), str(opts.mesh), str(opts.jobs)],
            input="".join(f"{p} {d} {g}\n" for p, d, g in data),
            text=True,
        )
    if opts.out:
        opts.out.write_text(output)
    report(output.splitlines())


if __name__ == "__main__":
    main()
