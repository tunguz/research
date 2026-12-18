"""Two-ended interval check at an equal-slope switch. See equal_switch.md."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from verify_odd_peaks import B, Mat, var, series, col, eye
from nodal_shoot import _step

if not __debug__:
    raise RuntimeError("Enable assertions")
STEPS = [2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]


def side(x, N, rigor):
    E, T, K = series(x, N, STEPS, rigor)
    g, u, k, e = var(x)
    P = k * u + 2 * g * (1 - g)
    return [E[0], E[1], e * E[2]] + T, K, P


def root(f, lo, hi):
    # Strictly decreasing on the bracket. Stop if ball signs overlap zero.
    assert f(lo) > 0 > f(hi)
    for _ in range(220):
        mid = ((lo + hi) / 2).mid()
        y = f(mid)
        if y > 0:
            lo = mid
        elif y < 0:
            hi = mid
        else:
            break
    return lo.union(hi)


def signed_coordinate(g, p):
    # This extension uses the fixed target K even off the matching surface.
    K = B(3) / 125
    m = root(lambda a: 8 * a**3 * (1 - a) ** 2 * (1 - 2 * a) - K, B(".44"), B(".45"))
    b = g * g * p.v
    assert B(".004") < b < B(".005")
    a = root(lambda z: 4 * (1 - z) * b * (b - z**3) - K * z**3, B(".1"), B(".14"))
    v = (2 * m**3 * (1 - m) / b).log()
    c = (a / g).log() / v
    denom = 3 * b + a * (b - a**3) / (1 - a)
    dU = col([2 / g, 0, 0, 0]) + p.d * (1 / p.v)
    dc = (dU * ((2 * b - a**3) / denom + c) - col([1 / g, 0, 0, 0])) * (1 / v)
    return c, dc


def data(X, N, rigor=False, switch=False):
    L, kl, pl = side(X[:4], N, rigor)
    R, kr, pr = side(X[4:], N, rigor)
    signs = [1] * 3 + [-1] * 3
    f = col(
        [z.v + s * w.v for z, w, s in zip(L, R, signs)]
        + [X[6] - X[2], kl.v - B(3) / 125]
    )
    M = Mat(
        [z.d.entries() + [s * t for t in w.d.entries()] for z, w, s in zip(L, R, signs)]
        + [[0, 0, -1, 0, 0, 0, 1, 0], kl.d.entries() + [0] * 4]
    )
    if switch:
        cl, dl = signed_coordinate(X[0], pl)
        cr, dr = signed_coordinate(X[4], pr)
        f[6, 0] = cl + cr
        for j, v in enumerate(dl.entries() + dr.entries()):
            M[6, j] = v
    return f, M, ((L, kl, pl), (R, kr, pr))


def search():
    """Reconstruct trial centres from approximate census data. Not used by the proof."""
    k = B(".306")
    x = []
    for g, p in [(".1612", ".1659"), (".08775", ".562")]:
        g, p = B(g), B(p)
        u = (p - 2 * g * (1 - g)) / k
        e = -10 * (B(3) / 125 / (2 * g * p) - 2 * (1 - g) * (p - g)) / (3 * k**3)
        x.extend([g, u, k, e])
    for N in [18, 20, 25, 34, 46, 64, 74]:
        f, M, _ = data(x, N)
        x = (col(x) - M.solve(f)).mid().entries()
        print("residual", max(float(abs(a)) for a in f.entries()), flush=True)
    for a in x:
        print(a.str(62, radius=False), flush=True)
    for N in [20, 23, 30, 42, 54, 68, 78]:
        f, M, _ = data(x, N, switch=True)
        x = (col(x) - M.solve(f)).mid().entries()
    for a in x:
        print(a.str(62, radius=False), flush=True)


X0 = """
0.16120897515942683175820788677635555657819006352290333656485025
-0.34216461237476449795196908528403978065490635840049627388460676
0.30553600347418820411990718523295013695830394795376835970888287
-51.518421405006942744995284824310794138794065008351673873047569
0.087760373757275497941962335670355949354757258447632863715768050
1.3151142839010728390188489359946885403470799235895621159376540
0.30553600347418820411990718523295013695830394795376835970888287
72.665955646994227383110539871670433136980444221909554824169592
"""


X1 = """
0.16101490116374468806129980362954731854869527043340766175686167
-0.33812688232565833117866801642321460654523747966562381329000961
0.30741826791717791055319330231218973050273533584859612598313123
-50.434431049886831794493632812985119373630966958707554013152714
0.087694174411439694269929094787895980053380876464049806259045835
1.3272478904690346100386180624803904327180085425155170264709200
0.30363394067082828691962314874073834912709392544175107644189939
74.328672725924310561872726726392221181297546792606818894525473
"""


def count(X, N):
    g, u, k, e = X
    state = (g, u, B(0), k, B(1), -3 * k / 10)
    nodes = 0
    for i, s in enumerate(STEPS):
        state, c = _step(state, e, B(s) / sum(STEPS), N, i == 0)
        nodes += c
    return nodes


def proof(switch=False):
    N = 84
    x = [B(v).mid() for v in (X1 if switch else X0).split()]
    radius = B("1e-21")
    X = [v + B(0, radius) for v in x]
    assert X[3] < 0 < X[7] and X[2] > 0 and X[6] > 0
    assert count(X[:4], N) + count(X[4:], N) == 4
    print("PASS nodes")
    f, J, _ = data(x, N, True, switch)
    P = J.mid().inv()
    assert abs(P.det()) > 0
    eta = max(a.abs_upper() for a in (P * f).entries()) / radius
    _, M, sides = data(X, N, True, switch)
    A = eye(8) - P * M
    L = max(sum(A[i, j].abs_upper() for j in range(8)).abs_upper() for i in range(8))
    print("eta, L", eta.str(7), L.str(7), flush=True)
    assert eta + L < B("1e-6" if switch else "3e-8")
    return X, M, sides, switch


def midpoint(x, side, sgn):
    (R, a, W, Q, G, Y), k0, p0 = side
    g, u, k, e = x
    assert g > 0 and p0.v > 0 and k0.v > 0
    D = k0.v / (2 * g * p0.v)
    du = (-2 * p0.v - 2 * (1 - 2 * g) * g) / k
    de = -10 * (D + 2 * g * (p0.v - g) + 2 * (1 - g) * (2 * p0.v + g)) / (3 * k**3)
    chi = col([g, du, 0, de])

    def d(jet):
        return (jet.d.transpose() * chi)[0, 0]

    qi = Q.v.sqrt()
    v = G.inv()
    P = R * a + Q * Y - Q * a * a * v + 2 * G * (1 - G)
    Bp = (
        2 * G * a
        + 2 * R * Y
        + Q * G * W
        - R * a * a * v
        - 2 * Q * a * Y * v
        + Q * a * a * a * v * v
    )
    assert P.v > 0
    U = 2 * d(G) / G.v + d(P) / P.v
    h = -d(P) / P.v / 2
    A = 2 * a * v + Bp * P.inv()
    b = -Bp * P.inv() / 2

    def velocity(z):
        return sgn * (qi * d(z) + d(Q) * z.v / (2 * qi))

    dr = sgn * (d(R) / qi - d(Q) * R.v / (2 * qi**3))
    return qi, U, h, dr, velocity(A), velocity(b)


def check(X, M, sides, switch):
    k = X[2]
    q, u, h, r, p, y = midpoint(X[:4], sides[0], 1)
    _, U, H, R, P, Y = midpoint(X[4:], sides[1], -1)
    omega = q * (6 * (Y * h - y * H) - (R - P / 2) * u + (r - p / 2) * U)
    if not switch:
        assert B("-2.547") < omega < B("-2.546")
        assert B(".30553") < k < B(".30554")
    assert X[0] * abs(X[3]) * X[2] ** 3 > X[4] * abs(X[7]) * X[6] ** 3
    print("omega", omega.str(10))
    # Replace constraint by dr to recover tangents in log(k_R/k_L), log K.
    for j in range(8):
        M[6, j] = 0
    M[6, 2] = -1 / X[2]
    M[6, 6] = 1 / X[6]
    if switch:
        ratio = (X[6] / X[2]).log()
        assert B("-.012387") < ratio < B("-.012386")
        print("log ratio", ratio.str(10))
    T = Mat(8, 2)
    T[6, 0] = 1
    T[7, 1] = B(3) / 125
    C = M.mid().inv()
    V = (C * M).solve(C * T)
    for i, (_, K, P0) in enumerate(sides):
        D = Mat([[V[4 * i + j, t] for t in range(2)] for j in range(4)])
        g = X[4 * i]
        H = -(P0.d.transpose() * D) * (1 / (2 * P0.v))
        U = Mat([[2 * D[0, t] / g for t in range(2)]]) - 2 * H
        a = H[0, 0] / U[0, 0]
        b = H[0, 1] - a * U[0, 1]
        start = X[6 - 4 * i]
        IL = -omega * (a + 2 * b + B(1) / 2) / start
        IJ = -omega * b / start
        c, dc = signed_coordinate(g, P0)
        slope = (dc.transpose() * D)[0, 0] / c
        print("c, log amplitude derivative", c.str(8), slope.str(8))
        assert slope * (1 - 2 * i) > 0
        assert D[0, 1] > 0 and U[0, 1] > B(1) / 2
        assert 0 < IJ / IL < 1
        if switch:
            assert B(".09781") < abs(c) < B(".09783")
            assert c * (2 * i - 1) > 0 and B(".26") < abs(slope) < B(".28")
        elif i == 0:
            assert -97 < IL < -96 and -61 < IJ < -60
            assert B(".16120") < g < B(".16122")
            assert B("-.09816") < c < B("-.09814")
        else:
            assert 93 < IL < 94 and 54 < IJ < 55
            assert B(".08775") < g < B(".08777")
            assert B(".09749") < c < B(".09750")
        d = K.v / (2 * g * P0.v)
        response = d * (IL - IJ) + 2 * (1 - g) * P0.v * IJ
        assert response * X[4 * (1 - i) + 3] < 0
        print("index", i, "g,p,k", g.str(12), P0.v.str(12), X[4 * i + 2].str(9))
        print(
            "gT, YT, Ur, I_L, I_J, ratio",
            *[z.str(7) for z in (D[0, 1], U[0, 1] - B(1) / 2, U[0, 0], IL, IJ, IJ / IL)]
        )


if __name__ == "__main__":
    if "--search" in sys.argv:
        search()
    else:
        check(*proof())
        check(*proof(True))
