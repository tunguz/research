"""Exact bounds for the projected shooting direction in bend_normal.md."""

from fractions import Fraction as Q
from math import isqrt

import band_contact

A = Q(".966")
B = Q(".417")
ERR = Q(".061")
LAMBDA = Q(".445")
H = Q(".00177")
JUMP = Q(".00038")
BUDGET = Q(1, 1024) + JUMP
MIN_G = Q(31, 1024)
MAX_G = Q(171, 512)
MIN_X2 = 1 + (2 * (1 - MAX_G)) ** 2


def geometry():
    band_contact.verify_tiles()

    # The warp jump across i=0,1 in j=4 is needed only for a (0,3) endpoint.
    grid = [
        tuple(map(Q, row.strip("{},").split(",")))
        for row in band_contact.core_graph.TABLE.splitlines()
    ]
    a, b, c, h, k, l = grid[16]
    r, s, t, u, v, w = grid[4]
    q = Q(1, 32)
    jump = (
        abs(a - r - (b + s) * q / 2 + (h - u) * q * q / 4)
        + abs(c - t - (k + v) * q / 2) * q
        + abs(l - w) * q * q
    )
    assert jump < Q(".00015")
    assert Q(9, 8192) + Q(".00015") + Q(".00001") < BUDGET
    assert Q(1, 2048) + JUMP < Q(1, 1024)

    # All-tangent axis bound, using decreasing pressure in each tile.
    for j in range(3, 8):
        for i in range(11):
            a, b, c, h, k, l = grid[12 * i + j]
            pmin = max(Q(".248"), Q(j, 16))
            dmin = max(
                Q(".134"),
                a
                + c * q
                + l * q * q
                - abs(b + k * q) * q / 2
                - abs(h) * q * q / 4
                - Q(5, 8192),
            )
            assert pmin**-2 + dmin**-2 < 4 * Q("3.91") ** 2
    w0, w1 = 2 * (1 - MAX_G), 2 * (1 - MIN_G)
    # A lower bound on the absolute rate of change of log K along T.
    assert Q("1.2") * w0 > 1
    for x in [Q(".134") / Q(".5"), Q(".5") / Q(".248")]:
        for w in [w0, w1]:
            assert (x + w) ** 2 > Q("1.2") ** 2 * ((1 - w * x) ** 2 + (1 + w * w) / 16)
    assert 1 - Q(".74") ** 2 > Q(".672") ** 2
    assert (Q(".672") - Q(".74") / Q("1.2")) * 2 * (Q(".457") + Q(".799")) > Q(".13")
    assert (1 + w1 * w1) * Q(".457") ** 2 < 1 < (1 + w0 * w0) * Q(".601") ** 2
    assert Q(".799") ** 2 * (1 + w0 * w0) < w0 * w0
    assert w1 * w1 < Q(".89") ** 2 * (1 + w1 * w1)
    assert Q(".28") * w1 < 1
    assert (w0 + Q(".28")) ** 2 > A * A * (1 + w0 * w0)
    assert (Q(".601") - Q(".28") * Q(".799")) ** 2 + (
        MAX_G * Q("1.01") / 2
    ) ** 2 < B * B
    assert MAX_G / (2 * MIN_X2) < ERR
    # The limiting double and constant normals have unit e component > .84.
    for t in [Q(1, 3), Q(1)]:
        assert (Q(".457") * t + Q(".799")) ** 2 > Q(".84") ** 2 * (1 + t * t + Q(1, 36))
    assert (4 * MAX_G - 1) / 4 < Q(1, 6)
    # Bounds from cumulative mean eta <= LAMBDA.
    assert Q(".457") ** 2 > LAMBDA**2 * (Q(".89") ** 2 + Q(".25"))
    assert Q(".799") > Q(".601") * LAMBDA
    p_loss = (Q(".601") + Q(".89") * LAMBDA) * H
    d_loss = (Q(".89") + Q(".601") * LAMBDA) * H
    e = LAMBDA * H / 2
    g_loss = Q(1, 3) * e / (1 - e)
    assert Q(1, 32) * (1 - e) > Q(".0312") > MIN_G
    assert Q(1, 3) + g_loss < Q(".3335") < MAX_G
    assert Q(1, 4) - p_loss > Q(".248") > Q(31, 128)
    assert Q(35, 256) - d_loss > Q(".134") > Q(1, 8)
    assert Q(1, 32) - p_loss - g_loss > Q(".029") > Q(1, 40)
    assert Q(47, 128) - d_loss - g_loss > Q(".365")
    assert Q(17, 32) + g_loss < Q(".532")
    assert Q(3, 4) - p_loss - d_loss - g_loss > Q(".746")
    assert Q(15, 2048) * (1 - e) * (1 - 4 * p_loss) * (1 - Q(256, 35) * d_loss) > Q(
        1, 140
    )
    assert Q(".5") ** 2 + 1 + w1 * w1 < Q("2.24") ** 2
    assert Q("2.24") * LAMBDA * H < Q(".0018")
    assert Q(13, 64) + Q(".0018") < Q(".205")
    assert Q(17, 64) + Q(".0018") < Q(".268")
    assert g_loss < Q(1, 32) and p_loss < Q(1, 16)
    assert (
        Q(1, 2048) + d_loss + Q("2.52") * p_loss + Q("1.01") * g_loss + Q(".00191")
    ) < Q(1, 32)
    assert H * (1 + Q(".55") * LAMBDA) < Q(".00225")
    assert Q(".84") ** 2 < Q(".55") ** 2 * (1 + Q(".54")) ** 2
    assert 1 - Q(".84") ** 2 > Q(".54") ** 2
    assert (A - B * LAMBDA) * H > BUDGET
    assert Q(".4") ** 2 < LAMBDA**2 * (1 - Q(".4") ** 2)
    assert Q(".4") + Q(".4") ** 3 / 6 - ERR * Q(".4") * Q(".00225") > Q(".41")
    assert 1 - Q(".245") ** 2 > (1 - Q(1, 32)) ** 2


def d_interval(u):
    scale = 10**12
    a = isqrt(((1 - u * u) * scale**2).__floor__())
    assert a * a <= (1 - u * u) * scale**2 < (a + 1) ** 2
    return Q(a, scale), Q(a + 1, scale)


def ramp(u, v, cap, projected=False):
    u, v = Q(u), Q(v)
    assert 0 <= u < v <= Q(".84")
    _, du = d_interval(u)
    dv, _ = d_interval(v)
    if projected:
        j0 = (v - u) - (v**3 - u**3) / 3
        j1_upper = (du**3 - dv**3) / 3
        speed = Q(cap) / MIN_X2 + ERR
    else:
        j0 = v - u
        j1_upper = du - dv
        speed = Q(cap) + ERR
    assert j1_upper < LAMBDA * j0
    assert j0 / speed < H
    margin = (A * j0 - B * j1_upper) / speed - BUDGET
    assert margin > 0
    print("W" if projected else "T", u, v, cap, "lower margin", float(margin))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    geometry()
    for row in [
        ("0", ".74", 425),
        ("1/16", "11/16", 360),
        ("1/8", "5/8", 290),
        ("1/5", ".55", 200),
        ("1/4", ".535", 164),
        ("1/5", "2/5", 120),
        ("0", "1/4", 165),
        ("1/16", ".245", 120),
        ("0", ".84", 1024, True),
        ("1/16", "11/16", 840, True),
    ]:
        ramp(*row)
    print("PASS projected direction and integral obstruction")


if __name__ == "__main__":
    main()
