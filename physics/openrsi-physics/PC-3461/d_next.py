"""Scalar inequalities for D_NEXT.md. All decimal strings denote exact rationals."""

from fractions import Fraction as Q
from math import factorial
from d_bridge import root, exp


def lower(x):
    return exp(x) - Q(2, factorial(20))


k, h = Q(".398"), Q(".158")
R, r = Q("1.07"), Q(".93")
A, p, u = Q(".26"), Q(".18"), Q(".22")
W = A + p
eps = Q(".0045")
ai = Q(".0143")
rho = Q("2.8")
b = Q("1.15")
c = Q("1.11")


def local():
    # Parameter margins and initial absolute bounds. D_ENLARGED sections 2,3
    # give the inequalities for b_i,l_i, with p_i enlarged to .18.
    assert ai**2 * Q(".10") > eps**2
    assert 1 / (1 - h / 8 / Q("3.123")) / Q("1.116") < Q(".91")
    assert 2 * k * Q(".147") / Q("3.103") < Q(".038")
    assert Q(".254") * exp(h / 4) / (1 - h / 8 / Q("1.123")) < Q(".27")
    beta = Q(".91") * ai + Q(".038") * p
    for upper, goal in [(Q(".25"), Q(".23")), (Q(".23"), u)]:
        ell = (
            ai
            + k**3 * p * beta
            + 2 * k * Q("1.1") * (Q(".051") * beta / 8 + Q(".038") * p)
            + Q(".135") * upper
        )
        assert (4 * Q("1.1") * p + h * p * p + beta**2 + Q("1.3") * ell**2) / (
            4 - Q("1.3") * upper
        ) < goal
    v = Q(".12")
    beta = Q(".91") * ai + Q(".038") * v
    ell = (
        ai
        + k**3 * v * beta
        + 2 * k * Q("1.1") * (Q(".051") * beta / 8 + Q(".038") * v)
        + Q(".135") * Q(".25")
    )
    assert (4 * Q("1.1") * v + h * v * v + beta**2 + Q("1.3") * ell**2) / (
        4 - Q("1.3") * Q(".25")
    ) < Q(".15")
    assert Q("1.123") - h * Q(".30") > Q("1.075")
    assert Q("1.127") + h * Q(".30") < Q("1.175")
    a = h * Q(".3") / Q("1.123")
    assert Q(".436") ** 3 / exp(h * u) / (1 + a) > Q(".42") ** 3
    assert Q(".439") ** 3 / (1 - a) < Q(".45") ** 3
    assert Q(".246") / (1 + a) > Q(".23")
    assert Q(".254") * exp(h * u) / (1 - a) < Q(".28")
    assert 2 * Q(".45") / 3 + Q(".28") < Q("1.1")
    assert (2 * Q(".45") / 3 - Q(".23")) / Q("1.075") < Q(".1")
    assert (8 * Q(".45") / 3 + 2 * Q(".28")) / Q("1.075") ** 2 < Q("1.7")
    assert 1 / (1 - h * Q(".30") / Q("3.123")) / Q("1.116") < Q(".92")
    assert 2 * k * Q(".175") / Q("3.075") < Q(".046")
    # Norms before applying the refined interval estimates.
    assert 1 + k**3 * p * Q(".92") + 2 * k * Q("1.1") * (
        Q(".051") * Q(".30") * Q(".92") + Q(".046")
    ) < Q("1.07")
    assert h * p + Q(".92") ** 2 * W < Q(".41")
    assert (Q("4.4") + Q(".41") + Q(".9") * Q(".30") * Q("1.07")) / (
        4 - Q(".6") * u - Q(".9") * Q(".30") * Q(".141")
    ) < Q("1.4")
    assert Q("1.07") + Q(".141") * Q("1.4") < 2
    # Radial barrier and Riccati rates
    assert Q(".97") * A + Q(".22") * p < Q(".30")
    assert Q(".212") * A + Q(".31") * p < Q(".111")
    assert r * r < 1 - Q(".111") and R * R > 1 + Q(".111")
    V = h * u
    y = (V + 2 * h * Q(".30") / Q("1.075")) / 6
    assert exp((V / 2 + y) / 2) + k * (Q(".92") * A + Q(".046") * p) / 6 < Q("1.1")
    print("PASS entry, normalized variables and radial bounds")


def energy():
    # Local norm equivalences, frequency variation and derivative bounds.
    assert 1 - 1 / (2 * rho**2) > Q(".936")
    shift = Q("1.1") / (2 * rho)
    assert c * c - 1 > c * shift
    assert (b * b * Q(".936") - 1 - shift**2) * (b * b - 1) > shift**2
    assert Q("1.04") ** 2 * Q(".936") > 1
    assert 1 + shift**2 / Q(".936") < Q("1.03") ** 2
    assert Q("1.1") / (4 * rho**2 * Q(".936")) < Q(".038")
    assert 1 / (8 * rho**2 * Q(".936")) + 2 * Q(".1") * Q(".038") < Q(".026")
    assert Q(".31") * (Q(".038") + Q("1.04") / (4 * rho)) < Q(".042")
    assert Q(".20") * W + Q(".038") * Q("1.111") + Q("1.04") * Q(".111") / (
        4 * rho
    ) < Q(".141")
    # Weight, average and first negative maximum.
    assert h * (4 / Q("3.075") - 1 / Q("1.175")) < Q(".08")
    assert h * (1 / Q("1.075") - 2 / Q("3.175")) < Q(".05")
    assert h / 3 * 4 * Q(".175") / Q("3.075") * 6 * h / Q("3.075") ** 2 < Q(".004")
    assert exp(Q(".08") * Q(".30") + Q(".05") / 8 + Q(".053") * u) < Q("1.05")
    assert Q(".31") / (2 * rho**2 * Q(".936")) < Q(".022")
    assert (Q("1.1") ** 2 + Q(".111")) / (2 * rho**2 * Q(".936")) < Q(".10")
    assert Q("1.04") ** 2 * Q(".26") / rho < Q(".11")
    assert Q("1.04") / (2 * rho) < Q(".186")
    threshold = Q(".215")
    assert 2 * (Q("1.1") + Q(".141")) < Q("2.49")
    assert Q(".186") + (1 - Q(".132") * W) / Q("2.49") < Q(".6")
    ratio = (6 * Q("1.254") * Q("1.05") + Q(".6") * (c * Q(".045")) ** 2) / (
        (1 - Q(".132") * W) / Q("2.49") - Q(".186")
    )
    assert ratio < 42
    L = b * threshold * Q("1.415") * exp(Q(".026") + u / 4) / (r / 2 - A / 4)
    assert L < Q(".96")
    assert c * root(Q(42)) * eps * exp(Q(".026") + (L + u) / 4) < threshold**2
    # From R=0 to the positive end
    assert b * threshold * exp(Q(".141") * Q(".35")) < A
    assert r / 2 * (1 - 1 / lower(Q(".93") * Q(".35")) ** 2) / (
        1 + 1 / lower(Q(".93") * Q(".35")) ** 2
    ) > Q(".141")
    a = R * Q(".90")
    assert R * (exp(a) ** 2 - 1) / (exp(a) ** 2 + 1) < Q(".80")
    assert p * 2 / (lower(r * Q(".90")) + 1 / exp(r * Q(".90"))) < Q(".133")
    v = Q(".133")
    w = Q("1.04") * threshold
    at_zero = (
        h * v * v
        + (Q(".92") * w + Q(".046") * v) ** 2
        + Q(".9") * (Q(".97") * w + Q(".22") * v) ** 2
    ) / (4 - Q(".60") * u)
    assert at_zero < Q(".03") and v + Q("1.1") * at_zero < p
    print("PASS action at first crossing and global continuation")


def iterate():
    assert Q("1.415") ** 2 > 2 and 2 * Q("1.415") < Q("2.84")
    assert exp(Q(".026") + u / 4) < Q("1.085")
    assert (Q("1.10") + Q(".11") * W) / r + Q(".10") * Q(".1") ** 2 < Q("1.25")
    # First use w<=1 instead of .1, to start the same estimate.
    assert (Q("1.10") + Q(".11") * W) / r + Q(".10") < Q("1.35")
    assert c * Q(".045") * Q("1.37") ** 2 * root(
        Q("1.05") * Q("1.35") / (3 * Q("1.246"))
    ) < Q(".1")
    for e, d, w, next_e in [
        (Q(".215"), Q("1.37"), Q(".057"), Q(".15")),
        (Q(".15"), Q("1.27"), Q(".05"), Q(".14")),
        (Q(".14"), Q("1.28"), Q(".052"), Q(".14")),
    ]:
        assert Q("1.085") / (1 - Q("1.085") * e * b * Q("2.84") / (4 * r)) < d
        assert (
            c * d * d * Q(".045") * root(Q("1.05") * Q("1.25") / (3 * Q("1.246"))) < w
        )
        floor = (
            (1 - Q(".022") * W) * (2 - w * w) / (2 * R * d * d)
            - Q(".11") * W * d * d / r
            - Q(".10") * w * w * d * d
        )
        assert eps * c * d * root(3 * Q("1.254") * Q("1.05") / floor) < next_e**2, (
            float(floor)
        )
    # Fresh angular weights and sharpened action bounds from the first grid.
    assert Q(".97") * b * d * e + Q(".22") * p < Q(".24")
    assert exp((Q(".08") + Q(".05")) * Q(".24") + Q(".053") * u) < Q("1.05")
    assert Q(".35") * (e * d) ** 2 < Q(".12")
    assert Q(".96") ** 2 < 1 - Q(".078") and Q("1.04") ** 2 > 1 + Q(".078")
    for d, e in [(Q("1.28"), Q(".122")), (Q("1.24"), Q(".120"))]:
        assert c * d * eps * root(3 * Q("1.254") * Q("1.05") / Q(".75")) < e**2
        assert Q("1.085") / (1 - Q("1.085") * e * b * Q("2.84") / (4 * r)) < Q("1.24")
    for a, w in [(Q(".1"), Q(".04")), (Q(".12"), Q(".034"))]:
        assert c * d * eps * root(Q("1.05") * Q("1.47") / (3 * Q("1.246"))) / a < w
    assert Q("1.05") * Q("1.25") / (3 * Q("1.246")) < Q(".40")
    assert Q("1.05") * Q("1.03") ** 2 / (3 * Q("1.246") * r) < Q(".35")
    assert exp(Q(".026") + Q(".042") * (u + b * e * d * Q("2.84") / r)) < Q("1.07")
    # Initial tangent coefficients and final weight variations.
    assert Q("1.04") / (2 * rho) < Q(".19")
    assert c * b < Q("1.28")
    assert Q(".97") * ai + Q(".22") * p < Q(".055")
    assert Q("1.07") * ai * (12 + Q(".19")) + Q(".27") * 3 * p + Q(".29") * (
        p + ai
    ) < Q(".41")
    assert Q("1.04") ** 2 / (2 * rho**2) < Q(".069")
    assert Q("1.04") ** 2 / rho < Q(".40")
    # Tail comparison at radius 8 uses tanh(7.68)>.999.
    assert lower(Q(".96")) ** 16 > 1999
    assert 1 / (Q("1.5") * Q(".96") * Q(".999")) < Q(".71")
    assert 2 / (Q(".96") * Q(".999")) < Q("2.1")
    print("PASS action iteration, initial derivatives and tails")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    local()
    energy()
    iterate()
