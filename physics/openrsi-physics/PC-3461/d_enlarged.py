"""Exact inequalities for D_ENLARGED.md, using the bridge Taylor bounds."""

from fractions import Fraction as Q
from d_bridge import exp, root

k, h = Q(".398"), Q(".158")
sig = Q("1.116")


def err(G, F, R, extra=0):
    return root((2 * k * (F / sig + R * G + extra)) ** 2 + (Q("1.12") * G) ** 2)


def early():
    p, A = Q(".15"), Q(".0052")
    assert Q(".0004") ** 2 < A * A * Q(".006")
    assert Q(".0004") ** 2 < Q(".87") ** 2 * Q(".006") ** 3
    assert Q("1.123") - h / 8 > Q("1.103")
    assert 1 / (1 - h / 8 / Q("3.123")) / sig < Q(".91")
    assert h / Q("3.123") < Q(".051")
    assert 2 * (Q(".127") + h / 8) * k / Q("3.103") < Q(".038")
    assert Q(".254") * exp(h / 4) / (1 - h / 8 / Q("1.123")) < Q(".27")
    assert Q(".439") ** 3 / (1 - h / 8 / Q("1.123")) < Q(".443") ** 3
    assert Q(".443") / (2 * Q("1.103")) < Q(".201")
    # Last ell bound
    q = k**3 * Q(".16") + 2 * k * Q("1.1") * Q(".051") / 8
    assert Q(".91") * (1 + q * Q(".91")) < Q(".93")
    assert Q(".91") * (q * Q(".038") + 2 * k * Q("1.1") * Q(".038")) < Q(".04")
    assert Q(".91") * Q(".135") < Q(".13")
    assert 1 / (1 + Q(".246") / (2 * Q("1.147"))) < Q(".91")
    b2 = (Q(".91") * Q(".067") + Q(".038") * root(p)) ** 2
    l2 = 2 * (Q(".93") * Q(".067") + Q(".04") * root(p)) ** 2
    assert (Q("4.4") + h * p + b2 + Q("1.3") * l2) / (
        4 - Q("1.3") * (1 + 2 * Q(".13") ** 2) / 4
    ) < Q("1.23")
    assert Q(".04") + Q(".13") * Q("1.23") < Q(".20")
    assert Q(".222") * Q("1.23") + Q(".201") * Q(".2") < Q(".32")
    assert Q(".201") * Q(".93") < Q(".19")
    assert h * p + b2 < Q(".04")
    assert root(1 + (2 * k * Q("1.1") / sig) ** 2) < Q("1.28")

    def g(ell, b, v, c=Q("1.28")):
        return k * c * ell / Q("3.123") + k * (k * v + b) / (3 * sig)

    for G, F, goal in [
        (g(Q(".93"), Q(".91"), 0), Q(".19"), Q(".55")),
        (g(Q(".2"), Q(".038"), 1), Q(".32"), Q(".34")),
    ]:
        assert err(G, F, Q("1.1")) < goal
    u = Q(".15") / Q(".8")
    v = Q(".013")
    assert Q(".0052") / Q(".4") <= v
    D = Q(".125") * (Q(".3") + 2 * (Q(".19") * v + Q(".32") * u)) + Q("1.25") * (
        Q(".55") * v + Q(".34") * u
    )
    assert Q("1.25") * exp(D) < Q("1.6")
    # upper exit
    assert Q(".222") / 4 + Q(".201") / 8 < Q(".09")
    assert Q(".93") * Q(".03") + Q(".04") * Q(".16") + Q(".13") / 4 < Q(".125")
    assert err(g(Q(".125"), Q(".035"), Q(".16")), Q(".09"), Q(".8")) < Q(".11")
    assert Q(".91") * Q(".03") + Q(".038") * Q(".16") < Q(".035")
    assert h * Q(".16") + (Q(".91") * Q(".22") + Q(".038") * Q(".4")) ** 2 < Q(".08")
    assert sum(Q("1.24") ** i / Q(j) for i, j in enumerate([1, 1, 2, 6, 24, 120])) > Q(
        ".91"
    ) / Q(".27")
    assert Q(".067") * exp((Q(".93") + Q(".13") * Q("1.75")) / 2) ** 2 < Q(".22")
    assert Q(".0052") * exp(Q(".62") + Q(".11") * Q("1.75")) < Q(".03")
    assert Q(".08") + Q("2.6") * (Q(".93") * Q(".22") + Q(".04") * Q(".4")) ** 2 < Q(
        ".32"
    )
    for p in [Q(".15"), Q(".04")]:
        ell = Q(".93") * A + Q(".2") * p
        b = Q(".91") * A + Q(".038") * p
        y = Q(".051") * ell * b + Q(".038") * p
        var = Q("12.5") * A
        P = 3 * p
        b1 = Q(".91") * var + Q(".038") * P
        y1 = Q(".052") * ell * var + Q(".038") * P
        d = h * (b + 2 * k * p) / Q("3.103")
        z1 = ((2 * h * p + k * b) * P + (k * p + 2 * b) * b1) / 3
        z2 = (k * p + 2 * b) * d / 3
        Tu = Q("1.1") * Q("1.23") * p + Q(".6") * ell
        Tl = Q(".6") * Q("1.23") * p + Q("1.6") * ell
        u1 = (4 * p + Q("4.4") * P + 2 * z1) / (4 - Tu)
        u2 = (Tl + 2 * z2) / (4 - Tu)
        L = (
            var + k**3 * (P * b + p * b1) + 2 * k * (y + Q("1.1") * y1) + Q(".135") * u1
        ) / (1 - (k**3 * p + 2 * k * Q("1.1")) * d - Q(".135") * u2)
        U = u1 + u2 * L
        F = Q(".222") * U + Q(".201") * L
        E = err(
            g(L, b1 + d * L, P) + k / Q("3.123") * 2 * k * ell / sig,
            F,
            Q("1.1"),
            g(ell, b, p),
        )
        D = Q(".125") * (Q(".36") + Q(".19") * A + Q(".32") * p) + Q("1.25") * (
            Q(".55") * A + Q(".34") * p
        )
        if p == Q(".15"):
            assert (
                L < Q(".19")
                and U < Q(".70")
                and F < Q(".20")
                and E < Q(".22")
                and D < Q(".12")
            )
        else:
            assert (
                L < Q(".10")
                and U < Q(".18")
                and F < Q(".06")
                and E < Q(".08")
                and D < Q(".068")
            )
        assert 2 * h * p + k * b + (k + 2 * (Q(".91") * Q(".87") + Q(".038"))) * (
            b1 + d * L
        ) / 3 < Q(".12")
    assert Q("1.6") - Q(".2") - Q(".24") >= Q("1.16")
    assert Q("1.6") - Q(".06") - Q(".136") >= Q("1.4")
    a = Q("1.53") / Q("1.16")
    assert a + (10 - a) / (1 + Q(".92") + Q(".92") ** 2 / 2 + Q(".92") ** 3 / 6) < 5
    a = Q("1.35") / Q("1.4")
    assert a + (5 - a) / (1 + Q("2.35") + Q("2.35") ** 2 / 2 + Q("2.35") ** 3 / 6) < Q(
        "1.6"
    )
    print("PASS earlier segment")


def state():
    m0 = Q(447, 1024)
    m1 = Q(449, 1024)
    assert (3 * m1 - 1) / 2 < h < k * k and Q(
        "1.116"
    ) ** 2 < 3 - 4 * m1 < 3 - 4 * m0 < Q("1.12") ** 2
    rho = Q("2.8")
    assert rho * k < sig
    assert 2 - 4 * m1 > Q(".246") and 2 - 4 * m0 < Q(".254")
    assert Q("1.123") < 2 - 2 * m1 and 2 - 2 * m0 < Q("1.127")
    # after the first bridge entry
    A = Q(".0052")
    p = Q(".006")
    b = Q(".91") * A + Q(".038") * p
    ell = Q(".93") * A + Q(".04") * p + Q(".13") * Q("1.23") * p
    assert (
        Q("1.1") * 4 * p
        + h * p * p
        + b * b
        + Q("1.3") * (ell * ell + (Q("1.23") * p) ** 2)
    ) / 4 < Q(".007")
    assert (1 + Q("1.2") * Q(".007") / p) * p < Q(".015")
    assert 4 * Q("1.2") * Q(".0144") + 4 * Q(".007") + Q(".007") ** 2 < Q(".1")
    # restricted box
    assert Q(".93") * Q(".13") + Q(".04") * Q(".015") + Q(".13") * Q(".007") < Q(".125")
    assert Q(".246") / (1 + h / 8 / Q("1.123")) > Q(".24")
    assert Q(".254") * exp(h * Q(".007")) / (1 - h / 8 / Q("1.123")) < Q(".264")
    assert m0**3 / exp(h * Q(".007")) / (1 + h / 8 / Q("1.123")) > Q(".431") ** 3
    assert 2 * Q(".443") / 3 + Q(".264") < Q(".56")
    assert (2 * Q(".443") / 3 - Q(".24")) / Q("1.103") < Q(".06")
    assert (8 * Q(".431") / 3 + 2 * Q(".24")) / Q("1.147") ** 2 > Q("1.23")
    assert (8 * Q(".443") / 3 + 2 * Q(".264")) / Q("1.103") ** 2 < Q("1.41")
    assert Q(".06") ** 2 < 4 * Q(".04") * Q(".1")
    assert Q(".06") ** 2 < 4 * Q(".04") * (Q(".8") - Q("1.41") / 2)
    # |u| <= 1.08 p + .425 A^2
    den = 4 - (Q(".32") + Q(".8") * 22 * Q(".13") ** 2) * Q(".007")
    assert (
        4 * Q("1.07")
        + Q(".015") * (h + 11 * Q(".038") ** 2 + Q(".8") * 22 * Q(".04") ** 2)
    ) / den < Q("1.08")
    assert Q("1.1") * (Q(".91") ** 2 + Q(".8") * Q(".93") ** 2) / den < Q(".425")
    assert Q(".93") + Q(".13") ** 2 * Q(".425") < Q(".94")
    assert Q(".04") + Q(".13") * Q("1.08") < Q(".19")
    assert Q(".222") * Q(".425") * Q(".13") + Q(".201") * Q(".94") < Q(".205")
    assert Q(".222") * Q("1.08") + Q(".201") * Q(".19") < Q(".29")
    # angular upper from energy
    assert 1 + Q(".264") / (2 * Q("1.103")) < Q("1.12")
    assert k**3 * Q(".015") + 2 * k * Q("1.07") * Q(".051") / 8 < Q(".008")
    assert 2 * k * Q("1.07") * Q(".038") < Q(".033")
    assert Q("1.12") * (1 + h / 8 / Q("3.123")) < Q("1.13")
    assert Q("1.12") * 2 * Q(".147") * k / Q("3.123") < Q(".044")
    assert root(Q(".033") ** 2 + Q(".044") ** 2) < Q(".056")
    assert Q("1.14") ** 2 * Q("1.11") < Q("1.45")
    assert Q(".132") ** 2 * 21 < Q(".38") and Q(".056") ** 2 * 21 < Q(".07")
    # shear
    assert 1 - 1 / (2 * rho**2) > Q(".936")
    assert Q("1.07") / (2 * rho) < Q(".192")
    assert Q("1.11") ** 2 - 1 > Q(".192") * Q("1.11")
    assert (Q("1.15") ** 2 * Q(".936") - 1 - Q(".192") ** 2) * (Q("1.15") ** 2 - 1) > Q(
        ".192"
    ) ** 2
    assert (
        Q("1.04") ** 2 * Q(".936") > 1
        and 1 + Q(".192") ** 2 / Q(".936") < Q("1.03") ** 2
    )
    assert Q("1.07") / (4 * rho * rho * Q(".936")) < Q(".037")
    assert 1 / (8 * rho * rho * Q(".936")) + 2 * Q(".07") * Q(".037") < Q(".024")
    assert Q(".28") + Q(".29") * (Q(".037") + Q("1.04") / (4 * rho)) < Q(".33")
    # first stop
    eps = Q(".0004")
    assert Q("1.5") * root(Q("1.5") * eps) < Q(".037")
    assert Q("1.11") * Q("1.15") * exp(
        Q(".024") + Q(".33") * (Q("3.05") * Q(".037") + Q(".007"))
    ) < Q("1.50")
    assert Q("1.08") / Q("1.5") + Q(".425") * Q("1.5") ** 3 < Q("2.16")
    U = Q("2.16") * eps
    assert Q("11.6") * U + Q(".67") * U**2 + Q(".07") * Q(".015") ** 2 < Q(".101") ** 2
    assert (
        Q("11.6") * (Q("1.07") * eps / Q("1.5") + Q("1.07") ** 2 * U)
        + Q(".67") * U**2
        + Q(".07") * Q(".015") ** 2
        < Q(".13") ** 2
    )
    # if zero first, control the whole future directly from E0
    assert Q("1.15") * Q("1.25") * Q(".037") < Q(".13")
    # B
    assert Q(".158") * (4 / Q("3.103") - 1 / Q("1.147")) < Q(".067")
    assert Q(".158") * (1 / Q("1.103") - 2 / Q("3.147")) < Q(".045")
    assert exp((Q(".067") + Q(".045")) / 8 + Q(".053") * Q(".007")) < Q("1.015")
    assert Q("1.04") ** 2 * Q(".28") / rho < Q(".11")
    assert Q(".29") / (2 * rho**2 * Q(".936")) < Q(".022")
    assert h / 3 * 2 * (2 * Q(".147") / Q("3.103")) * 6 * h / Q("3.103") ** 2 < Q(
        ".004"
    )
    for e, d, S, rm, rp, ep in [
        (Q(".101"), Q("1.25"), Q(".145"), Q(".93"), Q("1.07"), Q(".047")),
        (Q(".047"), Q("1.11"), Q(".08"), Q(".98"), Q("1.02"), Q(".034")),
        (Q(".034"), Q("1.09"), Q(".049"), Q(".99"), Q("1.01"), Q(".034")),
    ]:
        assert (
            exp(Q(".024") + Q(".33") * (Q("2.84") * Q("1.15") * d * e / rm + Q(".007")))
            < d
        )
        assert Q("1.03") ** 2 * 2 / Q(".93") * Q("1.015") / (3 * Q("1.246")) < Q(".63")
        w = Q("1.11") * root(Q(".63")) * d * d / 15
        lower = (
            (1 - Q(".022") * S) * (2 - w * w) / rp / d**2
            - Q(".11") * S * d * d * 2 / rm
            - Q(".20") * w * w * d * d
        ) / 2
        assert (
            eps * Q("1.11") * d * root(3 * Q("1.254") * Q("1.015") / lower) < ep**2
        ), (float(ep), float(lower))
        assert lower > Q(".56")
        if d == Q("1.25"):
            # bootstrap for d=1.11 from E(0) bound, using rm=.93
            assert exp(
                Q(".024")
                + Q(".33")
                * (Q("2.84") * Q("1.15") * Q("1.11") * ep / Q(".93") + Q(".007"))
            ) < Q("1.11")
            assert Q("1.15") * Q("1.11") * ep + Q(".015") < Q(".08")
        if d == Q("1.11"):
            assert exp(
                Q(".024")
                + Q(".33")
                * (Q("2.84") * Q("1.15") * Q("1.09") * ep / Q(".98") + Q(".007"))
            ) < Q("1.09")
            assert Q("1.15") * Q("1.09") * ep + Q(".006") < Q(".049")
            assert Q(".63") * (d * ep) ** 2 < Q(".006")
    assert w < Q(".075")
    print("PASS angular energy and state")


def variation():
    e = Q(".034")
    d = Q("1.09")
    w = Q(".075")
    p = Q(".006")
    r = Q(".99")
    L = Q(".13")
    s = Q(".049")
    a = Q("1.15") * d * e
    t = Q(".011")
    T = Q(".03")
    assert Q("2.84") * a / r + Q(".007") < L
    assert Q(".205") * a + Q(".29") * p + t * t < t
    assert (Q(".205") * (L - Q(".007")) + Q(".29") * Q(".007")) / (1 - t) < T
    assert 1 / r < Q("1.02")
    assert exp(T) * Q(11, 7) < Q("1.65")
    assert exp(2 * T) * w**2 < Q(".006")
    assert Q("1.04") / Q("2.8") < Q(".375")
    assert 2 * Q("1.11") * Q("1.15") + Q("1.04") / Q("5.6") < Q("2.8")
    nm = Q(".25")
    np = Q(".525")
    jm = Q(".04")
    jp = Q(".075")
    yi = Q(".018")
    DC = DF = PL = 0
    DL = D0 = 0
    for side, n, j in [(0, nm, jm), (1, np, jp)]:
        yu = 1 + j
        hd = jm + Q(".006") + side * jp
        hu = 1 + side + hd
        Du = Q("1.15") * e * (n + d * hu / 2)
        Dl = (
            Q("1.15")
            * e
            * (
                Q("2.84") / r * (n + d * hd / 2)
                + d * (Q(".35") if side == 0 else Q("2.84") / r)
            )
        )
        pY = (
            p * w * Q("1.65") + Q(".007") * j
            if side == 0
            else Q(".63") * (d * e) ** 2 * yu
        )
        Pu = exp(Q(".25") * L) * (
            3 * p * yi * (1 - side)
            + pY
            + Q(".66") * (Q("1.60") * a + Q(".007")) * Du
            + Q(".15") * s * s * yu
        )
        Pl = Q("1.60") * Pu
        Fu = Q(".22") * Du + Q(".31") * Pu + (Q(".31") * p + Q(".035") * a) * yu
        Fl = Q(".22") * Dl + Q(".31") * Pl + Q(".31") * pY + Q(".035") * a * yu
        J = Q("1.02") * (Fl + 2 * t)
        peakYi = w * w + Q("1.02") * Fu
        dDl = (Q(".5") + j + t * yu + Fl) / 2
        dc = Q(".48") * L * n + d * (
            Q(".36") * Pl + Q(".28") * s * yu + Q(".12") * L * hu
        )
        peakN = d * ((Q("2.8") * d * yi if not side else nm) + Q(".375") * d * dDl + dc)
        dl = Q("1.07") * Du + Q(".27") * Pu + Q(".29") * s * yu
        if side == 0:
            assert peakYi < yi, float(peakYi)
            D0 = dl
        DC += dc
        DF += Fl
        PL += Pl
        DL = max(DL, dl)
        if side == 0:
            assert peakN < Q(".242") and J < Q(".037") and peakYi < Q(".0175")
        else:
            assert peakN < Q(".510") and J < Q(".070")
        assert peakN < n and J < j
    # Integral variation
    assert Q("1.04") ** 2 * (Q("1.01") ** 2 + Q(".29") * s) / (2 * Q("2.8") ** 2) < Q(
        ".10"
    )
    xl = (1 - Q(".022") * s) / d**2
    xu = Q("1.10") * d * d
    Hm = jm + Q(".006")
    Hp = Hm + jp
    lead = 2 * (2 - w * w) * xl / Q("1.01") - 2 * xu * (Hm + Hp) / r
    vn = (nm + np) / r
    xcost = 2 * Q("1.1") * d * vn
    tcost = (
        Q("1.04") ** 2
        * d
        * d
        * (3 * (1 + jm + jp + (2 + jm + jp) * t) + DF)
        / (2 * Q("2.8") ** 2)
    )
    Hmax = 2 + Hp
    errcost = Q(".40") * (d * DC + Q(".28") * d * s * (vn + 2 * d * Hmax * 2 / r))
    bcost = Q(".40") * w * w * d * nm
    integral = ((xu + Q(".11") * s * d * d) * 2 / r + Q(".20") * w * w * d * d) / 2
    assert Q(".94") * a + Q(".19") * p < Q(".043")
    assert Q(".94") * Q(".0052") + Q(".19") * p < Q(".0061")
    assert exp(
        Q(".067") * Q(".043") + Q(".045") * Q(".0061") + Q(".053") * Q(".007")
    ) < Q("1.004")
    DB = Q("1.004") * (
        Q(".067") * DL + Q(".045") * D0 + Q(".053") * PL + Q(".004") * Q(".007") * DL
    )
    J = integral * DB + Q(".004") * (
        2 * Hmax * integral
        + 2 * Q("1.03") * d / r * (Q("1.03") * (nm + np) + Q(".19") * d * (2 + jm + jp))
    )
    cost = 6 * yi * Q("1.004") * integral
    assert lead > Q("2.87") and xcost < Q("1.88") and tcost < Q(".285")
    assert errcost < Q(".122") and bcost < Q(".001") and integral < Q("1.328")
    assert DB < Q(".009") and J < Q(".046") and cost < Q(".144")
    assert lead > xcost + tcost + errcost + bcost + 2 * J + cost
    print("PASS two half-line responses and angular derivative")


def axis():
    # Same normalization as D_TRANSFER section 3 with the larger lambda bound.
    lam = Q(".000011")
    assert (lam + 2 * Q(".91") * Q(".26")) * exp(Q(".0001")) < Q(".5")
    gain = Q(".6") + Q("1.25") + Q("2.3")
    assert (
        Q(".098") / 5 / Q(".15") - 10 * gain * lam > Q(".12") and gain / Q(".12") < 60
    )
    w = Q(1, 1024)
    d = Q(".000041")
    mu = Q(".0006")
    a = Q(".30")
    assert Q(".16") + Q(".35") * w + d + Q(".35") * mu * w + lam * w**2 / (
        2 * a * a
    ) < Q(".17")
    assert Q(".15") + Q(".35") * w + lam * 61 * w**2 / (2 * a * a) < Q(".16")
    err = 3 * d * w / a + mu * w * w + lam * w**3 / (4 * a**3)
    assert (1 - w) ** 2 - err > Q(".998") and err < Q(".001")
    assert 3 * Q(".15") * w / a + w * w + 61 * lam * w**3 / (4 * a**3) < Q(".002") * Q(
        ".998"
    )
    assert 10 * Q(".998") ** 2 * Q(".997") / (3 * Q("1.001") ** 3) > Q("3.28")
    assert 10 * Q("1.001") ** 2 / (3 * Q(".998") ** 3) < Q("3.37")
    assert Q("3.37") * (Q(".003") + 5 * Q(".002")) < Q(".06")
    assert w * Q(".17") * Q("3.37") / a < Q(".003")
    assert w * (Q(".16") * Q("3.37") + Q(".17") * Q(".06")) / a < Q(".003")
    print("PASS enlarged normalized jet and first cut")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    early()
    state()
    variation()
    axis()
