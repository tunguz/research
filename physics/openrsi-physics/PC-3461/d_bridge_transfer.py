"""Rational estimates in D_TRANSFER.md."""

from fractions import Fraction as Q

from d_bridge import exp, root


def verify():
    k = Q(".419")
    h = Q(".175")
    rho = Q("2.61")
    assert Q(".45") ** 3 / (1 - h * Q(".125") / Q("1.1")) < Q(".454") ** 3
    assert Q("1.1") - h * Q(".125") > Q("1.078")
    assert Q(".454") / (2 * Q("1.078")) < Q(".211")
    p = Q(".15")
    assert Q(".00002") ** 2 < Q(".045") ** 2 * Q(".006") ** 3
    assert Q(".94") * Q(".045") + Q(".05") < Q(".094")
    assert Q(".058") * Q(".125") * Q(".094") + Q(".05") < Q(".051")
    assert Q(".045") + k**3 * p * Q(".094") + 2 * k * Q("1.1") * Q(".051") < Q(".095")
    den = 4 - Q("1.3") * (1 + 2 * Q(".18") ** 2) * Q(".25")
    assert (Q("4.4") + (h + Q(".094") ** 2 + Q("2.6") * Q(".095") ** 2) * p) / den < Q(
        "1.22"
    )
    assert Q(".095") + Q(".18") * Q("1.22") < Q(".315")
    assert Q(".227") * Q("1.22") + Q(".211") * Q(".315") < Q(".35")
    assert k / Q("3.1") < Q(".136")
    assert 1 + (2 * k * Q("1.1") * Q(".915")) ** 2 < Q("1.32") ** 2

    def g(l, b, v, c):
        return Q(".136") * c * l + Q(".14") * Q(".915") * (k * v + b)

    def err(G, F, R, extra=0):
        return root(
            (2 * k * (Q(".915") * F + R * G + extra)) ** 2 + (Q("1.15") * G) ** 2
        )

    assert g(Q(".315"), Q(".094"), 1, Q("1.32")) < Q(".125")
    assert err(Q(".125"), Q(".35"), Q("1.1")) < Q(".42")
    assert Q("1.1") / (2 * rho) < Q(".211")
    assert Q("1.211") / Q(".789") < Q("1.25") ** 2
    assert 1 / (4 * rho * Q(".789")) < Q(".125")
    L = p / Q(".8")
    assert (
        Q("1.25")
        * exp(Q(".125") * (Q(".3") + 2 * Q(".35") * L) + Q("1.25") * Q(".42") * L)
        < 2
    )
    # Exits
    assert (h / 4 + 2 * h * Q(".125") / Q("1.078")) / 6 < Q(".015")
    assert exp((Q(".022") + Q(".015")) / 2) + 2 * k * Q(".094") * p / 12 < Q("1.1")
    assert Q(".227") / 4 + Q(".211") / 8 < Q(".084")
    assert Q(".2") / Q(".27") + Q(".2") / Q(".55") + Q(".48") / Q(".75") < Q("1.75")
    assert Q(".15") * exp(Q(".08") ** 2 / Q(".90")) < Q(".16")
    t = Q(".16")
    assert Q(".94") * Q(".07") * root(t) + Q(".05") * t < Q(".035")
    assert 2 * k * Q(".8") * Q(".058") / 8 * Q(".94") < Q(".01")
    assert k**3 * Q(".035") + 2 * k * Q(".8") * (
        Q(".058") / 8 * Q(".05") + Q(".05")
    ) < Q(".051")
    assert Q("1.01") * Q(".07") * root(t) + Q(".051") * t + Q(".18") / 4 < Q(".125")
    assert 1 + (2 * k * Q(".8") * Q(".915")) ** 2 < Q("1.21") ** 2
    assert err(g(Q(".125"), Q(".035"), t, Q("1.21")), Q(".084"), Q(".8")) < Q(".10")
    assert h * t + (Q(".94") * Q(".07") + Q(".05") * root(t)) ** 2 < Q(".036")
    assert Q("1.2") + Q(".1") + Q(".018") / 2 < Q("1.32")
    assert Q(".00002") / Q(".006") * exp(Q("1.32") * Q("1.75") / 3) ** 3 < Q(".07")
    assert Q(".036") + Q("2.6") * (Q("1.01") * Q(".07") + Q(".051") * root(t)) ** 2 < Q(
        ".32"
    )
    print("PASS earlier incoming segment and both exit tests")
    # Variations
    assert Q("8.75") * Q(".045") < Q(".4")
    assert h / (Q("1.078") + 2) * (Q(".094") + 2 * k) < Q(".06")
    assert Q(".94") * Q(".40") + Q(".05") * 3 <= Q(".526")
    assert Q(".058") * Q(".315") * p * Q(".40") + Q(".05") * 3 < Q(".152")
    assert ((2 * h + k * Q(".094")) * 3 + (k + 2 * Q(".094")) * Q(".526")) / 3 < Q(
        ".50"
    )
    assert (k + 2 * Q(".094")) * Q(".06") / 3 < Q(".013")
    assert Q("1.1") * Q("1.22") + Q(".6") * Q(".315") < Q("1.54")
    assert Q(".6") * Q("1.22") + Q("1.6") * Q(".315") < Q("1.24")
    assert Q(".4") + k**3 * (3 * Q(".094") + Q(".526")) * p + 2 * k * (
        Q(".051") + Q("1.1") * Q(".152")
    ) < Q(".60")
    assert (k**3 * p + 2 * k * Q("1.1")) * Q(".06") * p < Q(".009")
    den = 4 - Q("1.54") * p
    assert (4 + Q("4.4") * 3 + p) / den < Q("4.61")
    assert (Q("1.24") * p + 2 * Q(".013") * p**2) / den < Q(".051")
    assert (Q(".6") + Q(".18") * Q("4.61")) / (Q(".991") - Q(".18") * Q(".051")) < Q(
        "1.46"
    )
    assert Q("4.61") + Q(".051") * Q("1.46") < Q("4.69")
    assert Q(".227") * Q("4.69") + Q(".211") * Q("1.46") < Q("1.4")
    assert Q(".50") + Q(".013") * Q("1.46") * p < Q(".51")
    dg = g(Q("1.46"), Q(".526") + Q(".06") * p * Q("1.46"), 3, Q("1.32")) + Q(
        ".136"
    ) * Q(".77") * Q(".315")
    assert err(dg, Q("1.4"), Q("1.1"), Q(".125")) < Q("1.8")
    assert (h + Q(".094") ** 2) * p / 2 < Q(".02")
    assert 1 + Q(".51") * p + 3 * (Q(".02") - Q("1.6") + Q("1.4") * p) < 0
    assert Q("1.4") + 2 * (Q(".125") * Q(".35") + Q("1.25") * Q(".42")) < Q("2.54")
    assert (Q("1.51") - Q("2.54") * p) * Q("1.6") > Q("1.25") * (1 + Q("1.8") * p)
    assert Q("1.51") - Q("2.54") * Q(".04") > Q("1.4")
    assert Q("1.25") * (1 + Q("1.8") * Q(".04")) <= Q("1.34")
    assert exp(Q("1.68") * Q("1.12") / 2) ** 2 * Q(".006") < Q(".04")
    assert Q(".00002") ** 2 <= Q(".0025") ** 2 * Q(".04") ** 3
    assert Q("1.51") - Q("2.54") * p > Q("1.12")
    assert Q("1.25") * (1 + Q("1.8") * p) < Q("1.6")
    a = Q("1.6") / Q("1.12")
    x = Q("1.12") * Q(".8")
    assert exp(x) * Q(".04") < Q(".10")
    assert a + (10 - a) / (1 + x) < 7
    a = Q("1.34") / Q("1.4")
    assert a + (7 - a) / (
        exp(Q(".168") * Q("1.4")) - Q(2, 2432902008176640000)
    ) ** 10 < Q("1.6")
    print("PASS tangent cone and contraction before the bridge test")


def axis():
    # Axis jet estimates before starting the C++ interval propagation.
    w = Q(1, 128)
    a = Q(".26")
    aa = Q(".35")
    d = Q(".000002")
    mu = Q(".00015")
    l = Q(".0000005")
    assert exp(Q(1)) * Q(".162") ** 2 * Q(".342") < Q(".42") ** 3 * Q("1.10")
    assert (l + 2 * Q(".91") * Q(".26")) * exp(Q(".00001")) < Q(".5")
    assert 2 * Q(".83") * Q(".67") > 1
    assert Q(".5") + 2 * Q(".17") * Q(".26") + 2 * Q(".91") * Q(".87") < Q("2.3")
    assert Q(".25") + Q(".17") < Q(".6")
    assert (
        Q(".5")
        + 2 * Q(".17") * Q(".26")
        + 4 * Q(".17") * Q(".87")
        + 2 * Q(".91") * Q("1.40")
        < 5
    )
    gain = Q(".6") + Q("1.25") + Q("2.3")
    assert Q(".098") / 5 / Q(".15") - 10 * gain * l > Q(".12") and gain / Q(".12") < 60
    # H_j and delta H_j bounded by w^j/j! times 1 and .03 respectively.
    assert Q(".16") + aa * w + d + aa * mu * w + l * w**2 / (2 * a**2) < Q(".17")
    assert Q(".15") + aa * w + l * 61 * w**2 / (2 * a**2) < Q(".16")
    e = 3 * d * w / a + mu * w**2 + l * w**3 / (4 * a**3)
    assert (1 - w) ** 2 - e > Q(".98") and e < Q(".001")
    assert 3 * Q(".15") * w / a + w**2 + 61 * l * w**3 / (4 * a**3) < Q(".02") * Q(
        ".98"
    )
    assert 10 * Q(".98") ** 2 * Q(".97") / (3 * Q("1.001") ** 3) > Q("3.08")
    assert 10 * Q("1.001") ** 2 / (3 * Q(".98") ** 3) < Q("3.55")
    assert Q("3.55") * (Q(".03") + 5 * Q(".02")) < Q(".5")
    assert w * Q(".17") * Q("3.56") / a < Q(".02")
    assert w * (Q(".16") * Q("3.56") + Q(".17") * Q(".5")) / a < Q(".02")
    # Tails of the value and first variation of the mode transfer.
    assert exp(Q(".05")) / 6 < Q(".2") and exp(Q(".05")) / 2 < 1
    print("PASS fixed-c direction and normalized axis mode at the initial cut")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
    axis()
