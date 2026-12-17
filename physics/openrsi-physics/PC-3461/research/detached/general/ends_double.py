"""Replay the C cap and check the constant chains in ends_double.md."""

from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def exp_upper(x):
    """Geometric bound from the quadratic term onward."""
    assert 0 <= x < 1
    return 1 + x + x**2 / (2 * (1 - x / 3))


def check():
    # Section 1. Convert the angular entry, then apply the half-disk bounds.
    pi0, pi1 = Q(".000162"), Q(".000165")
    assert pi0 < Q(".00016344") - Q("1.08e-7")
    assert pi1 > Q(".00016344") + Q("1.08e-7")
    x = Q("2.9642e-5") + Q("1.1e-8")
    assert Q("1.1e-8") + x**2 / (2 * (1 - x)) < Q("1.2e-8")
    assert Q("2.9642e-5") + Q("1.2e-8") < Q(".000030")
    assert Q(".000058") < Q("5.8333e-5") - Q("3.4e-8")
    assert Q("5.8333e-5") + Q("3.4e-8") < Q(".000060")
    assert Q("8e-9") / pi0 < Q(".00006")
    assert Q("2.16e-7") / pi0 < Q(".0014")
    scale = Q("6e-10") / (2 * Q(".109")) + Q(".000051")
    assert scale < Q(".00006") and 2 * scale + Q(".001226") < Q(".0014")

    # Section 2. Bootstrap, oscillation and angular integral.
    # The affine comparison starts at original time 20 and reaches j at 32.
    e_lower = sum(Q(1, factorial(k)) for k in range(13))
    e_upper = e_lower + Q(2, factorial(13))

    def affine(s, e):
        a = Q(3, 5) / e ** (s // 2)
        u = (1 - a) / (1 + a)
        return (1 - 3 * u * u) / (4 * u), 3 * (1 - u * u) / (2 * u)

    assert affine(32, e_upper)[1] > Q("4e-7") and affine(32, e_lower)[1] < Q("5e-7")
    ri, p_ini = affine(20, e_lower)
    assert ri + Q(1, 2) < Q(".00006") and p_ini < Q(".00017")
    assert Q(".00017") / Q(".49") + Q(".000062") < Q(".001")
    assert 12 * Q(".0001") + Q(".00045") < Q(".02")
    assert Q(1, 14) < Q(".072") and exp_upper(Q(".072")) < Q("1.08")
    assert exp_upper(Q(".01")) < Q("1.011")
    assert exp_upper(Q(".02")) < Q("1.021")
    assert 8**2 * 2 * Q("1.011") ** 2 < 12**2
    assert 2 * Q(22, 7) * Q("1.021") < 7
    assert (4 - Q(2, 97**2)) * Q(".96") > Q("3.83")
    assert 4 * exp_upper(Q(".04")) < Q("4.17")
    assert 2 * exp_upper(Q(".04")) < Q("2.1")
    ell, h = Q("1.07"), Q("1.04")
    R = Q(".503")
    assert Q(8, 7) < ell**2 and 1 + Q(2, 7) * R**2 < h**2
    M = Q(".0015")
    l1, h1 = Q(".0193"), Q(".0188")
    assert 12 * ell * M < l1 and 12 * h * M < h1
    assert Q("1.011") * ell * M < Q(".0017")
    assert exp_upper(Q(".0017")) < Q("1.002")
    p, pint = Q(".0002"), Q(".001")
    f1 = R * pint + Q(".251") * l1 + (p * pint + 7 * (h * M) ** 2) / 4
    assert f1 < Q(".0054")
    assert R * p + Q(".251") * ell * M * Q("1.011") + (
        p**2 + Q(".0017") ** 2
    ) / 4 < Q(".00052")
    assert f1 / 2 + Q("1.003") * Q(".02") / 4 < Q(".0078")
    assert Q(".072") + ell * Q(".0078") + Q(".55") * l1 < Q(".092")
    assert exp_upper(Q(".184")) * Q(".83") < 1
    assert exp_upper((2 * pint + h1) / 3) < Q("1.008")
    theta = Q(".501") * Q(".0017") + 3 * Q("1.003") * Q(".003") / 4 + Q(".00052") / 2
    assert theta < Q(".005") * Q(7, 8)
    assert theta + Q(1, 8) < Q(".15") * Q(7, 8)
    edge = ell / (2 * 100**2)
    assert Q(".83") * Q(".995") * Q("3.83") - edge > 2 * Q("1.55")
    assert Q("1.15") * Q("4.17") + edge < 2 * Q("2.41")
    assert Q(".992") * Q("1.55") > 3 * Q(".50")
    assert Q("1.008") * Q("2.41") < 3 * Q(".82")
    assert (
        Q(".000015") ** 2 + (Q(".000030") + R * Q(".000015") / 2) ** 2
        < Q(".00004") ** 2
    )
    c = Q(".000045")
    assert Q(".00004") ** 2 < Q(".83") * c**2
    M = Q(".00091")
    assert pi0 > Q(".82") * c**2 * 300**2 and 2 * pi1 * c**2 < M**4
    assert Q("1.008") / Q(".992") * h**2 * Q("2.1") < 3
    assert Q("2.1") * pi1 + 7 * M**2 < Q(".00036")
    small = Q("1.011") * ell * M
    assert small < Q(".001")
    assert R * p + Q(".251") * small + (p**2 + small**2) / 4 < Q(".00035")
    assert 2 * (Q(".00035") + Q(".003") ** 2) < Q(".00075")
    assert 2 * (Q(".0054") + Q(".003") * Q(".02")) < Q(".012")
    r = Q(".00075")
    assert r**2 + 2 * r * p / 3 + Q(".251") * small + (p**2 + small**2) / 12 < Q(
        ".00025"
    )
    assert 300 * Q(".98") > 290 and Q(1, 3 * 290**2) < Q(".000004")
    assert Q(".00050") + p / (3 * 290**2) + Q(".000004") < Q(".00051")
    assert max(abs(Q(".00005448") - z / 3) for z in (pi0, pi1)) < Q(".000001")
    assert Q(".00051") + Q(".000047") + Q(".000001") < Q(".00056") < Q(".001226") / 2

    # Section 3. Variations. Bounds in this block are coefficients of T.
    b1 = Q(".0117")
    assert 12 * ell * M < b1
    assert Q("1.008") * (1 + b1 / 3 + 4 * h * ell * Q("4.17") / 3) < Q("7.5")
    assert Q("1.008") * (1 + small / 3 + 2 * h * ell / 3) * Q("2.1") < 4
    assert Q("7.5") * pi1 * Q("2.1") + 28 * M**2 < Q(".003")
    assert Q(".00036") + Q(".504") * Q(".003") + Q(".252") * b1 < Q(".005")
    forcing = 2 * r + Q(".005")
    assert 3 * forcing < Q(".020") and forcing + Q(".000004") < Q(".00651")
    assert Q(".00651") + 13 * Q(".000047") < 6 * Q(".001226")
    assert (r + Q(".020") / 2 + Q(".005")) / 2 < Q(".008")
    initial = Q("1.252") * Q("5e-8") * 13 * h / Q(".000058") + ell * Q(".00651") / 2
    assert initial < Q(".026")
    assert Q("1.08") * (Q(".026") + ell * (Q(".0078") + Q(".008")) + 2 * b1) < Q(".074")
    assert Q("1.08") * ell / 8 < Q(".146")

    # Section 4. Assume |d times the derivative in d| <= 1/10.
    rc = Q(".999996")
    assert Q(4, 15) / Q(".83") < (Q(".575") * rc) ** 2
    assert Q(".020") + Q(".0014") * 6 < Q(".030") * rc
    assert Q(".1") + Q(".00006") < Q(".101") * rc
    a, b = 1 - Q(".575") * Q(".146"), Q(".575") * Q(".074") + Q(".030")
    assert (a, b) == (Q(".91605"), Q(".07255"))
    c, g = 1 - Q(".020") - Q(".074"), 1 + Q(".146")
    den = a * c - b * g
    assert den > 0
    T = (a + g * Q(".101")) / den
    y = (b * T + Q(".101")) / a
    dn = Q(".146") * y + Q(".074") * T
    assert T < Q("1.40") and y < Q(".223") and dn < Q(".137")
    assert Q(".223") + Q(".020") * Q("1.40") < Q(".252")
    assert Q(".00006") + Q(".0014") * 6 * Q("1.40") < Q(".013")
    assert (Q(".003") + b1) / 3 < Q(".005")
    assert Q("1.008") * Q("4.17") < Q("4.21")
    margin = 2 - 2 * Q(".252") - Q(".005") * Q("1.40") - Q(".5")
    err = 2 * (h * Q(".137") + Q(".535") * Q(".252"))
    assert margin > 0 and margin**2 > err**2 * Q("4.21") / Q("1.5")
    print("PASS rational bootstrap, variation and offset bounds.")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "check"
        run(
            [
                "c++",
                "-std=c++20",
                "-O3",
                "-ffp-contract=off",
                "-fno-fast-math",
                "-frounding-math",
                str(Path(__file__).with_suffix(".cpp")),
                "-o",
                binary,
            ],
            check=True,
        )
        run([binary], check=True)
    check()


if __name__ == "__main__":
    main()
