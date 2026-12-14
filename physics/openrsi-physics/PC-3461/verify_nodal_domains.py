"""Check the finite-cut algebra, interval labels and grid tests."""

from itertools import product

from sympy import Rational as D, diff, expand, simplify, symbols

from nodal_shoot import B, Inconclusive, _faces, check_shell, classify

if not __debug__:
    raise RuntimeError("Assertions are required")


def algebra():
    q, R, G, w, Y, a, d = symbols("q R G w Y a d", real=True, positive=True)

    # These are polynomial identities on the full domain after clearing powers of q.
    def dx(f):
        return (
            diff(f, q) * R
            + diff(f, R) * (6 * G - 2)
            + diff(f, w) * (-10 * Y - 3 * R * w) / q
            + diff(f, Y) * G * w
        )

    def ds(f):
        return q ** D(1, 2) * dx(f)

    Z = q ** D(7, 4) * w
    V = 35 * G / 2 - D(5, 2) - 35 * R**2 / (16 * q)
    assert simplify(ds(ds(Z)) + V * Z) == 0
    assert simplify(4 * Z * ds(Z) - w * (-40 * Y - 5 * R * w) * q**3) == 0
    assert simplify(dx(q**3 * w) + 10 * q**2 * Y) == 0
    assert (
        expand(
            (a - R) ** 2
            - (a - R) * (d - R)
            + (d - R) ** 2
            - (R**2 - R * (a + d) + a**2 - a * d + d**2)
        )
        == 0
    )
    assert D(4, 3) * (1 + D(4, 32)) < D(5, 4) ** 2
    assert -1 + D(12, 60) + D(1, 4) == -D(11, 20)
    assert D(35, 2 * 60) < D(35, 16)
    print(
        "PASS mode transformation, outgoing sign, energy square and stopping constants"
    )


def intervals():
    # Decimal radii and endpoints are enclosed outwards, including in the sign test.
    for center, digits, n, label, count, xi in [
        ((".1", ".16", ".006"), 6, None, "singular", 0, -1),
        ((".2", ".33", ".0245"), 10, None, "singular", 0, 1),
        ((".28", ".4032", ".04"), 18, None, "singular", 2, 1),
        ((".28", ".4032", ".04"), 18, 1, "high", 2, 1),
        ((".28", ".4032", ".04"), 18, 2, "low", 2, 1),
        ((".28", ".4032", ".04"), 18, 3, "low", 2, 1),
        ((".3125", ".4296875", ".043"), 22, 4, "low", 4, 1),
        ((".95", "1", ".01"), 4, None, "escape", 0, -1),
        ((".2", ".32", ".024576"), 10, 0, "low", 0, 0),
    ]:
        box = [B(x, B(10) ** -digits) for x in center]
        r = classify(*box, n)
        assert (r.side, r.nodes_to_cut, r.initial_sign) == (label, count, xi), r
        print("PASS", center, "radius 1e-" + str(digits), "n", n, r)

    for n in (0, 1, 2, 4):
        l = n + 3
        m = (1 - B(10) / (3 * l * (l + 1) - 8)) / 3
        p = 2 * m * (1 - m)
        K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
        # At the exact resonance neither open label applies. The other orders
        # are decided without any singular-mode assertion.
        try:
            classify(m, p, K, n, max_steps=40)
        except Inconclusive:
            pass
        else:
            raise AssertionError("misclassified a resonance")
        assert classify(m, p, K, n + 1).side == "low"
        if n:
            assert classify(m, p, K, n - 1).side == "high"
    print("PASS homogeneous resonances at orders 0, 1, 2, 4 and neighboring labels")


def boundaries():
    try:
        check_shell((".1", ".16", ".006"), "1e-9", [(0, 0, 0), (0, 0, 2)], (0, 0, 0), 0)
    except ValueError as err:
        assert "face-connected" in str(err)
    else:
        raise AssertionError("disconnected grid")
    cells = set(product(range(3), repeat=3))
    assert len(list(_faces(cells))) == 54
    cells.remove((1, 1, 1))
    assert len(list(_faces(cells))) == 60
    result = check_shell(
        (".1", ".16", ".006"), "1e-9", [(0, 0, 0), (0, 0, 1)], (0, 0, 0), 0
    )
    assert result.faces == 10 and result.initial_sign == -1
    assert result.center_side == "low" and result.boundary_sides == ("low",)
    assert not result.proves_detachment and not result.proves_all_later_orders
    escape = check_shell((".95", "1", ".01"), "1e-5", [(0, 0, 0)], (0, 0, 0), 3)
    assert (
        escape.faces == 6
        and escape.high_only_by_escape
        and not escape.proves_detachment
    )
    print("PASS exterior and cavity faces, 16 enclosed faces with no separation")


if __name__ == "__main__":
    algebra()
    intervals()
    boundaries()
