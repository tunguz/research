"""End-to-end regression checks for the rational angular classifier."""

from fractions import Fraction as Q
from math import factorial
from angular_orders import (
    LIMIT,
    ONE_LOW,
    ONE_HIGH,
    THREE_LOW,
    THREE_HIGH,
    THREE_CEILING,
    FIVE_LOW,
    FIVE_HIGH,
    adjacent,
    b,
    describe,
    fiber,
    last_covered,
    seed,
    maximum_table,
    cap_width,
)
from odd_maximum import enclose

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

assert adjacent(seed(0) / 2) == -1
assert describe(LIMIT) == ["No non-affine orders."]
assert describe(1) == describe(LIMIT)
assert "both signs" in fiber(Q(1, 1000), 198)
for n in [*range(401), 1001, 10**18, 10**18 + 1]:
    k = seed(n)
    assert k < seed(n + 1) < LIMIT and adjacent(k) == n
    assert adjacent((k + seed(n + 1)) / 2) == n
    assert fiber(k, n + 1) != "empty"
    if n:
        assert fiber(k, n - 1) == "empty"
    if n % 2 == 0:
        assert fiber(k, n) == "empty"
    else:
        assert fiber(k, n) == "one negative open arc"
        assert (
            fiber(
                k
                * (
                    1
                    + Q(
                        {1: 80, 3: 102, 5: 117, 7: 129, 9: 137}.get(
                            n, 140 if n < 197 else 160
                        ),
                        (n + 3) ** 9,
                    )
                ),
                n,
            )
            == "one negative circle"
        )
        assert fiber(k * (1 + Q(226, (n + 3) ** 9)), n) == "empty"
    if n == 0:
        width = Q(1, 160)
    elif n == 1:
        width = 3 * b(1) ** 2 / 500
    elif n == 2:
        width = b(n) ** 2 / 80
    elif n == 3:
        width = Q(11, 696200)
        assert width == 11 * b(n) ** 2 / 5000
    elif n in (5, 8, 10, 12):
        width = b(n) ** 2 / 10**5
        assert fiber(k * (1 - width / 2), n - 1) == "empty"
    elif n in (4, 6):
        width = b(n) ** 2 * (Q(".001") if n == 4 else Q(".0004"))
        endpoint = k * (1 - width)
        expected = {
            4: Q(92927637, 2147483648),
            6: Q(94666882682444688, 2168255086725156025),
        }
        assert endpoint == expected[n]
        assert fiber(endpoint, n - 1) == "empty"
        assert fiber(endpoint, n) == "one open arc of each sign"
        assert "unresolved" in fiber(endpoint - Q(1, 10**50), n)
    else:
        width = b(n) ** 2 / 10**5
    assert cap_width(n) == width >= b(n) ** 2 / 10**5
    assert fiber(k * (1 - width / 2), n) == "one open arc of each sign"
    assert "unresolved" in fiber(k * (1 - 2 * width), n)
    if n and n % 2 == 0:
        thin = Q(1, 10**44 * ((n + 3) ** 2 * (n + 4)) ** 2)
        assert fiber(k * (1 - thin / 2), n - 1) == "empty"
# Adaptive comparison reaches both sides of each lower angular boundary.
for n in (3, 5, *range(7, 201), 10**18):
    w = cap_width(n)
    # Consecutive Taylor sums straddle the true lower cutoff.
    above = sum((-w) ** j / factorial(j) for j in range(9))
    below = above - w**9 / factorial(9)
    assert fiber(seed(n) * above, n) == "one open arc of each sign"
    assert "unresolved" in fiber(seed(n) * below, n)
    assert last_covered(seed(n) * above) == n
    assert last_covered(seed(n) * below) == n - 1
print("PASS uniform angular width, order-three extension and two-sided cutoff tests")
# Widths of the larger chart can span consecutive resonances.
for n in (1_599_997, 10**18 - 1):
    assert fiber(seed(n), n + 1) == "one open arc of each sign"
assert last_covered(seed(0) / 2) == -1
assert last_covered(Q(650133, 23529800)) == 0
assert describe(Q(650133, 23529800), orders=(0,)) == describe(Q(650133, 23529800))
assert last_covered(seed(1_499_997)) == 1_499_997
assert last_covered(seed(1_499_998)) == 1_499_999
assert "Order 1499999 — one open arc of each sign." in describe(seed(1_499_998))
for n in (3_500_000, 10**18):
    k = seed(n)
    end = last_covered(k)
    assert end >= n + (n + 3) // 1600000
    assert fiber(k, end) == "one open arc of each sign"
    assert "unresolved" in fiber(k, end + 1)
    assert f"Orders {n + 1} through {end} — one open arc of each sign." in describe(k)
print("PASS first neighboring overlap and complete ranges of certified two-arc counts")
for n, (a, bnd) in maximum_table().items():
    assert bnd - a < Q(1, 10**27)
    assert fiber(a, n) == "one negative circle" and fiber(bnd, n) == "empty"
    assert "unresolved at this precision" in fiber((a + bnd) / 2, n)
a, bnd = maximum_table()[13]
assert fiber((9 * a + bnd) / 10, 13, 17) == "one negative circle"
assert fiber((a + 9 * bnd) / 10, 13, 17) == "empty"
assert fiber(seed(13), 13) == "one negative open arc"
assert fiber(seed(11), 11) == "one negative open arc"
assert fiber(seed(9), 9) == "one negative open arc"
assert fiber(seed(7), 7) == "one negative open arc"
assert fiber(seed(5), 5) == "one negative open arc"
a, bnd = maximum_table()[5]
assert seed(5) < FIVE_LOW < a < bnd < FIVE_HIGH < seed(6)
assert fiber(FIVE_LOW, 5) == "one negative circle"
assert fiber(FIVE_HIGH, 5) == "empty"
assert fiber(seed(3) * (1 - b(3) ** 2 / 20000), 3) == "one open arc of each sign"
a, bnd = maximum_table()[3]
assert seed(3) < THREE_LOW < a < bnd < THREE_HIGH < THREE_CEILING < seed(4)
assert fiber(THREE_LOW, 3) == "one negative circle"
assert fiber(THREE_HIGH, 3) == "empty"
assert fiber(seed(3), 3) == "one negative open arc"
assert fiber(THREE_CEILING, 3) == "empty"
assert adjacent(THREE_CEILING) == 3
assert describe(THREE_CEILING) == [
    "Every order from 4 occurs with both signs.",
    "All orders below 3 are absent.",
    "Order 3 — empty.",
]
assert fiber(seed(5) * (1 - b(5) ** 2 / 200000), 5) == "one open arc of each sign"
assert "attached disk" not in fiber(seed(5), 3)
assert fiber(seed(6) - Q(1, 10**60), 5) == "empty"
print("PASS global order-three and order-five maxima and shooting brackets")
for n in (1, 3, 5, 7, 9, 11, 13, 25, 45, 195):
    lo, hi = enclose(n, {1: 2, 3: 12, 5: 9, 7: 6, 9: 5}.get(n, 4))
    assert (
        {1: 80, 3: 102, 5: 117, 7: 129, 9: 137}.get(n, 140)
        < lo * (n + 3) ** 9
        < hi * (n + 3) ** 9
        < 200
    )
for n in (-1, 0, 2):
    try:
        enclose(n, 3)
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid odd order accepted")
print("PASS 98 strict odd maximum brackets and all upper intervals")
cut0 = seed(0) * Q(159, 160)
assert cut0 == Q(519453, 18823840)
assert last_covered(cut0) == 0
assert last_covered(cut0 - Q(1, 10**50)) == -1
assert fiber(Q(650133, 23529800), 0) == "one open arc of each sign"
assert fiber(Q(6533637, 235298000), 0) == "one open arc of each sign"
assert "unresolved" in fiber(cut0 - Q(1, 10**50), 0)
assert fiber(cut0, 0) == "one open arc of each sign"
assert fiber(seed(0), 0) == "empty"
cut2 = seed(2) * (1 - b(2) ** 2 / 80)
assert cut2 == Q(332173981728, 7984925229121)
assert last_covered(cut2) == 2
assert last_covered(cut2 - Q(1, 10**50)) == 1
assert fiber(Q(332211039552, 7984925229121), 2) == "one open arc of each sign"
assert "unresolved" in fiber(cut2 - Q(1, 10**50), 2)
assert fiber(cut2, 2) == "one open arc of each sign"
assert ONE_HIGH < cut2 and fiber(cut2, 1) == "empty"
assert fiber(seed(2), 2) == "empty"
print("PASS enlarged rational cutoffs at orders 0, 1, 2, 4 and 6")
cut = seed(1) * (1 - 3 * b(1) ** 2 / 500)
a, bnd = maximum_table()[1]
assert cut == Q(5021146473, 130516915360)
assert fiber(Q(".038475"), 1) == "one open arc of each sign"
assert seed(0) < cut < seed(1) < ONE_LOW < a < bnd < ONE_HIGH < seed(2)
assert "unresolved" in fiber(cut - Q(1, 10**40), 1)
assert fiber(cut, 1) == "one open arc of each sign"
assert fiber(seed(1), 1) == "one negative open arc"
assert fiber(Q(".03849"), 1) == fiber(ONE_LOW, 1) == "one negative circle"
assert fiber(ONE_HIGH, 1) == fiber(seed(2) - Q(1, 10**14), 1) == "empty"
assert fiber((9 * a + bnd) / 10, 1, 70) == "one negative circle"
assert fiber((a + 9 * bnd) / 10, 1, 70) == "empty"
print("PASS global order-one maximum, rational cutoff and degree-70 refinement")
assert "negative circle" in fiber(Q(".0427656"), 3)
assert fiber(Q(".04"), 1) == "empty"
assert fiber(seed(10) - Q(1, 10**12), 9) == "empty"
print("PASS seed boundaries, narrow bands, huge orders and order selection")

# Two inputs straddling the odd maximum. Rational coarse bounds alone
# cannot decide either, while the polynomial recurrence can.
inside = Q(".0438957464675725351167")
outside = Q(".0438957464675725351170")
assert "unresolved" in fiber(inside, 197)
assert "unresolved" in fiber(outside, 197)
assert fiber(inside, 197, 5) == "one negative circle"
assert fiber(outside, 197, 5) == "empty"
lo, hi = enclose(197, 3)
lo2, hi2 = enclose(197, 5)
assert 0 < lo < lo2 < hi2 < hi
print("PASS independent order-197 queries and nested degree 3, 5 enclosures")
