"""Exact margins for STRIP_ATTACHMENT.md, not a check of its ODE inputs."""

from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions.")


def exp_lower(x, n):
    return sum(Q(x**i, factorial(i)) for i in range(n + 1))


def main():
    # The angular loss and example. Use pi > 3.141.
    assert Q(10, 3) < Q("1.826") ** 2
    assert Q("3.141") / Q("1.826") - Q(2, 10) - Q(4000, 50000) > Q("1.44")
    assert Q(6, 16**4) < Q("0.0001") and Q("1.44") / 16 == Q(".09")
    assert exp_lower(3, 6) > 16 and 50000 * (220 * 3 + 10 * 3) < 10**15
    print("PASS signed central interval and explicit compact-band example")

    # Passage with U < -100.
    assert Q(".8") * Q("2.35") < Q("1.99") < 6 * (1 - Q("1e-5")) - 4
    assert exp_lower(99, 2) * Q(".8") > 1000
    assert Q(".051") / Q("1.335") < Q(".04")
    assert 2 * Q(".04") + Q("1e-5") < Q(".081")
    assert exp_lower(3, 6) > 14 / Q(".8")
    assert 3 + 3 * Q("1e-5") + 3 * Q(".05") * Q(".081") / Q(".8") < 4
    print("PASS small-angular tail loss at most 4 + log(1/K)/2")

    # Corrected time and slope recovery.
    scaled = Q("1.23e13") * Q("1.5")
    assert exp_lower(32, 40) > scaled
    cost = 1300 + 4 + Q("1.5") * (Q("1.22e13") + 1)
    assert cost + 4 + Q("1.5") * scaled + 32 < Q("4.7e13")
    assert Q("4.7e13") + 1 + 10 + 31 * 3 < 5 * 10**13
    assert Q("1.72") * 10**15 > 6 * 10**13 + 32 + Q(10**15, 500000)
    print("PASS corrected time and two-sided slope margins")


if __name__ == "__main__":
    main()
