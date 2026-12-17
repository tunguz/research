"""Fixed-level extrema throughout the larger strip of four_capture.md."""

from four_capture import D as F, b, inner as r, jets, sqrt, band


def check():
    # For each Hessian entry, use the absolute Taylor sums, with a
    # factor 1/2 whenever at least one s and one z remain.
    drift = [[F(0)] * 3 for _ in range(3)]
    for f, i, row in jets(4, 36):
        if i == 1:
            assert f == 1 and row == [0, F(-5, 8)]
        if i == 2:
            zz, sz, ss = row
            if f == 0:
                assert F("8.7") < -6 * ss < F("8.75")
                assert F("32.6") < -30 * zz < F("32.65")
                assert 45 * sz**2 < F(".1") ** 2
            else:
                assert f == 2
                assert max(abs(30 * zz), abs(6 * ss)) < F(".386")
                assert 45 * sz**2 < F(".386") ** 2
        if i < 3:
            continue
        for j, a in enumerate(row):
            z = i - j
            x = abs(a) * sqrt(3**j * 15**z)
            for l, c in enumerate((j * (j - 1), j * z, z * (z - 1))):
                mixed = j > 2 - l and z > l
                drift[f][l] += x * c * r ** (i - 2) / (2 if mixed else 1)
    margin = F(".003")
    for f, M, L in [(0, 200001, 38), (1, 2, 37), (2, F(".047"), 38)]:
        tail = 2 * M * ((r + margin) / band.R) ** L / margin**2
        if f == 0:
            assert all(x + tail < F(y) for x, y in zip(drift[0], (".24", ".30", ".45")))
        if f == 1:
            assert max(drift[f][0], drift[f][2]) + drift[f][1] + tail < F(".06")
        if f == 2:
            assert max(drift[f]) + tail < F(".01")
    assert F(".4") * r * F("1.415") < F(".052")
    assert F(".4") * r**2 < F(".0016")

    # Coordinates M,u of the same-slope affine solution.
    m0 = F(5, 16)
    m, M = m0 * (1 - b * F(".0016")), m0 * (1 + b * F(".0016"))
    assert F(".3124") < m < M < F(".3126")
    assert (b * (1 - b)) ** 2 < 3 * F(".034") ** 2
    u = F(".034") * r
    assert u < F(".00211")
    assert m0 * b * F(".052") < F(".0011")
    assert m0 * b * F(".86") < F(".017")
    # Affine logarithm P. Bound P_M with signs, then each Hessian entry.
    assert 1 / m + 2 / (m - u) - 2 / (1 - 2 * m) - 2 / (1 - m + u) < 2
    assert 1 / M + 2 / (M + u) - 2 / (1 - 2 * M) - 2 / (1 - M - u) > -2
    assert (
        1 / m**2 + 2 / (m - u) ** 2 + 4 / (1 - 2 * M) ** 2 + 2 / (1 - M - u) ** 2 < 65
    )
    pss = 2 * F(".017") + 65 * F(".0351") ** 2
    psz = 2 * F(".017") + 65 * F(".0351") * F(".0011")

    # Slope term and log-angular mixed derivative.
    drift = F(".06")
    assert (F("1.1") - drift * r) ** 2 > F(75, 64)
    assert drift * r < F(".017")
    assert F("1.1") * r < F(".069")
    lss = (F("1.1") ** 2 + F(".069") * drift) / 2
    lsz = (F("1.1") * F(".017") + F(".069") * drift) / 2
    level = F(".9997")
    assert 1 - b**2 * 35 * r * r / 2 > level
    tsz = b**2 / level / 2 + (b**2 * 35 * r / level) ** 2
    assert 2 < F("1.415") ** 2
    assert lss + F("1.415") * pss < F(".85")
    assert lsz + F("1.415") * psz + tsz < F(".08")
    print("PASS mixed Hessian and diagonal bounds")

    # Positive multiplier gives the near-horizontal tangent.
    assert F("33.1") < 4 * F("8.3")
    assert 2 * level * 20 / (3 * F("33.1")) > F(".4")
    w = F(".61")
    assert (F("9") * 2 + F(".5")) / (F("32.1") - 1) < w
    assert F(".588") - F(".16") * w - 60 * b * b * w * w > 0

    # Negative multiplier gives the near-vertical tangent.
    k = F(".588") / F("9")
    assert 2 * level * k / (3 * b * b) > 11
    t = F(".062")
    assert F(".08") + k / 2 < t * (F("32.1") * k - 60 * b * b)
    w = F(".32")
    assert (F("33.1") * t + F(".5")) / (F("8.3") - t / 2) < w
    assert F(".85") * w * w + F(".16") * w - 7 * k < 0
    print("PASS slice maxima G* < -11 and slice minima G* > 2/5")


if __name__ == "__main__":
    check()
