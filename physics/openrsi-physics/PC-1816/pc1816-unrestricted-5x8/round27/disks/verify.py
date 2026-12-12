"""Exact arithmetic for the two-disk hull and the common-perpendicular outcome."""
from fractions import Fraction as F


def require(test, message):
    if not test:
        raise ValueError(message)


def widths_allow(x, y, a, b):
    def crossing_at_bound(a, b, x, y):
        d = a-y
        return b*d**3 - x*d*d + y*d - a

    return (a > y and b > x and crossing_at_bound(a, b, x, y) >= 0
            and crossing_at_bound(b, a, y, x) >= 0)


def check_examples():
    x, y, a, b = F(1, 2), F(1, 4), F(13, 2), F(1)
    require(widths_allow(x, y, a, b), "feasible boundary example")
    require(b-x < 1, "flat fifth fails")
    mixture = [(F(2, 3), F(1, 2), 0), (F(1, 3), F(2), 3)]
    require([sum(m*p[k] for m, *p in mixture) for k in (0, 1)] == [1, 1]
            and sum(m for m, _, _ in mixture) == 1, "convex mixture")
    for _, d, h in mixture:
        require(h <= a/d-y and h <= b*d*d-x*d, "rays pass both widths")
    x, y, l = F(2, 3), F(1, 3), F(5, 4)
    require(l*l-1 > 0 and (l*l-1)**2 > x*y, "two-disk product passes")
    require(not widths_allow(x, y, (y*l/x)**2, (x*l/y)**2), "hull excludes")


def check_polynomials():
    # All univariate identities below have degree at most four. The five
    # distinct exact evaluations certify the coefficient identities.
    for z in map(F, range(5)):
        require((1-z)*(16*z**3-1)-2*z*z == (2*z-1)*(1+z+4*z*z-8*z**3),
                "coordinate outcome at the cap switch")
    require(F(5, 12) < F(4, 9) and F(16, 27) < 1, "coordinate endpoint signs")

    # Second derivative numerator of N/D, expressed over D^3. Treat y
    # as the differentiation variable; check a product grid spanning
    # the degree (at most four in each coordinate).
    for x in range(5):
        for y in range(5):
            n, dn = x*y, x
            for den, dd, d2d, expected in (
                (4*x*x-y, -1, 0, 8*x**3),
                (4*y*y-x, 8*y, 8, 8*x*y*(4*y*y+3*x)),
            ):
                require(-n*d2d*den-2*(dn*den-n*dd)*dd == expected,
                        "convex upper bound")

    # Exchanging anchors takes d to 1/d and switches the crossing
    # polynomial sign after multiplication by d^3.
    for d in map(F, (1, 2, 3, 4)):
        for a, b, x, y in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)):
            p = b*d**3-x*d*d+y*d-a
            require(d**3*(a/d**3-y/d**2+x/d-b) == -p, "reciprocal crossing")


def check_coherent_bounds():
    from coherent import chord, cauchy

    q = F(2, 5)
    e = F(1, 3)
    require(cauchy(q,q,q,q,e,e,1,1,1), "coherent symmetric two-disk bound")
    x, y, e = F(11,20), F(1,2), F(1,5)
    args = (x,x,y,y,e,e,F(208,125),F(47,50))
    require(chord(*args,F(2371,4096),F(1269,2048)), "asymmetric two-split certificate")
    require(not chord(*args,F(1,30)), "reject a nonpositive split denominator")
    # For each branch multiply the chord slope by the distance to the zero-height
    # endpoint. The result is the split height. All terms after this denominator
    # clearing have separate degree at most two in the variables below.
    for z in map(F, range(3)):
        for k in range(3):
            for p in range(3):
                for e in range(3):
                    den = z+e*e*(1-z)+2*e*p
                    lhs = (1-z)*(k-e*e-2*e*p-(k+1-e*e)*z)
                    rhs = k*(1-z)**2-(1-z)*den
                    require(lhs == rhs, "upper-branch chord slope")
    print("PASS coherent weighted bound and two-split affine-height certificate.")


if __name__ == "__main__":
    check_examples()
    check_polynomials()
    check_coherent_bounds()
    print("PASS two-disk convex hull, boundary POVM, strict product comparison, and coordinate endpoints.")
