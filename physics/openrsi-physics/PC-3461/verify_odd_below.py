"""Additional rational comparisons for ODD_BELOW.md."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


n = Q(200)
b = Q(10, 3) / n**2
R = Q(1, 10**12)
epsilon = b * b * R
m = (1 - b) / 3
assert (1 - epsilon) * 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) > Q(".043895589")
assert 5 / ((b + 2) * (2 * b + 1)) > Q("2.49")
assert 1 - 1 / (3 * Q("2.49")) > Q(".86")
assert 6 < 3 * Q("2.49")
assert (1 + epsilon / 2) * (1 + b * R / (3 * Q("2.49"))) < Q("1.001")
assert Q("1.001") * Q("2.5") < Q("1.6") ** 2
assert 2 * (2 + 4 * b) / 3 < 5
assert 1 / (1 - b) + R < Q("1.001") ** 2
assert 3 * Q("1.59") + Q("2.75") + Q("3.75") * b * Q("1.001") < 8
print("PASS shifted mean and flux bounds")
log = Q("6.4")
assert b**2 * 2 * log < Q(".0003") ** 2
assert R + b**2 * 2 * log < Q(".0001")
sigma = Q(".155")
assert (1 - b) * (Q(".76") * sigma**2 - R - Q("1.73") * Q(".0003") * sigma) > Q(".018")
assert Q("1.73") ** 2 < 4 * Q(".75")
assert (1 - Q("1.08") * sigma) / Q("1.0001") > Q(".83")
assert Q(".90") - (1 + Q(35, 6) / n**2) / 100 > Q(".889")
assert Q("4.55") * Q("1.74") / Q(".889") < 10
print("PASS projected comparison for both parities")
sigma = Q(".000018")
assert 100 * R < sigma**2 and 100 / n**5 < sigma**2
assert Q("1.6") * sigma < Q(".000029")
assert (
    Q("7.7") ** 2 * b + 8 * Q("7.7") / Q(".99995") * (2 * Q("7.7") * b + 1950 * sigma)
    < 3
)
assert (n + 1) + Q(".004") < Q("1.01") * n
assert Q(".56") / Q(".495") < Q("1.15")
assert (57 * sigma * Q("1.15") / n) ** 2 * log**3 < Q(".001") ** 2
print("PASS phase norms and lower-order exclusion on the smaller interval")
