"""Exact checks of the Stage 3 proof's imported endpoints and scalar margins.

This checks the numerical joins only. It neither certifies the input theorems
nor assigns a numerical size to the graph neighborhood.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path

REVIEW = Path(__file__).resolve().parents[2] / "review"


def require(ok, name):
    if not ok:
        raise ValueError(name)


def read(path, digest):
    data = (REVIEW / path).read_bytes()
    require(sha256(data).hexdigest() == digest, path)
    return json.loads(data)


def pair(seq):
    a, b = map(Q, seq)
    require(a <= b, "reversed endpoints")
    return a, b


def contains(outer, inner):
    a, b = pair(outer)
    c, d = pair(inner)
    return a <= c <= d <= b


def margins(width, low, high, rate_lo, rate_hi):
    # Ratios after division by d. All quadratic Taylor charges divided
    # by d increase linearly with d, so only the largest width is needed.
    require(0 < width <= Q("1e-50") and 0 < low <= high, "collar")
    d_ratio = Q(2, 3) / low
    require(4*d_ratio*width < Q("1e-12"), "domain")
    fee = 8689 * (4*d_ratio)**2 * width / 2
    require(fee < Q(".001"), "radial Taylor remainder")
    require(Q(2, 3) + fee < Q(".667"), "unit input")
    require(rate_lo/2 - fee > Q("1.43"), "reserved output")
    require(Q(13, 16)/Q(".99") < 1, "pre-cut ray")
    require(Q(".99")*rate_lo*Q(11, 16) > Q("1.95"), "minimum reach")
    require(Q("1.01")*rate_hi*Q(13, 16) < 4, "maximum reach")
    require(Q("1.95")*Q(2, 3)-fee-Q(".05") > Q("1.249") >
            Q("1.051") > 1+(1+width)/20, "slope-adjusted output")


def check(axis, spectral, phase):
    for key in ("nu", "T", "phi"):
        require(contains(spectral[key], axis[key]) and contains(axis[key], phase[key]), key)
    require(contains(("4.421987477816175938007570", "4.421987477816175938007571"),
                     spectral["phi"]), "printed phase")
    require(contains(spectral["q0"], axis["q0"]) and
            0 < Q(spectral["q0"][0]) <= Q(spectral["q0"][1]) < Q(".676"), "weight")
    rho0, rho1 = pair(axis["rho"])
    require(0 < rho0 <= rho1 < Q(".348"), "dilation")
    require(contains(spectral["gauge"], (1/rho1, 1/rho0)), "gauge join")
    require(Q("2.87") < Q(spectral["gauge"][0]) <=
            Q(spectral["gauge"][1]) < Q("2.88"), "gauge")
    require(all(Q(axis["windows"][k]) > 0 for k in
                ("departure", "interior", "arrival", "before", "after", "clock")),
            "reference windows")
    j, c = axis["jets"], axis["collar"]
    require(pair(j["f1"])[0] > Q("160.54") and pair(j["a0"])[0] > Q("37.45")
            and pair(j["det"])[0] > Q("12027.68"), "section jets")
    jl, ju = Q("3.037863"), Q("3.037864")
    require(jl < pair(j["J0"])[0] <= pair(j["J0"])[1] < ju and
            0 < Q(c["Jx_upper"]) < 8689 and Q(c["J_lower"]) > 0 and
            Q(c["growth_upper"]) < 4, "reference collar")
    margins(Q("1e-50"), jl, ju, Q("2.87"), Q("2.88"))
    dom = spectral["dominant"]
    require(spectral["cut"] == "true rising turn" and spectral["circle"]["exterior_rank"] == 3
            and pair(dom["mu"])[0] > 100, "anchored count and multiplier")
    left, tangent = Q("60.40"), Q("1.85e-17")
    require(0 < Q(dom["left"]) < left and 0 < Q(dom["tangent"]) < tangent
            and left*tangent < Q("1.12e-15"), "transverse direction")
    beta, alpha = Q(".925"), Q(".95")
    require(Q(".9") < beta < alpha < 1 and 1/(alpha-beta) == 40
            and 1/(1-alpha) == 20, "sequence inverse")
    require(max(Q(1, 2), Q(1, 2)**2 + Q(1, 8)) == Q(1, 2), "label recursion")


def main():
    axis = read("retention-independent/axis.json",
                "db903ab581274258511eee2f4c854221a369ddbeb1d70cf9998f8582e64bf4e5")
    spec = read("spectral-independent/certificate.json",
                "ae2e9996562fb643a861caa2a0a24a75347f3c5d1fa59bbf86a5be6f252805d1")
    trial = read("trial-independent/certificate.json", spec["evidence"]["trial/certificate.json"])
    phase = read("trial-independent/phase.json", trial["sha256"]["phase.json"])
    check(axis, spec, phase)
    print("PASS_GIVEN_INPUTS  phase, jets, spectral joins, collar, overlap and sequence margins")


if __name__ == "__main__":
    main()
