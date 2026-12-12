"""Exact constants and identities for the companion-pair angle and all-state merging tests."""
import json
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import isqrt
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
CENSUS = ROOT / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"


def check(ok, why):
    if not ok:
        raise ValueError(why)


def check_census():
    raw = CENSUS.read_bytes()
    check(sha256(raw).hexdigest() == "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095",
          "incidence archive")
    row, = [r for r in json.loads(raw)["shapes"]["5x8"]["hypergraphs"] if r["ha_idx"] == 3]
    bases = [set(b) for b in row["tris"]]
    check(row["total"] == 514182 and len(bases) == 5, "type or multiplicity")
    for i, j, k, l in [(0, 1, 2, 3), (2, 3, 0, 1)]:
        u, = bases[i] & bases[j]
        v, = bases[k] & bases[l]
        check(u != v, "distinct anchors")
        for a, b, x in product(bases[k] - {v}, bases[l] - {v}, bases[4]):
            check(all({u, a, b, x} & basis for basis in bases), "missing four-ray word")


def check_rotation():
    # W=sI+tJ, J*=-J, J^2=-I.  The squared modulus of <z,Wz>
    # is s^2 ||z||^4+t^2 |<z,Jz>|^2.  Test the normalized-qubit
    # formulas as polynomial identities on an unisolvent rational grid.
    # W maps a matched orthonormal pair to the new pair up to phases;
    # a diagonal unitary makes J the real 90-degree rotation.
    vals = range(-2, 3)
    for a, b, c, d in product(vals, repeat=4):
        aa, bb = a*a + b*b, c*c + d*d
        re, im = a*c + b*d, a*d - b*c
        for s, t in product(range(3), repeat=2):
            # Sum conj(z_j) (Wz)_j; its two contributions have the
            # corresponding input/output amplitude products as moduli.
            r0, i0 = s*aa-t*re, -t*im
            r1, i1 = s*bb+t*re, -t*im
            check((r0+r1)**2+(i0+i1)**2 == s*s*(aa+bb)**2+4*t*t*im*im,
                  "qubit fidelity identity")
            check(r0*r0+i0*i0 == aa*(s*s*aa+t*t*bb-2*s*t*re), "outcome 0")
            check(r1*r1+i1*i1 == bb*(s*s*bb+t*t*aa+2*s*t*re), "outcome 1")
    for p, c in product([Q(i, 4) for i in range(5)], repeat=2):
        check(2*(1-p)+2*c+3*c*(1-p)-6 == (5-3*p)*c-4-2*p,
              "summed word inequality")
    p = Q(1, 8)
    check((4+2*p)/(5-3*p) == Q(34, 37), "uniform threshold")
    check(Q(4,5) < Q(34,37) and 2*5 + 3*4 == 22, "monotonicity")


def sqrt_lower(x):
    scale = 10**8
    return Q(isqrt(x.numerator*scale*scale//x.denominator), scale)


def check_free_outcome():
    # For each p-band, a row A >= B has A+B >= 2/3. Compute a lower
    # bound on A and upper bound on B, then on both projected amplitudes.
    f = Q(12,20000)
    edges = [Q(1,8), Q(2,15), Q(3,20), Q(1,6), (1+3*f)/5]
    for lo, hi in zip(edges, edges[1:]):
        product_max = (Q(1,3)-lo+f)**2/(4*lo)
        d = sqrt_lower(Q(4,9)-4*product_max)
        a = (Q(2,3)+d)/2
        b = product_max/a
        check(a > Q(698,1000)**2, "large coordinate")
        check((1-hi)*(1-b) > Q(843,1000)**2, "projected norm product")
        # (sqrt(a)-sqrt(hi B))/sqrt(1-B) decreases for B <= hi/a.
        check(b < hi/a, "direction of projection bound")
        numer = sqrt_lower(a)-sqrt_lower(hi*b)-Q(1,10**8)
        check(numer > 0 and numer*numer > Q(16,25)**2*(1-lo)*(1-b), "angular range")
    check((1-Q(16,25))/(1+Q(16,25)) < Q(47,100)**2, "half-angle chart")
    f = Q(12,240)
    check((1+3*f)/5 < Q(1,2), "Fourier CFS range")
    check(Q(1,9)*(1-Q(1,9)) > Q(3,10)**2, "Fourier maximum coordinate")
    p0, a0, b0 = Q(1,9), Q(13,30), Q(1,3)
    gap = 1+f-p0-a0-b0
    check(gap > 0 and 4*p0*a0*b0 > gap*gap, "Fourier high-p contradiction")
    check(p0/(1-p0) == Q(1,8) < Q(36,100)**2 and Q(24,240)==Q(1,10), "Fourier chart")
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"qubit-boxes")
        src = Path(__file__).with_name("qubit_boxes.cpp")
        subprocess.run([os.environ.get("CXX", "c++"), "-O2", "-std=c++17", str(src), "-o", exe], check=True)
        subprocess.run([exe], check=True)


def check_merging():
    # Linear, quadratic, and cubic error sums after summing 27 words.
    # Each row is (coefficient of 1, coefficient of purity,
    # coefficient of sqrt(purity)), for the six signed monomials of CFS.
    linear_rows = [(9, 0, 0)] + [(0, 3, 6)]*3 + [(0, 9, 0)]*2
    quadratic_rows = [(27, 0, 0)] + [(9, 0, 18)]*3 + [(0, 0, 27)]*2
    check(tuple(map(sum, zip(*linear_rows))) == (9, 27, 18), "linear error")
    check(tuple(map(sum, zip(*quadratic_rows))) == (54, 0, 108), "quadratic error")
    e = Q(1, 133)
    # sqrt(t) <= t+1/4.  The resulting lower margin is a polynomial
    # in b=t-1/3 with coefficients in increasing degree.
    t = Q(1, 3)
    coeff = (3*t+2*t*t-1 - e*(Q(27,2)+45*t) - e*e*(81+108*t) - 162*e**3,
             3+4*t-45*e-108*e*e, Q(2))
    check(all(x > 0 for x in coeff), "all-state margin")
    check(2*Q(1,266) == e, "projection budget")
    return coeff[0]


if __name__ == "__main__":
    check_census()
    check_rotation()
    check_free_outcome()
    margin = check_merging()
    print("Type 3: (5-3p)c <= 4+2p on both companion pairs; c < 34/37, and c <= 4/5 at p=0.")
    print(f"Three matched complete bases within 1/266 exclude every state; summed cubic margin >= {margin}.")
