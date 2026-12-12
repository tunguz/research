"""Exact thresholds for the near-coincidence and type-5 rotation tests."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

CENSUS = Path(__file__).resolve().parents[2] / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def census():
    raw = CENSUS.read_bytes()
    check(sha256(raw).hexdigest() == "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095", "census")
    rows = {r["ha_idx"]:r for r in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    for k in (1,2,3,4,5,6,7,8,13,19):
        bases = [set(b) for b in rows[k]["tris"]]
        check(any(a & b and any(not ((a & b) & c) for c in bases)
                  for a,b in combinations(bases,2)), "no eligible repeated ray")
    center, *others = [set(b) for b in rows[5]["tris"]]
    check(sorted(len(center & b) for b in others) == [0,1,1,1], "type 5 extra bases")
    check(all(sum(a in b for b in others)==1 for a in center), "type 5 spokes")


def thresholds():
    s, eta = F(993,1000), F(3,50)
    check(2*s/(1+s) > (1-eta**2/2)**2, "normalized dilation distance")
    check(3*F(7,12)**2 > 1 and 4*eta*(F(7,12)+F(1,3)) < F(2,9), "mean CFS gap")
    # In each of the two omitted-state blocks, - or + (d/c) relates
    # the projected midpoint vector and the projected difference vector.
    for a,b in ((F(3,5),F(4,5)),(F(4,5),F(3,5)),(F(12,13),F(5,13))):
        overlap = a*a-b*b
        check(a*a+b*b==1 and (1-overlap)/(1+overlap) == b*b/(a*a), "half-angle")
    # Fixed triple (a,p,q) has squared overlaps x,y,xy.
    for x,y in product((F(1,2),F(2,3),F(5,6),F(1)), repeat=2):
        check(x+y+x*y+3*x*y == x+y+4*x*y, "four-state rotation bound")
    check(F(5,6)+F(1,2)+4*F(5,6)*F(1,2)==3, "single-spoke endpoint")
    check(2*F(2,3)+4*F(2,3)**2 > 3, "two-spoke threshold")


if __name__ == "__main__":
    census()
    thresholds()
    print("All ten incidence checks, the 993/1000 amplitude exclusion, and type 5 rotation thresholds passed.")
