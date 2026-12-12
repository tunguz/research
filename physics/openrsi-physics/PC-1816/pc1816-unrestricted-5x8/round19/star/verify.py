"""Exact checks for the type-5 completion for an arbitrary free basis."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
CENSUS = ROOT / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"


def check(condition, label):
    if not condition:
        raise ValueError(label)


def incidence():
    raw = CENSUS.read_bytes()
    check(sha256(raw).hexdigest()=="8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095", "census hash")
    row = next(r for r in json.loads(raw)["shapes"]["5x8"]["hypergraphs"] if r["ha_idx"]==5)
    center, *other = map(set,row["tris"])
    check(row["total"]==219016 and [len(b & center) for b in other]==[1,1,1,0], "type 5")
    check(all(sum(r in b for b in other)==1 for r in center), "one spoke per coordinate")


def rectangle():
    # Polynomial identities of degree <=4 per variable on an interpolation set.
    grid = (F(0),F(1,3),F(1,2),F(3,4),F(1))
    for x,y,z in product(grid,repeat=3):
        V = y*y+z*z
        S = x*x*V+y*y*z*z
        check(4*S-3*V*V == 4*(x*x-y*y)*V+(y*y-z*z)*(y*y+3*z*z), "zero corner")
        check(S-x*x*y*y == z*z*(x*x+y*y), "first corner")
        check(S-x*x*z*z == y*y*(x*x+z*z), "second corner")
        check(V-x*y-x*z == y*(y-x)+z*(z-x), "joint corner")
        if x>=y>=z:
            for a,b in product((0,x*y),(0,x*z)):
                check(3*max(V-a-b,0)**2 <= 4*(S-a*a-b*b), "vertex bound")
    # K_{ii}=0, K_{jj}=K_{kk}=-1; H=-adj K. Tr(K^2)=2+2s.
    for s in grid:
        check((4-(2+2*s))/2 == 1-s, "second elementary symmetric polynomial")
    check(F(1,2)+F(1,3)==F(5,6), "balanced cost")
    check(3*39**2>66**2, "balanced closed Frobenius ball")
    check(3*300**2>498**2, "unbalanced closed Frobenius ball")
    check(2*F(9,7)/4+F(1,3)==F(41,42), "unbalanced simple box")


if __name__ == "__main__":
    incidence()
    rectangle()
    print("Type 5, 219016 skeletons; balanced cost 5/6; exact rectangle inequalities and angle thresholds passed.")
