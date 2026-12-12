"""Check the four-ray cap threshold and incidence reductions at both endpoints."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
REMAINING = (1,2,3,4,5,6,7,8,13,19)
SOURCES = {
    "round5/rigidity4/verify_universal_4state.py":
        "a9841acdcc8489bd186e3bd9308d02520c202db07ac66ebacb2aea3dd5876e22",
    "round7/t5_step6/verify_universal_section1.py":
        "3476fe92756c4b01d1ffa77bdf8c22781fd7cbf5dc16be4fe0e90f9c118fec83",
    "round12/shared_ray_exclusions/aa_sharing_census_r11.json":
        "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095",
}


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def main():
    if not __debug__:
        raise ValueError("Replaying the Round 5 verifier requires assertions.")
    for name,digest in SOURCES.items():
        check(sha256((ROOT/name).read_bytes()).hexdigest()==digest, f"dependency digest: {name}")
    star = runpy.run_path(str(ROOT/"round5/rigidity4/verify_universal_4state.py"))
    check(all(c>0 for c in star["verify_shared_ray_theorems"]()["s1_t"].values()), "star margin")
    t5 = runpy.run_path(str(ROOT/"round7/t5_step6/verify_universal_section1.py"))
    row = t5["verify_t5_all_steps"]()["by_k"]["5"]
    radius = F(row["g3_inf_frac"])
    check(radius==F(2,327) and 1-2*radius**2==F(106921,106929), "cap and bisector thresholds")
    for c in (F(0), F(1,3), F(3,5), F(1)):
        check(1-(1+c)**2/(2+2*c)==(1-c)/2, "bisector projector distance")
    census=json.loads((ROOT/"round12/shared_ray_exclusions/aa_sharing_census_r11.json").read_text())
    rows={r["ha_idx"]:r for r in census["shapes"]["5x8"]["hypergraphs"]}
    matched={}
    for idx in REMAINING:
        bases=list(map(set,rows[idx]["tris"]))
        check(len(bases)==5 and all(len(b)==3 for b in bases), "five projective settings")
        occurs={r:{i for i,b in enumerate(bases) if r in b} for r in set.union(*bases)}
        pairs=[(u,v) for u,v in combinations(sorted(occurs),2)
               if len(occurs[u])==len(occurs[v])==2 and occurs[u].isdisjoint(occurs[v])]
        if pairs:
            matched[idx]=pairs
    check(matched=={3:[(0,1)],6:[(1,2)],7:[(0,2),(1,2)],13:[(0,3),(1,2),(2,3)],
                    19:[(0,3),(0,4),(1,2),(1,4),(2,3)]}, "matched-ray census")
    bases=list(map(set,rows[6]["tris"]))
    s,u,v=0,1,2
    check(s in bases[0]&bases[1] and u in bases[0]&bases[2] and v in bases[1]&bases[3],
          "path incidence")
    check({s,u}<=bases[0] and {s,v}<=bases[1] and rows[6]["total"]==1511788, "star on merger")
    print(f"Cap radius {radius}; near-parallel threshold {(1-2*radius**2)} squared.")
    print(f"Matched double rays: {matched}. Type 6 orthogonal endpoint reduces to Round 5 S1.")


if __name__=="__main__":
    main()
