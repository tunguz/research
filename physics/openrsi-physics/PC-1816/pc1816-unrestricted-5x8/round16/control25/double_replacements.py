"""Check all five-basis Alice sets retaining exactly three original Cabello settings."""
import json
from collections import Counter
from itertools import combinations
from math import comb
from verify import HERE, CoverSearch, Geometry, read_control, require, stabilizer_actions


def census(g, search, alice):
    fixed = set(g.basis_id[b] for b in alice)
    fresh = sorted(set(range(len(g.bases))) - fixed)
    actions = stabilizer_actions(g, alice)
    seen_fixed = set()
    totals = Counter()
    classes = []
    for triple in combinations(sorted(fixed), 3):
        if triple in seen_fixed:
            continue
        orbit = {tuple(sorted(p[i] for i in triple)) for p in actions}
        require(triple in orbit and not orbit.intersection(seen_fixed), "overlap of triple orbits")
        seen_fixed.update(orbit)
        group = [p for p in actions if tuple(sorted(p[i] for i in triple)) == triple]
        seen = bytearray(len(g.bases) ** 2)
        cases = Counter()
        representatives = 0
        for position, i in enumerate(fresh):
            by_ray = None
            for j in fresh[position+1:]:
                if seen[len(g.bases)*i+j]:
                    continue
                pairs = {tuple(sorted((p[i],p[j]))) for p in group}
                require((i,j) in pairs, "orbit missing identity")
                for x,y in pairs:
                    key = len(g.bases)*x+y
                    require(x<y and x not in fixed and y not in fixed and not seen[key], "bad pair orbit")
                    seen[key] = 1
                if by_ray is None:
                    by_ray = search.extension_words([g.bases[k] for k in (*triple,i)])
                a,b,c = g.bases[j]
                status,_,_ = search.decide(by_ray[a]+by_ray[b]+by_ray[c],8)
                require(status != "cover", f"eight-setting cover at {triple}, {i}, {j}")
                representatives += 1
                cases[status] += len(pairs)
        require(sum(seen)==sum(cases.values())==comb(len(fresh),2), "missing pair")
        for status,n in cases.items():
            totals[status] += len(orbit)*n
        classes.append(dict(triple=triple,orbit=len(orbit),stabilizer=len(group),
                            representatives=representatives,cases=dict(cases)))
    require(len(seen_fixed)==comb(5,3), "missing retained triple")
    return dict(classes=classes,totals=dict(totals))


if __name__ == "__main__":
    g = Geometry()
    alice,_ = read_control(g)
    receipt = json.dumps(census(g,CoverSearch(g),alice),indent=2)
    print(receipt)
    require(json.loads(receipt)==json.loads((HERE/"double_replacements.json").read_text()),"receipt mismatch")
