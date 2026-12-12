"""Check nine entire projective strata from their internal orthogonality graphs."""
from hashlib import sha256
from itertools import combinations, permutations, product
import json

from verify import CENSUS, DIGEST, HERE, check, dot, normal, ratio


def block_patterns():
    # Row i records which slots in the fixed Bob basis are orthogonal to Alice i.
    yield (0, 0, 0)
    for i, j in product(range(3), repeat=2):
        p = [0]*3
        p[i] = 1<<j
        yield tuple(p)
        p = [1<<j]*3
        p[i] = 7 ^ (1<<j)
        yield tuple(p)
    yield from permutations((3,5,6))


def column_bounds(bases, adjacent):
    n = len(adjacent)
    words = list(product(*bases))
    hit = [sum(1<<k for k,w in enumerate(words) if i in w) for i in range(n)]
    cols = set()
    patterns = tuple(block_patterns())
    def compatible(a, s, b, t):
        orth = bool(adjacent[a]>>b & 1)
        if s in (3,5,6):
            if s == t or bool(t & (7^s)) != orth:
                return False
        if t in (3,5,6) and bool(s & (7^t)) != orth:
            return False
        return not (orth and s in (1,2,4) and t in (1,2,4) and s != t)

    def finish(assigned):
        kill = (1<<len(words))-1
        for j in range(3):
            neighbours = sum(1<<a for a,s in assigned.items() if s & (1<<j))
            if not neighbours:
                return
            # Two distinct common neighbours of a and Bob j identify a with j.
            for a, adj in enumerate(adjacent):
                common = neighbours & adj
                if common & (common-1) and assigned[a] != (7^(1<<j)):
                    return
            hit_j = 0
            for a in range(n):
                if neighbours>>a & 1:
                    hit_j |= hit[a]
            kill &= hit_j
        cols.add(kill)

    def visit(x, assigned):
        if x == len(bases):
            finish(assigned)
            return
        for masks in patterns:
            new = {}
            for a,s in zip(bases[x],masks):
                if a in assigned:
                    if assigned[a] != s:
                        break
                elif all(compatible(a,s,b,t) for b,t in assigned.items()):
                    new[a] = s
                else:
                    break
            else:
                # Pairs within this new basis already obey the selected joint pattern.
                visit(x+1, {**assigned, **new})
    visit(0,{})
    return cols


def main():
    data = CENSUS.read_bytes()
    check(sha256(data).hexdigest()==DIGEST, "census digest")
    rows = json.loads((HERE/"strata.json").read_text())
    census = {r["ha_idx"]:r["tris"] for r in json.loads(data)["shapes"]["5x8"]["hypergraphs"]}
    check([r["type"] for r in rows] == [6]+[7]*8, "stratum labels")
    checked = {}
    for row in rows:
        label = row["type"]
        bases = census[label]
        rays = row["rays"]
        graph = tuple(row["neighbours"])
        n = len(rays)
        check(set(sum(bases,[])) == set(range(n)), "ray labels")
        check(all(any(normal(a,b)) for a,b in combinations(rays,2)), "coincident rays")
        check(all(dot(rays[a],rays[b])==0 for t in bases for a,b in combinations(t,2)),
              "incorrect bases")
        check(tuple(sum(1<<j for j,w in enumerate(rays) if dot(v,w)==0) for v in rays)==graph,
              "wrong stratum witness")
        # Reconstruct the automorphisms of the five ordered triples as an incidence family.
        profiles = {}
        for v in range(n):
            profile = tuple(x for x,b in enumerate(bases) if v in b)
            profiles.setdefault(profile,[]).append(v)
        orbit = set()
        for p in permutations(range(5)):
            target = [profiles.get(tuple(sorted(p[x] for x in k)),[]) for k in profiles]
            if any(len(left)!=len(right) for left,right in zip(profiles.values(),target)):
                continue
            for images in product(*(permutations(t) for t in target)):
                f = {a:b for orig,dest in zip(profiles.values(),images) for a,b in zip(orig,dest)}
                image = [0]*n
                for i in range(n):
                    image[f[i]] = sum(1<<f[j] for j in range(n) if graph[i]>>j & 1)
                orbit.add(tuple(image))
        key = (label,min(orbit))
        check(key not in checked, "duplicate stratum under relabelling")
        bound = ratio(row["weights"],column_bounds(bases,graph))
        check(bound>8, "insufficient bound")
        checked[key] = bound
        print(f"5x8 type {label}, graph {graph}: {bound} > 8")
    check(len(checked)==9, "stratum census")


if __name__ == "__main__":
    main()
