"""Verify weighted projective setting bounds for ten shared-ray incidence types."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parents[1] / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"
DIGEST = "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095"
# Fractional lower bounds from, respectively, the anchored and triple-only lists.
EXPECTED = {1:(21,21), 2:(17,19), 3:(19,19), 4:(17,17), 5:(13,19),
            6:(14,17), 7:(17,17), 8:(15,17), 13:(13,16), 19:(Fraction(35,3),16)}


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def normal(v, w):
    # Witnesses are real. For general complex rays the Hermitian normal
    # is the complex conjugate of this cross product.
    return (v[1]*w[2]-v[2]*w[1], v[2]*w[0]-v[0]*w[2], v[0]*w[1]-v[1]*w[0])


def word_columns(triples, rays):
    n = len(rays)
    words = list(product(*triples))
    hits = [sum(1<<k for k, word in enumerate(words) if r in word) for r in range(n)]
    zero_hits = {}
    def hit(v):
        if v not in zero_hits:
            mask = 0
            for r, a in enumerate(rays):
                if dot(v, a) == 0:
                    mask |= hits[r]
            zero_hits[v] = mask
        return zero_hits[v]

    forced = {tuple(sorted(p)) for b in triples for p in combinations(b, 2)}
    triple_only = {hits[i] & hits[j] & hits[k] for i, j, k in combinations(range(n), 3)}
    full = triple_only.copy()
    for r, v in enumerate(rays):
        check(any(v), "zero witness vector")
        full.add(hits[r] & hit(v))
    for i, j in combinations(range(n), 2):
        c = normal(rays[i], rays[j])
        check(any(c), "accidental ray coincidence in witness")
        check((dot(rays[i], rays[j]) == 0) == ((i,j) in forced), "extra orthogonality")
        cmask = hit(c)
        for r, a in enumerate(rays):
            d = normal(c, a)
            if not any(d):
                check(tuple(sorted((i,r))) in forced and tuple(sorted((j,r))) in forced,
                      "singular specialization in candidate family")
                continue
            e = normal(c, d)
            check(any(e), "undefined third candidate ray")
            full.add(cmask & hit(d) & hit(e))
    return tuple(words), full, triple_only


def ratio(weight_table, masks):
    weights = [(1<<int(k), v) for k, v in weight_table.items()]
    check(all(0 <= int(k) < 243 and str(int(k)) == k for k in weight_table), "word index")
    check(all(type(v) is int and v > 0 for _, v in weights), "word weight")
    return Fraction(sum(v for _, v in weights),
                    max(sum(v for bit, v in weights if mask & bit) for mask in masks))


def check_construction(triples, rays, label):
    old = set()
    if label == 19:
        check(triples == [[0,1,5],[0,2,6],[1,3,7],[2,4,8],[3,4,9]], "pentagon chart")
        return
    for b in triples:
        check(len(old.intersection(b)) <= 1, "basis-incidence chart has a cycle")
        old.update(b)
    check(old == set(range(len(rays))), "unused ray")


def main():
    raw = CENSUS.read_bytes()
    check(sha256(raw).hexdigest() == DIGEST, "census digest")
    census = {r["ha_idx"]: r for r in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    rows = json.loads((HERE / "certificates.json").read_text())
    check([r["type"] for r in rows] == list(EXPECTED), "wrong type census")
    for row in rows:
        label = row["type"]
        triples = census[label]["tris"]
        rays = list(map(tuple, row["rays"]))
        check(all(len(a) == 3 and all(type(x) is int for x in a) for a in rays), "noninteger ray")
        check_construction(triples, rays, label)
        words, full, triples_only = word_columns(triples, rays)
        check(len(words) == 243, "wrong word count")
        g = ratio(row["geometry_weights"], full)
        t = ratio(row["measure_weights"], triples_only)
        check((g,t) == EXPECTED[label], "incorrect bound")
        print(f"5x8 type {label:2d}: generic geometry at I/3 {g}, generic Schmidt axes {t}")


if __name__ == "__main__":
    main()
