"""Generate the three support problems and replay their exact word-weight bounds."""
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parents[1] / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"
CENSUS_HASH = "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095"
PRIME = 1009
IMAG = next(i for i in range(PRIME) if (i*i + 1) % PRIME == 0)
SEEDS = (45791, 1364, 2037)
TOTAL_CAP = {1:(162,15), 2:(504,54), 3:(114,12)}


def times(a, b):
    x, y = a
    u, v = b
    return x*u-y*v, x*v+y*u


def normal(a, b):
    # Conjugate cross product over the Gaussian integers, removing a real scale.
    out = []
    for j, k in ((1,2),(2,0),(0,1)):
        u, v = times(a[j], b[k])
        w, z = times(a[k], b[j])
        out.append((u-w, z-v))
    d = gcd(*(abs(t) for pair in out for t in pair))
    if d == 0:
        raise ValueError("degenerate normal")
    return tuple((x//d, y//d) for x,y in out)


def orthogonal(a, b):
    terms = [times((x,-y), z) for (x,y),z in zip(a,b)]
    return all(sum(column) == 0 for column in zip(*terms))


def realization(bases, seed):
    rng = random.Random(seed)
    def draw():
        return tuple((rng.randint(-10,10), rng.randint(-10,10)) for _ in range(3))
    rays = {}
    for row in bases:
        old = [i for i in row if i in rays]
        if len(old) > 1:
            raise ValueError("incidence chart requires at most one prescribed ray")
        i, j, k = old + [i for i in row if i not in old]
        if not old:
            rays[i] = draw()
        rays[j] = normal(rays[i], draw())
        rays[k] = normal(rays[i], rays[j])
        if not all(orthogonal(rays[a], rays[b]) for a,b in combinations(row,2)):
            raise ValueError("invalid orthonormal basis up to normalization")
    return [rays[i] for i in range(len(rays))]


def weight(kind, word):
    if kind == 1:
        copies = word[:2].count(0)
        return (1,0,2)[copies]
    if kind == 2:
        center, left, right = word[:3]
        if center == 2:
            return 4 if left != 0 and right != 1 else 0
        repeated, other = (left == 0, right == 1) if center == 0 else (right == 1, left == 0)
        return (2 if other else 9) if repeated else 0
    counts = sorted((word[:2].count(0), word[2:4].count(1)))
    return {(2,2):6, (0,2):2, (0,0):1}.get(tuple(counts), 0)


def flats(bases, rays):
    # Any triple collinear in these witnesses must be forced by a shared ray.
    neighbours = {i:set() for i in range(len(rays))}
    for row in bases:
        for i in row:
            neighbours[i].update(set(row)-{i})
    pairs = set()
    for i,j in combinations(range(len(rays)),2):
        v = normal(rays[i], rays[j])
        key = tuple(a for a,u in enumerate(rays) if orthogonal(v,u))
        if len(key) > 2 and set(key) not in neighbours.values():
            raise ValueError("extra collinearity in the chart witness")
        pairs.add(key)
    return [(i,) for i in range(len(rays))] + sorted(pairs)


def matrix(a, b):
    # Reduce the entries of ab* by the homomorphism Z[i] -> F_p.
    return [((x+IMAG*y)*(u-IMAG*v)) % PRIME for x,y in a for u,v in b]


def input_for(kind, bases):
    samples = [realization(bases, seed) for seed in SEEDS]
    keys = flats(bases, samples[0])
    if not all(keys == flats(bases, rays) for rays in samples[1:]):
        raise ValueError("witness flats differ")
    words = list(product(*bases))
    weights = [weight(kind,w) for w in words]
    total, cap = TOTAL_CAP[kind]
    if len(words) != 243 or sum(weights) != total:
        raise ValueError("incorrect census ordering or word weights")
    levels = sorted(set(weights)-{0})
    rows = []
    def line(*entries):
        rows.append(" ".join(map(str,entries)))
    def limbs(mask):
        return [(mask >> (64*j)) & (2**64-1) for j in range(4)]
    line(len(samples[0]),len(keys),len(levels),cap)
    for level in levels:
        mask = sum(1<<j for j,v in enumerate(weights) if v == level)
        line(level,*limbs(mask))
    for key in keys:
        mask = sum(1<<j for j,w in enumerate(words) if set(key).intersection(w))
        line(sum(1<<j for j in key),*limbs(mask))
    for rays in samples:
        for key in keys:
            if len(key) == 1:
                row = next(row for row in bases if key[0] in row)
                a,b = (rays[i] for i in row if i != key[0])
                for x,y in ((a,a),(a,b),(b,a),(b,b)):
                    line(*matrix(x,y))
            else:
                v = normal(rays[key[0]], rays[key[1]])
                line(*matrix(v,v))
    return "\n".join(rows) + "\n"


def main():
    raw = CENSUS.read_bytes()
    if sha256(raw).hexdigest() != CENSUS_HASH:
        raise ValueError("census digest")
    entries = {e["ha_idx"]: e for e in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp)/"support_check")
        subprocess.run([os.environ.get("CXX","c++"), "-std=c++17", "-O3",
                        str(HERE/"support_check.cpp"), "-o", binary], check=True)
        for kind,(total,cap) in TOTAL_CAP.items():
            problem = input_for(kind, entries[kind]["tris"])
            subprocess.run([binary],input=problem,text=True,check=True)
            print(f"Type {kind}: total weight {total}, cap {cap}, at least "
                  f"{(total+cap-1)//cap} Bob settings.",flush=True)


if __name__ == "__main__":
    main()
