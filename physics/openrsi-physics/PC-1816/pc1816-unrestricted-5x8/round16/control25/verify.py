#!/usr/bin/env python3
"""Enumerate the Hermitian plane over F25 and replay Cabello's projective neighbourhood."""
import hashlib
import json
from collections import Counter
from functools import reduce
from itertools import permutations, product
from operator import or_
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONTROL = HERE.parents[1] / "round12/cabello_neighbourhood/control-game.json"
CONTROL_SHA = "ad30f60095a2c219d257ad6da13a6bb55e94c276c54eeba62e3ec5226b8b9772"
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def encode(real, imaginary):
    return real % 5 + 5 * (imaginary % 5)


class Geometry:
    def __init__(self):
        # F5[u]/(u²-2), with Frobenius conjugation u -> -u.
        field = range(25)
        self.add = [[encode(x % 5 + y % 5, x // 5 + y // 5) for y in field] for x in field]
        self.mul = [[encode((x % 5)*(y % 5) + 2*(x // 5)*(y // 5),
                            (x % 5)*(y // 5) + (x // 5)*(y % 5)) for y in field] for x in field]
        self.conj = [encode(x % 5, -(x // 5)) for x in field]
        self.inverse = [None] + [row.index(1) for row in self.mul[1:]]
        all_rays = ([(1, a, b) for a,b in product(field, repeat=2)]
                    + [(0, 1, a) for a in field] + [(0, 0, 1)])
        self.rays = [v for v in all_rays if self.dot(v, v)]
        self.ray_id = {v:i for i,v in enumerate(self.rays)}
        self.neighbours = [{i for i,v in enumerate(self.rays) if not self.dot(u,v)} for u in self.rays]
        self.bases = sorted((a,b,c) for a,orth in enumerate(self.neighbours) for b in orth if a < b
                            for c in orth & self.neighbours[b] if b < c)
        self.basis_id = {b:i for i,b in enumerate(self.bases)}
        require(len(self.rays) == 525 and len(self.bases) == 1750, "wrong finite plane")
        require(all(len(s)==20 for s in self.neighbours), "wrong orthogonality degrees")

    def dot(self, v, w):
        a,b,c = [self.mul[self.conj[x]][y] for x,y in zip(v,w)]
        return self.add[a][self.add[b][c]]

    def normalize(self, v):
        first = next(x for x in v if x)
        return tuple(self.mul[self.inverse[first]][x] for x in v)


class CoverSearch:
    def __init__(self, geometry):
        # hit[a][j] marks the Bob bases whose jth ray is perpendicular to a.
        self.hit = [[sum(1<<i for i,b in enumerate(geometry.bases) if b[j] in orth)
                     for j in range(3)] for orth in geometry.neighbours]

    def partial(self, alice):
        return [tuple(reduce(or_, (self.hit[a][j] for a in word), 0) for j in range(3))
                for word in product(*alice)]

    def extension_words(self, alice):
        base = self.partial(alice)
        return [[(x|a) & (y|b) & (z|c) for x,y,z in base] for a,b,c in self.hit]

    def candidate(self, alice, limit):
        return self.decide([a & b & c for a,b,c in self.partial(alice)], limit)

    @staticmethod
    def decide(words, limit):
        # A word's integer mask contains all bases capable of excluding it.
        # A cover therefore hits every word mask in at most limit Bob bits.
        if 0 in words:
            return "uncovered", (), 0
        requirements = sorted(set(words), key=lambda m: (popcount(m),m))
        nodes = 0

        def branch(remaining, k):
            nonlocal nodes
            nodes += 1
            if not remaining:
                return ()
            if not k:
                return None
            used = 0
            bound = 0
            for mask in remaining:
                if not mask & used:
                    used |= mask
                    bound += 1
                    if bound > k:
                        return None
            options = remaining[0]
            while options:
                bit = options & -options
                options ^= bit
                choice = branch([m for m in remaining if not m & bit], k-1)
                if choice is not None:
                    return (bit.bit_length()-1,) + choice
            return None

        cover = branch(requirements, limit)
        if cover is not None:
            chosen = sum(1<<i for i in set(cover))
            require(len(set(cover))<=limit and all(m & chosen for m in requirements), "invalid cover")
            return "cover",cover,nodes
        return ("packing" if nodes==1 else "branch"),(),nodes


def read_control(g):
    raw = CONTROL.read_bytes()
    require(hashlib.sha256(raw).hexdigest()==CONTROL_SHA, "unexpected Cabello control")
    data = json.loads(raw)
    require(data["state"] == [[1,0,0],[0,1,0],[0,0,1]], "wrong shared state")
    require(data["number_system"]["polynomial"] == [-3,0,1], "wrong number field")

    def coefficient(z):
        if isinstance(z, int):
            return z % 5
        (a,b),(c,d) = z
        require(b==c==0, "coordinate outside Z[sqrt(-3)]")
        return encode(a,d)

    def read(side):
        bases = []
        for basis in data[side]:
            ids = []
            for effect in basis:
                v = tuple(coefficient(z) for z in effect["vector"])
                numerator,denominator = effect["weight"]
                require(denominator%5 and (numerator*g.dot(v,v)-denominator)%5==0,
                        "singular or incorrectly normalized projective effect")
                if side == "alice":
                    v = tuple(g.conj[x] for x in v)
                ids.append(g.ray_id[g.normalize(v)])
            b = tuple(sorted(ids))
            require(b in g.basis_id, "input basis does not reduce to a Hermitian basis")
            bases.append(b)
        return bases
    return read("alice"),read("bob")


def control(g, search, alice, bob):
    require(len(alice)==5 and len(bob)==9, "unexpected input dimensions")
    require(len(set(x for basis in alice+bob for x in basis))==33, "collapsed rays")
    words = [a & b & c for a,b,c in search.partial(alice)]
    ids = [g.basis_id[b] for b in bob]
    original = sum(1<<i for i in ids)
    counts = [sum(bool(m & (1<<i)) for m in words) for i in ids]
    private = [m for m in words if popcount(m & original)==1]
    capacity = Counter(sum(bool(m & (1<<i)) for m in private) for i in range(len(g.bases)))
    require(all(m & original for m in words) and counts==[50]*9, "Cabello's cover failed")
    require(len(private)==72 and capacity=={0:1669,6:72,8:9}, "private-word control failed")
    return dict(bob_ids=ids, words=len(words), sizes=counts, private=len(private),
                private_capacity={str(k):v for k,v in sorted(capacity.items())}, minimum=9)


def stabilizer_actions(g, alice):
    # Every monomial unitary can be put in this gauge by a global unit phase.
    # Keeping any subgroup that preserves the five bases is enough to reduce
    # the census. No claim about maximality of the stabilizer is required.
    phases = [a for a in range(1,25) if g.mul[a][g.conj[a]]==1]
    images = set()
    target = set(alice)
    special = set(x for b in alice for x in b)
    for perm in permutations(range(3)):
        for u,v in product(phases,repeat=2):
            scale = (1,u,v)
            for conjugate in (False,True):
                def move(i):
                    ray = g.rays[i]
                    coords = [ray[j] for j in perm]
                    if conjugate:
                        coords = [g.conj[x] for x in coords]
                    result = g.normalize(tuple(g.mul[s][x] for s,x in zip(scale,coords)))
                    return g.ray_id[result]

                candidate = {j:move(j) for j in special}
                if {tuple(sorted(candidate[j] for j in b)) for b in alice} != target:
                    continue
                by_ray = [move(i) for i in range(len(g.rays))]
                by_basis = tuple(g.basis_id[tuple(sorted(by_ray[i] for i in b))] for b in g.bases)
                require(len(set(by_basis))==len(g.bases), "nonbijective action")
                images.add(by_basis)
    return images


def extension_census(g, search, alice):
    fixed = {g.basis_id[b] for b in alice}
    actions = stabilizer_actions(g,alice)
    words_by_ray = search.extension_words(alice)
    other = set(range(len(g.bases)))-fixed
    seen = set()
    orbit_sizes = Counter()
    nodes_total = 0
    for i in sorted(other):
        if i in seen:
            continue
        orbit = {action[i] for action in actions}
        require(i in orbit and not seen.intersection(orbit) and orbit<=other, "bad orbit partition")
        a,b,c = g.bases[i]
        status,_,nodes = search.decide(words_by_ray[a]+words_by_ray[b]+words_by_ray[c],8)
        require(status != "cover", f"eight-setting extension cover at basis {i}")
        seen.update(orbit)
        nodes_total += nodes
        orbit_sizes[len(orbit)] += 1
    require(seen==other and len(seen)==1745, "missed extension")
    return dict(stabilizer_actions=len(actions), extensions=len(seen), orbits=sum(orbit_sizes.values()),
                orbit_sizes={str(k):v for k,v in sorted(orbit_sizes.items())},
                dfs_nodes=nodes_total, exact_minimum_bob_bases=9)


def substitutions(g, search, alice):
    old = set(alice)
    counts = []
    for j in range(5):
        words_by_ray = search.extension_words(alice[:j]+alice[j+1:])
        values = Counter()
        max_nodes = 0
        for basis in g.bases:
            if basis in old:
                continue
            a,b,c = basis
            status,_,nodes = search.decide(words_by_ray[a]+words_by_ray[b]+words_by_ray[c],8)
            require(status != "cover", f"eight-setting substitution cover {j}, {basis}")
            values[status] += 1
            max_nodes = max(max_nodes,nodes)
        require(sum(values.values())==1745, "incomplete substitutions")
        counts.append(dict(drop=j, uncovered=values["uncovered"], packing=values["packing"],
                           branch=values["branch"],max_nodes=max_nodes))
    return counts


def main():
    g = Geometry()
    search = CoverSearch(g)
    alice,bob = read_control(g)
    result = dict(rays=len(g.rays),bases=len(g.bases),alice_ids=[g.basis_id[b] for b in alice],
                  cabello=control(g,search,alice,bob),
                  substitutions=substitutions(g,search,alice),
                  extensions=extension_census(g,search,alice))
    print(json.dumps(result,indent=2))
    require(result==json.loads((HERE/"results.json").read_text()), "receipt differs from replay")


if __name__ == "__main__":
    main()
