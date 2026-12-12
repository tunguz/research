"""Check eleven incompatible repeated-ray words over the Eisenstein integers."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "review"))
import verify_mub_state as h

E, ZERO, ONE = h.E, h.ZERO, h.ONE
D = range(3)
LINES = tuple(ray for basis in h.BASES for ray in basis)
ID = [[E(int(i == j)) for j in D] for i in D]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def outer(u, v):
    return [[u[i]*v[j].conj() for j in D] for i in D]


def combine(*terms):
    return [[sum((weight*M[i][j] for weight, M in terms), ZERO) for j in D] for i in D]


def perp(u, v):
    cross = tuple((u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3]).conj() for i in D)
    check(any(x != ZERO for x in cross), "dependent rays")
    return cross


def positive_on_ray(H, ray):
    value = h.form(H, ray, ray)
    return value.b == 0 and value.a >= 0


def points_and_settings():
    points = []
    for i,j in combinations(D, 2):
        for phase in h.ROOTS:
            vec = [ZERO]*3
            vec[i], vec[j] = ONE, ZERO-phase
            points.append(tuple(vec))
    rays = LINES + tuple(points)
    settings = [frozenset([i] + [j for j in range(12,21) if h.dot(l,rays[j]) == ZERO])
                for i,l in enumerate(LINES)]
    check(all(len(S)==4 for S in settings), "Hesse incidence")
    check(all(len(S & T) <= 1 for S,T in combinations(settings,2)), "common support")
    return rays, settings


def expose_words(rays, settings):
    records = {}
    for basis in h.BASES:
        for a,b,c in permutations(basis):
            for phase in h.ROOTS:
                H = combine((E(-1),outer(a,a)), (ONE,outer(c,c)),
                            (ZERO-phase,outer(a,b)), (ZERO-phase.conj(),outer(b,a)))
                # H is a positive multiple of a unitary conjugate of the seed
                # with diagonal (-1,0,1), offdiagonal H01=H10=-1.
                kernels = {}
                for i, ray in enumerate(LINES):
                    if h.positive_on_plane(H,ray):
                        keys = [k for k,v in enumerate(rays) if h.dot(ray,v)==ZERO
                                and h.form(H,v,v)==ZERO]
                        check(len(keys)<=1, "compression with multiple kernel rays")
                        kernels[i] = keys
                if 0 not in kernels:
                    continue
                for others in product(*(tuple(j for j in range(3*i,3*i+3) if j in kernels)
                                        for i in (1,2,3))):
                    word = (0,)+others
                    support = frozenset(k for i in word for k in kernels[i])
                    if len(support)==4 and support in settings:
                        records.setdefault(settings.index(support), (word,H))
    check(set(records)==set(range(1,12)), "missing forced Bob setting")
    return records


def pair_radius(record1, record2, shared):
    w1,H1 = record1
    w2,H2 = record2
    planes = [LINES[i] for i in sorted(set(w1)&set(w2))]
    lines = [perp(LINES[i],LINES[j]) for i,j in product(w1,w2) if i!=j]
    H = combine((ONE,H1),(ONE,H2))
    if shared is None:
        change = combine((E(-1), ID))
    else:
        n = h.dot(shared,shared)
        change = combine((E(2),outer(shared,shared)),(ZERO-n,ID))
    for k in range(24):
        M = combine((E(2**k),H),(ONE,change))
        if all(h.positive_on_plane(M,v) for v in planes) and all(positive_on_ray(M,v) for v in lines):
            trace = sum((M[i][i] for i in D),ZERO)
            norm2 = sum((entry*entry.conj() for row in M for entry in row),ZERO)
            check(trace.b==norm2.b==0 and trace.a<0 and norm2.a>0, "pair separator")
            return Fraction(trace.a**2, 9*norm2.a)
    raise ValueError("no strict pair separator")


def transitivity():
    generators = [
        lambda v:(v[1],v[2],v[0]),
        lambda v:(v[0],v[1],h.ROOTS[1]*v[2]),
        lambda v:tuple(sum((h.ROOTS[(i*j)%3]*v[j] for j in D), ZERO) for i in D),
    ]
    orbit = {0}
    maps = []
    for apply in generators:
        perm = []
        for ray in LINES:
            images = [k for k,v in enumerate(LINES) if h.same_ray(apply(ray),v)]
            check(len(images)==1, "symmetry image")
            perm.append(images[0])
        check(len(set(perm))==12 and all(len({perm[k]//3 for k in range(s,s+3)})==1
                                            for s in range(0,12,3)), "basis symmetry")
        maps.append(perm)
    for _ in range(12):
        for perm in maps:
            orbit.update(perm[k] for k in tuple(orbit))
    check(len(orbit)==12, "transitivity")


def main():
    census = ROOT / "round12/shared_ray_exclusions/aa_sharing_census_r11.json"
    check(sha256(census.read_bytes()).hexdigest()=="8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095","census")
    row = next(r for r in json.loads(census.read_text())["shapes"]["5x8"]["hypergraphs"] if r["ha_idx"]==1)
    check(row["fam"]==[[0,1]] and row["total"]==262614, "type 1 identity")
    h.verify_attainment()
    transitivity()
    rays, settings = points_and_settings()
    records = expose_words(rays,settings)
    radii = []
    for j,k in combinations(sorted(records),2):
        common = settings[j] & settings[k]
        shared = rays[next(iter(common))] if common else None
        radii.append(pair_radius(records[j],records[k],shared))
    radius_sq = min(radii)
    check(radius_sq == Fraction(1,7803) > Fraction(1,89**2), "uniform radius")
    print(f"11 words, {len(radii)} exact pair separators. Minimum squared Frobenius radius {radius_sq}.")
    return radius_sq


if __name__ == "__main__":
    main()
