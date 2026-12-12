"""Enumerate one-extra-triple profiles and replay their eight-setting obstructions."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, permutations, product
import importlib.util
import json
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parents[1] / "round20/supports"
EXPECTED = {
    "verify.py":"582bda53e6a3a68e1b5e041797d0b27f3d423c087577e7fd0e689793ab11a81c",
    "support_check.cpp":"50ae3aedefb7d1a53963721bd007ff4478a0876cb47a81d1514d7430c5e376be",
}


def check(test, message):
    if not test:
        raise ValueError(message)


for name, digest in EXPECTED.items():
    check(sha256((PREVIOUS / name).read_bytes()).hexdigest() == digest, name)
spec = importlib.util.spec_from_file_location("round20_supports", PREVIOUS / "verify.py")
r20 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r20)


def closure(bases, triple):
    """Propagate the proposed plane and the planes perpendicular to labeled rays."""
    n = 1 + max(map(max, bases))
    neighbours = [set() for _ in range(n)]
    for b in bases:
        for i in b:
            neighbours[i].update(set(b)-{i})
    baseline = [s.copy() for s in neighbours]
    marked = set(triple)
    if any(marked <= s for s in neighbours):
        return "forced", None
    while True:
        updated = [s.copy() for s in neighbours]
        plane = marked.copy()
        for i,s in enumerate(neighbours):
            if len(s & plane) >= 2:
                plane.update(s)
                updated[i].update(plane)
        # All distinct perpendicular planes meet in exactly one line.
        if any(len(a & b) >= 2 for a,b in combinations(updated, 2)):
            return "impossible", None
        for i,s in enumerate(updated):
            for j in s:
                updated[j].add(i)
        if (any(i in s for i,s in enumerate(updated)) or
                any(set(b) <= s for s in [*updated,plane] for b in bases)):
            return "impossible", None
        if updated == neighbours and plane == marked:
            break
        neighbours, marked = updated, plane
    extra = [(i,j) for i,j in combinations(range(n),2)
             if j in neighbours[i] and j not in baseline[i]]
    check(len(extra) <= 1, "multiple new orthogonalities")
    if extra:
        check(any(marked <= s for s in neighbours), "another independent plane")
    else:
        check(len(marked) == 3, "another independent coplanarity")
    planes = [*neighbours, marked]
    keys = {tuple(sorted(next((s for s in planes if i in s and j in s), {i,j})))
            for i,j in combinations(range(n),2)}
    return extra[0] if extra else triple, [(i,) for i in range(n)] + sorted(keys)


def orbit_key(bases):
    signatures = [tuple(i for i,b in enumerate(bases) if a in b)
                  for a in range(max(map(max,bases))+1)]
    perms = []
    for p in permutations(range(len(bases))):
        renamed = [tuple(sorted(p[i] for i in s)) for s in signatures]
        if sorted(renamed) == sorted(signatures):
            perms.append(renamed)
    return lambda labels: min(tuple(sorted(p[a] for a in labels)) for p in perms)


def classify(bases):
    key = orbit_key(bases)
    reps = {}
    for triple in combinations(range(max(map(max,bases))+1),3):
        reps.setdefault(key(triple), triple)
    counts = Counter()
    groups = defaultdict(list)
    for triple in reps.values():
        rel, flats = closure(bases, triple)
        if flats is None:
            counts[rel] += 1
        else:
            counts["new"] += 1
            groups[key(rel)].append((triple,rel,flats))
    return counts,groups


def choose_order(bases, triple):
    # Introduce two marked rays first, then introduce the third in a free basis.
    for order in permutations(range(len(bases))):
        known = set()
        marked_slot = None
        for slot in order:
            row = set(bases[slot])
            if len(known & row) > 1:
                break
            missing = set(triple)-known
            if not (known & row) and len(missing)==1 and missing<=row:
                marked_slot = slot, next(iter(missing))
            known.update(row)
        else:
            if marked_slot is not None:
                return order, marked_slot
    raise ValueError("missing full parameter chart")


def realize(bases, triple, seed):
    order,(marked_slot,a) = choose_order(bases,triple)
    known = {}
    rng = random.Random(seed)

    def draw():
        return tuple((rng.randint(-11,11),rng.randint(-11,11)) for _ in range(3))

    for slot in order:
        row = bases[slot]
        if slot == marked_slot:
            b,c = (i for i in triple if i != a)
            alpha,beta = draw()[0],draw()[0]
            ab = [r20.times(alpha,x) for x in known[b]]
            bc = [r20.times(beta,x) for x in known[c]]
            known[a] = tuple((v+x,w+y) for (v,w),(x,y) in zip(ab,bc))
        old = [i for i in row if i in known]
        i,j,k = old + [i for i in row if i not in known]
        if not old:
            known[i] = draw()
        known[j] = r20.normal(known[i],draw())
        known[k] = r20.normal(known[i],known[j])
        check(all(r20.orthogonal(known[u],known[v]) for u,v in combinations(row,2)),
              "orthogonal chart")
    return [known[i] for i in range(len(known))]


def matrices(bases, keys, rays):
    for key in keys:
        if len(key)==1:
            i = key[0]
            row = next(b for b in bases if i in b)
            a,b = (rays[j] for j in row if j!=i)
            for x,y in ((a,a),(a,b),(b,a),(b,b)):
                yield r20.matrix(x,y)
        else:
            v = r20.normal(rays[key[0]],rays[key[1]])
            yield r20.matrix(v,v)


def dimension_test_rows(keys):
    # Exercise only the dimension bound of the inherited checker. These
    # formal rows play no role as physical witnesses. See PROOF.md.
    n = sum(4 if len(k)==1 else 1 for k in keys)
    for t in range(1,n+1):
        row = [pow(t,k,r20.PRIME) for k in range(9)]
        row[4] = (row[4]+1) % r20.PRIME
        row[8] = (row[8]+1) % r20.PRIME
        yield row


def encode(kind, bases, triple, keys, mode, archived, levels):
    n = 1+max(map(max,bases))
    samples = [realize(bases,triple,seed) for seed in r20.SEEDS]
    for rays in samples:
        actual = set()
        for a,b in combinations(rays,2):
            normal = r20.normal(a,b)
            actual.add(tuple(i for i,v in enumerate(rays) if r20.orthogonal(v,normal)))
        check(actual == set(keys[n:]), "wrong chart profile")
    words = list(product(*bases))
    weights = archived if mode=="weighted" else [r20.weight(kind,w) for w in words]
    check(len(weights)==243 and all(type(v) is int and 0<=v<=100 for v in weights), "weights")
    total = sum(weights)
    limit = (total-1)//8
    # The weighted certificates were discovered on all words. For the other
    # runs we can restrict the universe of intersections to positive words.
    lines = []
    def line(*xs):
        lines.append(" ".join(map(str,xs)))
    def limbs(m):
        return [(m>>(64*i))%(2**64) for i in range(4)]
    if levels is None:
        levels = [1<<j for j in range(max(weights).bit_length())]
    check(0<len(levels)<=5 and all(type(x) is int and x>0 for x in levels), "weight levels")
    representation = {sum(v for j,v in enumerate(levels) if code&(1<<j)):code
                      for code in range(1<<len(levels))}
    line(n,len(keys),len(levels),limit)
    for j,level in enumerate(levels):
        line(level,*limbs(sum(1<<i for i,x in enumerate(weights) if representation[x]&(1<<j))))
    for key in keys:
        mask = sum(1<<i for i,w in enumerate(words)
                   if (mode=="weighted" or weights[i]) and set(key).intersection(w))
        line(sum(1<<i for i in key),*limbs(mask))
    for rays in samples:
        rows = dimension_test_rows(keys) if mode=="dimension" else matrices(bases,keys,rays)
        for row in rows:
            line(*row)
    return "\n".join(lines)+"\n"


def main():
    raw = r20.CENSUS.read_bytes()
    check(sha256(raw).hexdigest()==r20.CENSUS_HASH, "census digest")
    entries = {e["ha_idx"]:e["tris"] for e in json.loads(raw)["shapes"]["5x8"]["hypergraphs"]}
    archive = json.loads((HERE/"certificates.json").read_text())
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"support-check")
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",
                        str(PREVIOUS/"support_check.cpp"),"-o",exe],check=True)
        for kind in (1,2,3):
            bases = entries[kind]
            counts,groups = classify(bases)
            check(counts==dict(zip(("forced","impossible","new"),
                                  {1:(1,3,9),2:(3,8,14),3:(1,3,14)}[kind])), "triple census")
            rows = archive[str(kind)]
            covered = set()
            scalar = 0
            intersections = 0
            for row in rows:
                triple = tuple(row["triple"])
                mode = row["mode"]
                check(mode in {"weighted","dimension","original"}, "mode")
                ids = [key for key,items in groups.items() if triple in [t for t,_,_ in items]]
                check(len(ids)==1 and ids[0] not in covered, "profile")
                covered.update(ids)
                keys = next(fs for t,_,fs in groups[ids[0]] if t==triple)
                data = encode(kind,bases,triple,keys,mode,row.get("weights"),row.get("levels"))
                out = subprocess.run([exe],input=data,text=True,capture_output=True,check=True)
                intersections += int(out.stdout.split()[1])
                scalar += mode!="dimension"
            check(covered==set(groups), "missing incidence profile")
            print(f"Type {kind}: {counts['new']} feasible marked triples, {len(groups)} profiles; "
                  f"{scalar} single-setting scalar certificates and {len(groups)} nonscalar exclusions. "
                  f"{intersections:,} heavy intersections checked.",flush=True)


if __name__=="__main__":
    main()
