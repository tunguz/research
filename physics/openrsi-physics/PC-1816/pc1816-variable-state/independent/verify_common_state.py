#!/usr/bin/env python3
"""Prove Cabello's five settings require nine Bob measurements for every shared qutrit state."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys


def require(ok, error):
    if not ok:
        raise ValueError(error)


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def population(mask):
    return mask.bit_count() if hasattr(int, "bit_count") else bin(mask).count("1")


def act(rays, geometry, mode):
    # These are unitary coordinate permutations, a sign change, a diagonal
    # cube-root phase and antiunitary complex conjugation in dimension three.
    alg = geometry.algebra
    def apply(v):
        x,y,z = v
        if mode == 0:
            return y,x,z
        if mode == 1:
            return y,z,x
        if mode == 2:
            return ((-x[0],-x[1]),y,z)
        if mode == 3:
            # Divide by two for diag(1,omega,omega^2); a common factor is immaterial.
            return (alg.multiply(x,(2,0)), alg.multiply(y,(-1,1)), alg.multiply(z,(-1,-1)))
        return tuple(map(alg.conjugate,v))
    return [alg.canonical(apply(ray)) for ray in rays]


def symmetry_group(g, alice, original):
    # Enforce preservation of the two sets of complete bases, not just the 15 rays.
    def base_set(bases):
        return {frozenset(b) for b in bases}
    generators = []
    for mode in range(5):
        for family in (alice,original):
            require(base_set([act(base,g,mode) for base in family])==base_set(family),
                    "The stated transformation does not preserve the control bases.")
        p = tuple(g.special.index(v) for v in act(g.special,g,mode))
        p += tuple(69+g.alice.index(v) for v in act(g.alice,g,mode))
        require(sorted(p)==list(range(84)), "Invalid symmetry permutation")
        generators.append(p)
    identity = tuple(range(84))
    group = {identity}
    pending = [identity]
    while pending:
        p = pending.pop()
        for q in generators:
            r = tuple(q[j] for j in p)
            if r not in group:
                group.add(r)
                pending.append(r)
    return sorted(group)


def restricted_positive(g, form, h, plane, strict=False):
    u,v = g.planes[plane]
    r,ri = form(u,u,h,g.algebra)
    s,si = form(v,v,h,g.algebra)
    p,q = form(u,v,h,g.algebra)
    require(ri==si==0,"Nonreal diagonal in a Hermitian plane restriction")
    determinant = r*s-p*p-3*q*q
    return (min(r,s)>0 and determinant>0) if strict else (min(r,s)>=0 and determinant>=0)


def check_rows(doc,g,form):
    forms = []
    for entry in doc["cuts"]:
        h = entry["H"]
        w = entry["word"]
        require(type(w) is int and 0<=w<243 and len(h)==9 and all(type(v) is int for v in h),
                "Invalid word or cut")
        minus = [-a for a in h]
        for a in g.words[w]:
            require(restricted_positive(g,form,minus,g.alice.index(a)),
                    "A singleton cut admits positive expectation on a selected plane")
        forms.append(h)
    reps = []
    for i,c in enumerate(doc["cases"]):
        mask = int(c["mask"])
        require(0<mask<(1<<84),"Out-of-range candidate cone mask")
        h = [0]*9
        for j,n in c["weights"]:
            require(type(n) is int and n>0 and type(j) is int and 0<=j<len(forms),"Invalid cut weight")
            for k,value in enumerate(forms[j]):
                h[k] += value*n
        for index in bit_indices(mask):
            if index<69:
                v = g.special[index]
                re,im = form(v,v,h,g.algebra)
                require(re>0 and im==0,f"Case {i} fails strict positivity on line {index}")
            else:
                require(restricted_positive(g,form,h,index-69,strict=True),
                        f"Case {i} fails strict positivity on plane {index-69}")
        reps.append(mask)
    return reps


def minimum_word_targets(masks,n):
    # An intersection with >=9 members is minimal iff no single additional mask
    # reduces it while retaining >=9. A strict subintersection implies a strict
    # reduction in its first nontrivial step and intersections only shrink.
    full = (1<<n)-1
    kept = {full}
    for m in masks:
        more = {s&m for s in kept}
        kept.update(s for s in more if population(s)>=9)
    def minimal(s):
        return population(s)==9 or not any(u!=s and population(u)>=9 for m in masks for u in [s&m])
    return len(kept), {s for s in kept if minimal(s)}


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--kit", type=Path, required=True, help="The unpacked kit root containing dual/ and projective/")
    p.add_argument("--certificate",type=Path,default=Path(__file__).resolve().parents[1]/"certificates/common-state.json")
    args = p.parse_args()
    require(__debug__, "Use Python without -O so pinned geometry assertions run")
    sys.path.insert(0,str((args.kit/"dual").resolve()))
    from check_dual import Geometry,hermitian_form
    from check_private_bound import private_mask
    geom = Geometry(args.kit/"projective",args.kit/"projective/control-game.json")
    alice, orig = geom.algebra.read_game(args.kit/"projective/control-game.json")
    universe = (1<<243)-1
    require(len(orig)==9 and geom.algebra.union(geom.original_masks)==universe,
            "Missing upper bound witness")
    raw = args.certificate.read_bytes()
    doc = json.loads(raw)
    require(len(geom.private_words)==72,"Wrong number of private words")
    reps = check_rows(doc,geom,hermitian_form)
    group = symmetry_group(geom,alice,orig)
    masks = [private_mask(x,geom.private_words) for x in geom.special_masks+geom.plane_masks]
    n, minima = minimum_word_targets(masks,72)
    # A representative may certify too small a cone for its word target.
    # For precision recompute eligible types from every covered target, and
    # only accept it when *all* eligible types occur in the rotated mask.
    images = set()
    for rep in reps:
        indices = list(bit_indices(rep))
        for member in group:
            images.add(sum(1<<member[i] for i in indices))
    verified = set()
    for cone in images:
        target = (1<<72)-1
        for j in bit_indices(cone):
            target &= masks[j]
        if target not in minima:
            continue
        if all((m & target)!=target or (cone>>j)&1 for j,m in enumerate(masks)):
            verified.add(target)
    require(verified==minima,f"{len(minima-verified)} minimal targets lack an eligible-cone certificate")
    print(json.dumps({"certificate_sha256":sha256(raw).hexdigest(),"singleton_cuts":len(doc["cuts"]),
                      "case_representatives":len(reps),"symmetry_order":len(group),"orbit_images":len(images),
                      "private_words":len(geom.private_words),"all_intersections_of_size_at_least_nine":n,
                      "minimal_intersections_verified":len(verified),"maximum_private_words_per_common_state_setting":8,
                      "minimum_Bob_settings_for_any_perfect_game_with_fixed_Alice":9,
                      "arbitrary_shared_qutrit_state":True},indent=2))


if __name__=="__main__":
    main()
