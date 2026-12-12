#!/usr/bin/env python3
"""Prove the variable-state PC-1816 lower bound with 36 word cuts and 15 mixtures."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_cuts(doc, geometry, hermitian_form):
    cuts = []
    for c in doc["cuts"]:
        word = c["word"]
        h = c["H"]
        require(type(word) is int and 0 <= word < len(geometry.words), "Invalid Alice word")
        require(len(h)==9 and all(type(x) is int for x in h), "Invalid Hermitian coefficients")
        for a in geometry.words[word]:
            u,v = geometry.planes[geometry.alice.index(a)]
            real_u,imag_u = hermitian_form(u,u,h,geometry.algebra)
            real_v,imag_v = hermitian_form(v,v,h,geometry.algebra)
            x,y = hermitian_form(u,v,h,geometry.algebra)
            require(imag_u==imag_v==0 and real_u<=0 and real_v<=0 and real_u*real_v>=x*x+3*y*y,
                    "A singleton form is not negative semidefinite on all five word planes")
        cuts.append(h)
    return cuts


def derived_forms(doc,cuts):
    # Any nonnegative integer mixture of the checked cuts is valid. The supplied
    # permutations merely compress a long list of possible mixture coefficients.
    # No symmetry theorem about the game or matrices is used in this verifier.
    ident = tuple(range(len(cuts)))
    gens = doc["permutations"]
    require(all(sorted(q)==list(ident) and all(type(x) is int for x in q) for q in gens),
            "Invalid permutation on the cut list")
    group = {ident}
    new = [ident]
    while new:
        p = new.pop()
        for q in gens:
            s = tuple(q[k] for k in p)
            if s not in group:
                new.append(s)
                group.add(s)
    forms = set()
    for seed in doc["mixtures"]:
        require(all(type(i) is int and 0<=i<len(cuts) and type(v) is int and v>0 for i,v in seed),
                "Invalid nonnegative mixture")
        for p in group:
            forms.add(tuple(sum(v*cuts[p[i]][j] for i,v in seed) for j in range(9)))
    return list(forms),len(group)


def uncovered_histogram(masks, nonpositive, forms, size):
    # For each private word, compute the set of eligible line/plane types for a
    # measurement excluding it. Adding more words intersects their type sets.
    by_word = [sum(1<<j for j,m in enumerate(masks) if m>>w&1) for w in range(size)]
    every = (1<<forms)-1
    lookup = []
    for k in range(0,len(masks),8):
        row = [0]
        for mask in nonpositive[k:k+8]:
            row += [x|mask for x in row]
        lookup.append(row)
    def possible(types):
        # If one D is positive on all types, no nonzero viable G can be their sum.
        fails = 0
        for table in lookup:
            fails |= table[types & 255]
            if fails == every:
                return True
            types >>= 8
        return False
    states = {(1<<len(masks))-1}
    for w in by_word:
        smaller = {s&w for s in states} - states
        states.update(s for s in smaller if possible(s))
    return Counter(sum((s&w)==s for w in by_word) for s in states)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--kit", type=Path, default=Path(__file__).resolve().parent,
                        help="Path to the kit root with projective/ and dual/")
    parser.add_argument("--certificate", type=Path, default=Path(__file__).resolve().parent/"certificates/short.json")
    args = parser.parse_args()
    require(__debug__, "Enable assertions for the fixed control checks")
    sys.path.insert(0,str((args.kit/"dual").resolve()))
    from check_dual import Geometry,hermitian_form
    from check_private_bound import good_duals_by_generator,private_mask

    g = Geometry(args.kit/"projective",args.kit/"projective/control-game.json")
    require(len(g.original_masks)==9 and g.algebra.union(g.original_masks)==(1<<len(g.words))-1,
            "Original nine measurements do not cover the fixed words")
    data = args.certificate.read_bytes()
    doc = json.loads(data)
    cuts = check_cuts(doc,g,hermitian_form)
    forms,group = derived_forms(doc,cuts)
    # Verify that D is strictly positive on eligible generators. Certifying
    # 1000000*D-I >= 0 gives the exact positive lower bound 1/1000000 there.
    # The inherited sign routine checks only quadratic forms and plane minors.
    shifted = [[1000000*x-int(j<3) for j,x in enumerate(h)] for h in forms]
    good = good_duals_by_generator(g,shifted)
    all_forms = (1<<len(forms))-1
    masks = [private_mask(x,g.private_words) for x in g.special_masks+g.plane_masks]
    hist = uncovered_histogram(masks,[all_forms^x for x in good],len(forms),len(g.private_words))
    require(max(hist)<=8, f"Unseparated support could exclude {max(hist)} private words")
    require(len(g.private_words)==72, "Expected 72 private words")
    print(json.dumps({"certificate_sha256":sha256(data).hexdigest(),"singleton_word_cuts":len(cuts),
                      "seed_mixtures":len(doc["mixtures"]),"permutation_group_size":group,
                      "distinct_derived_Hermitian_forms":len(forms),"private_words":len(g.private_words),
                      "unseparated_type_intersections":sum(hist.values()),"closure_histogram":dict(sorted(hist.items())),
                      "max_private_words_per_setting_in_a_viable_game":max(hist),
                      "minimum_Bob_settings_over_all_shared_states_with_Cabello_Alice":9},indent=2))


if __name__=="__main__":
    main()
