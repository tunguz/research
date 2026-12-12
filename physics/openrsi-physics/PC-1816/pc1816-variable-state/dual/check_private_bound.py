#!/usr/bin/env python3
"""Exact exhaustive proof that a general Bob POVM excludes at most eight private words."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

from check_dual import Geometry, hermitian_form


def private_mask(word_mask, private):
    return sum(1 << i for i, w in enumerate(private) if (word_mask >> w) & 1)


def all_intersections(masks, size, minimum):
    # A discarded subset cannot grow when another mask is intersected with it.
    closures = {(1 << size) - 1}
    bit_count = int.bit_count if hasattr(int, 'bit_count') else lambda x: bin(x).count('1')
    for mask in masks:
        subsets = {words & mask for words in closures}
        closures.update(words for words in subsets if bit_count(words) >= minimum)
    return closures


def coefficients_of_form(v, w, algebra):
    units = [[int(i == j) for j in range(9)] for i in range(9)]
    vals = [hermitian_form(v, w, unit, algebra) for unit in units]
    return tuple(z[0] for z in vals), tuple(z[1] for z in vals)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def good_duals_by_generator(geometry, duals):
    # Bit d says dual H_d is nonnegative on the whole indicated cone.
    by_generator = []
    for ray in geometry.special:
        real, imag = coefficients_of_form(ray, ray, geometry.algebra)
        if any(imag):
            raise ArithmeticError('nonreal Hermitian expectation')
        by_generator.append(sum(1 << d for d,h in enumerate(duals) if dot(h,real) >= 0))
    for u,v in geometry.planes:
        A, Ai = coefficients_of_form(u,u,geometry.algebra)
        B, Bi = coefficients_of_form(v,v,geometry.algebra)
        C, D = coefficients_of_form(u,v,geometry.algebra)
        if any(Ai) or any(Bi):
            raise ArithmeticError('nonreal diagonal of plane compression')
        ok = 0
        for d,h in enumerate(duals):
            a,b = dot(h,A),dot(h,B)
            c,e = dot(h,C),dot(h,D)
            if a >= 0 and b >= 0 and a*b >= c*c + 3*e*e:
                ok |= 1 << d
        by_generator.append(ok)
    return by_generator


def verify(private, masks, closures, duals_by_generator, dual_count):
    # Precompute the generator signs in independent groups of six private words.
    # block_allowed[b][pattern] is the bitset of generators whose mask contains
    # every bit in this six-bit piece of the target.
    width = 6
    all_generators = (1 << len(masks)) - 1
    all_duals = (1 << dual_count) - 1
    blocks = []
    for offset in range(0,len(private),width):
        local = [(mask >> offset) & 63 for mask in masks]
        blocks.append([sum(1 << j for j,m in enumerate(local) if m & pat == pat)
                       for pat in range(64)])
    # Similar lookup for which separating matrices work on every allowed generator.
    sign_blocks = []
    for offset in range(0,len(masks),width):
        table = [all_duals]*64
        for pat in range(1,64):
            bit = (pat & -pat).bit_length()-1
            j = offset+bit
            if j < len(masks):
                table[pat] = table[pat ^ (1 << bit)] & duals_by_generator[j]
        sign_blocks.append(table)
    histogram = {}
    for words in closures:
        elig = all_generators
        target = words
        for rows in blocks:
            elig &= rows[target & 63]
            target >>= width
        good = all_duals
        for rows in sign_blocks:
            good &= rows[elig & 63]
            elig >>= width
        if not good:
            missing = [w for i,w in enumerate(private) if words >> i & 1]
            raise ValueError(f'no exact separator for this target: {missing}')
        key = (good & -good).bit_length()-1
        histogram[key] = histogram.get(key,0)+1
    return histogram


def main():
    folder = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--projective', type=Path, default=folder.parent/'projective')
    parser.add_argument('--duals', type=Path, default=folder/'dual-list.json')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled for the pinned input checks.')
    g = Geometry(args.projective, args.projective/'control-game.json')
    raw = args.duals.read_bytes()
    candidates = json.loads(raw)
    if not isinstance(candidates, list) or not candidates:
        raise ValueError('empty separator list')
    for h in candidates:
        if not isinstance(h,list) or len(h)!=9 or any(type(a) is not int for a in h) or sum(h[:3])>=0:
            raise ValueError('each H must be integer Hermitian with negative trace')
    covered = g.special_masks + g.plane_masks
    masks = [private_mask(x,g.private_words) for x in covered]
    closures = all_intersections(masks,len(g.private_words),9)
    by_generator = good_duals_by_generator(g,candidates)
    assigned = verify(g.private_words, masks, closures, by_generator, len(candidates))
    lo = (len(g.private_words)+7)//8
    universe = (1<<len(g.words))-1
    if g.algebra.union(g.original_masks) != universe or len(g.original_masks) != lo:
        raise ArithmeticError('nine-setting upper witness failed')
    print(json.dumps({
        'scope':'fixed Cabello Alice measurements and maximally entangled qutrit pair; arbitrary finite Bob POVMs',
        'private_words':len(g.private_words),'private_word_indices':g.private_words,
        'special_ray_cones':len(g.special),'whole_plane_cones':len(g.planes),
        'nonempty_generator_closures_checked_including_full_universe':len(closures),
        'threshold':9, 'supplied_duals':len(candidates),'distinct_duals_used_by_first_match':len(assigned),
        'duals_sha256':sha256(raw).hexdigest(),
        'max_private_words_per_setting':8,
        'settings_lower_bound':lo,'settings_upper_bound':len(g.original_masks)
    },indent=2))


if __name__ == '__main__':
    main()
