"""Exact word-cover check for the tests from a single repeated eigenray."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


BASES = ((0, 2, 3), (0, 4, 5), (1, 6, 7), (1, 8, 9), (10, 11, 12))
EIGENRAY = 1
BIG = ((0, 6, 7, 8, 9), (1, 2, 3, 4, 5))
FOUR = (0x1249fffe00000001249, 0x16db6db6c924, 0x4927fff9249, 0x7fff000092480002492)


FIVE = (0x5b68b6d16da2db40005, 0xdb0000036c00000db, 0x6c060001b0180006c06,
        0x6c060001b01b603, 0x36c00000db01b6)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    # Duplicate anchor choices dominate mixed choices in their respective pair.
    pairs = [[(a[0], b[0]), *product(a[1:], b[1:])]
             for a, b in (BASES[:2], BASES[2:4])]
    words = [left + right + (f,) for left, right, f in product(*pairs, BASES[-1])]
    full = (1 << len(words)) - 1
    groups = [sum(1 << j for j,w in enumerate(words)
                  if (int(w[0] == 0) + 2*int(w[2] == 1)) == i) for i in range(4)]
    levels = (1, 2, 3, 3)

    def weight(mask):
        return sum(w*bin(mask & g).count("1") for g,w in zip(groups, levels))

    require(len(words) == 75 and weight(full) == 117, 'word weights')
    labels = range(13)
    planes = set(BIG)
    planes.update(p for p in combinations(labels, 2)
                  if not any(set(p) <= set(b) for b in BIG))
    flats = [(i,) for i in labels] + sorted(planes)
    hits = [sum(1 << j for j,w in enumerate(words) if set(f).intersection(w))
            for f in flats]
    # Start with the masks hit by three independent normals. Their incidence
    # planes cannot contain a common Alice label. Every singleton normal can be
    # replaced by a pair normal while preserving linear independence.
    triples = {hits[i] & hits[j] & hits[k]
               for i,j,k in combinations(range(13, len(flats)), 3)
               if not (set(flats[i]) & set(flats[j]) & set(flats[k]))}
    avoid = [[h for f,h in zip(flats, hits) if EIGENRAY not in f and b not in f]
             for b in labels if b not in BIG[0]]

    def actual_pair_test(mask):
        return all(any(mask & h == mask for h in row) for row in avoid)

    # Only masks of weight >=39 can contradict the upper bound or be tight.
    # At a failing pair some added support flat must avoid both labels:
    # intersect with its hit mask, then apply the same test to all eight pairs.
    queue = [m for m in triples if weight(m) >= 39]
    seen = set()
    tight = set()
    while queue:
        m = queue.pop()
        if m in seen:
            continue
        seen.add(m)
        for row in avoid:
            if all(m & h != m for h in row):
                queue.extend(m & h for h in row if weight(m & h) >= 39)
                break
        else:
            require(weight(m) == 39, 'single mask exceeds weight 39')
            tight.add(m)
    require(len(tight) == 196, 'unexpected tight list')
    # All weights are strictly positive. Three masks must have no overlap,
    # hence the third mask would have to be the exact missing complement.
    require(not any((a & b) == 0 and full ^ (a | b) in tight
                    for a,b in combinations(tight, 2)), 'three-mask cover')
    require(all(any(m & t == m for t in triples) and actual_pair_test(m)
                for m in FOUR), 'four-mask witness inadmissible')
    require(FOUR[0] | FOUR[1] | FOUR[2] | FOUR[3] == full, 'four-mask coverage')
    print('One repeated eigenray: 117 word weight, cap 39, 196 tight masks; '
          'no triple covers. Four explicit relaxed masks cover all 75 minimal words.')

    all_pairs(flats, hits, triples, groups, full)


def all_pairs(flats, hits, triples, groups, full):
    labels = range(13)
    bounds = [(a,b) for a,b in combinations_with_replacement(labels, 2)]
    avoid = [[h for f,h in zip(flats,hits) if a not in f and b not in f]
             for a,b in bounds]
    require(all(any(m & t == m for t in triples)
                and all(any(m & h == m for h in row) for row in avoid) for m in FIVE)
            and FIVE[0] | FIVE[1] | FIVE[2] | FIVE[3] | FIVE[4] == full,
            'five-mask all-pair witness')

    # The five mask witnesses can use actual Alice rays as conditional normals.
    # Orthogonality of each listed triple member is fixed by its incident bases
    # and by u perpendicular to v. Its independence follows from the flat list.
    ray_triples = ((1,0,11), (4,7,12), (4,6,10), (5,6,12), (5,7,10))
    neighbours = {i: set() for i in labels}
    for basis in BASES:
        for i in basis:
            neighbours[i].update(set(basis) - {i})
    neighbours[0].add(1)
    neighbours[1].add(0)
    for m, axes in zip(FIVE, ray_triples):
        require(not any(set(axes) <= set(f) for f in flats), 'dependent upper triple')
        killed = full
        for i in axes:
            killed &= hits[flats.index(tuple(sorted(neighbours[i])))]
        require(killed == m, 'specified upper triple differs from mask')
        require(all(not neighbours[i].intersection(neighbours[j]) for i,j in combinations(axes,2)),
                'supports jointly hit by a pair')

    @lru_cache(None)
    def weight(mask):
        return bin(mask & groups[0]).count("1") + 3*bin(mask & (groups[1] | groups[2])).count("1")

    require(weight(full) == 120, 'all-pair word weights')
    # Four sets of cap 32 must each have weight >=24. This enumeration also
    # establishes the cap: every potential violation would be above 24.
    queue = {m for m in triples if weight(m) >= 24}
    seen = set()
    eligible = set()
    while queue:
        m = queue.pop()
        if m in seen:
            continue
        seen.add(m)
        for row in avoid:
            if all(m & h != m for h in row):
                queue.update(m & h for h in row if weight(m & h) >= 24)
                break
        else:
            require(weight(m) <= 32, 'single mask exceeds all-pair cap')
            eligible.add(m)
    maximal = []
    for m in sorted(eligible, key=lambda h: bin(h).count("1"), reverse=True):
        if all(m & t != m for t in maximal):
            maximal.append(m)
    # Two masks from a four-mask cover jointly have weight at least 120-2*32.
    pairs = {a | b for a,b in combinations(maximal, 2) if weight(a | b) >= 56}
    require(len(pairs) == 65682, 'all-pair union count')
    # An integer bitset indexes the candidate unions covering each word.
    nbytes = (len(pairs) + 7)//8
    covers = [bytearray(nbytes) for _ in range(75)]
    for j, s in enumerate(pairs):
        while s:
            bit = s & -s
            covers[bit.bit_length()-1][j//8] |= 1 << (j % 8)
            s ^= bit
    cover = [int.from_bytes(row, 'little') for row in covers]
    for s in pairs:
        mask = full ^ s
        candidates = (1 << len(pairs)) - 1
        while candidates and mask:
            bit = mask & -mask
            candidates &= cover[bit.bit_length()-1]
            mask ^= bit
        require(not candidates, 'four masks cover all words under all-pair test')
    print('All 91 pairs: cap 32 of weight 120, 65,682 candidate two-mask unions; '
          'four cannot cover, five explicit masks suffice.')


if __name__ == '__main__':
    main()
