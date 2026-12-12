#!/usr/bin/env python3
"""Stabilizer of the six-basis set E57 [10,11,12,14,16,19] inside the
432-element group (monomial matrices with sixth-root phases modulo global phase,
optionally composed with complex conjugation), its action on the 729 words, the
word orbits, and the orbits of (0,0,0,0,0,0) and (0,0,0,1,0,0) compared with
the word lists of cert_W.json and of the non-special-vector words of
cert_member.json (indep_member.json)."""
import itertools
import json
import os

E1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
OUT = os.path.dirname(os.path.abspath(__file__))

d = json.load(open(os.path.join(E1, 'cert_W.json')))
bases = d['bases']


def norm(k):
    return tuple((t - k[0]) % 6 for t in k)


rays = [norm(r) for B in bases for r in B]
assert len(set(rays)) == 18
rid = {r: i for i, r in enumerate(rays)}

group = []
for perm in itertools.permutations(range(3)):
    for d1 in range(6):
        for d2 in range(6):
            for conj in (False, True):
                ph = (0, d1, d2)
                group.append((perm, ph, conj))
assert len(group) == 432


def act(g, k):
    perm, ph, conj = g
    kk = [(-t) % 6 if conj else t for t in k]
    return norm(tuple((ph[i] + kk[perm[i]]) % 6 for i in range(3)))


words = list(itertools.product(range(3), repeat=6))
widx = {w: i for i, w in enumerate(words)}
stab = []
for g in group:
    img = [act(g, r) for r in rays]
    if not all(r in rid for r in img):
        continue
    # ray permutation
    rp = [rid[r] for r in img]
    # basis permutation: basis x -> basis of image of its rays
    bp = []
    okb = True
    for x in range(6):
        bs = set(rp[3 * x + o] // 3 for o in range(3))
        if len(bs) != 1:
            okb = False
            break
        bp.append(bs.pop())
    assert okb
    stab.append((g, rp, bp))
print('stabilizer size in the 432-group:', len(stab))


def word_image(rp, bp, w):
    out = [None] * 6
    for x in range(6):
        r = rp[3 * x + w[x]]
        out[r // 3] = r % 3
    return tuple(out)


wperms = set()
for g, rp, bp in stab:
    wperms.add(tuple(widx[word_image(rp, bp, w)] for w in words))
print('distinct word permutations:', len(wperms))
# orbits
seen = set()
orbits = []
for w in words:
    if w in seen:
        continue
    orb = set()
    for g, rp, bp in stab:
        orb.add(word_image(rp, bp, w))
    seen |= orb
    orbits.append(sorted(orb))
sizes = {}
for o in orbits:
    sizes[len(o)] = sizes.get(len(o), 0) + 1
print('number of word orbits:', len(orbits), 'size histogram:', sizes)


def orbit_of(w):
    return sorted(set(word_image(rp, bp, tuple(w)) for g, rp, bp in stab))


o0 = orbit_of((0, 0, 0, 0, 0, 0))
o4 = orbit_of((0, 0, 0, 1, 0, 0))
certW_words = sorted(tuple(t['word']) for t in d['tight'])
print('orbit of (0,0,0,0,0,0): size %d; equals cert_W words: %s' % (len(o0), o0 == certW_words))
im = json.load(open(os.path.join(OUT, 'indep_member.json')))
ns = sorted(tuple(w) for w in im['words_with_nonspecial_vectors'])
print('orbit of (0,0,0,1,0,0): size %d; equals words using non-special vectors in cert_member: %s' % (len(o4), o4 == ns))
json.dump({'stabilizer_size_in_432_group': len(stab), 'distinct_word_permutations': len(wperms),
           'n_word_orbits': len(orbits), 'orbit_size_histogram': sizes,
           'orbit_000000': [list(w) for w in o0], 'orbit_000000_equals_certW_words': o0 == certW_words,
           'orbit_000100': [list(w) for w in o4], 'orbit_000100_equals_nonspecial_member_words': o4 == ns},
          open(os.path.join(OUT, 'orbits.json'), 'w'), indent=1)
