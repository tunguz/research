"""Exact Round 44 replay for fixed Alice. Run with standard-library Python 3.9+."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

from generate import (D, Z, axes, bar, cabello_alice, canonical, construct, indices,
                      inner, mul, plane, signature, signatures)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def abs2(z):
    return z[0]**2+3*z[1]**2


def bilinear(h, u, v):
    """u* H v for H specified by diagonal and upper triangle."""
    total = [0, 0]
    def add(i, j, z):
        x, y = mul(bar(u[i]), mul(z, v[j]))
        total[0] += x
        total[1] += y
    for i in D:
        add(i, i, (h[i], 0))
    for l, (i, j) in enumerate(combinations(D, 2)):
        z = h[3+2*l], h[4+2*l]
        add(i, j, z)
        add(j, i, bar(z))
    return tuple(total)


def compression(u, v):
    units = [tuple(int(l == j) for l in range(9)) for j in range(9)]
    def coeff(a, b):
        return tuple(zip(*(bilinear(h, a, b) for h in units)))
    a, ai = coeff(u, u)
    b, bi = coeff(v, v)
    check(not any(ai+bi), "nonreal diagonal")
    return a, b, *coeff(u, v)


def dot(row, h):
    return sum(a*b for a, b in zip(row, h))


def positive(h, form, strict):
    a, b, c, d = (dot(r, h) for r in form)
    determinant = a*b-c*c-3*d*d
    return min(a, b, determinant) >= int(strict)


def directions():
    """Control from Alice alone. Round 43 masks and the public Bob data are not used."""
    alice = cabello_alice()
    flat = [u for s in alice for u in s]
    check(len(flat) == len(set(flat)) == 15, "Alice fingerprint")
    sigs = signatures(flat)
    check(Counter(bin(m).count("1") for m in sigs) == {0: 1, 1: 15, 2: 51, 3: 18},
          "incorrect zero-signature histogram")
    for m, v in sigs.items():
        check(signature(flat, v) == m, "inaccurate incident ray")
    # Repetition of a ray up to a nonreal phase duplicates exactly its zero bit.
    duplicate = flat + [tuple(mul((1, 1), z) for z in flat[0])]
    check(set(signatures(duplicate)) == {m | ((m & 1) << 15) for m in sigs},
          "repeated-neighbour handling")
    lines = [v for m, v in sigs.items() if m and m & (m-1)]
    check(len(lines) == len(set(lines)) == 69, "incorrect line count")
    frames, masks, n, chosen = construct(alice)
    check(n == 243 and len(frames) == 158, "unexpected projective library")
    check(all(len(set(f)) == 3 and all(inner(u, v) == Z for u, v in combinations(f, 2))
              for f in frames), "nonorthogonal candidate")
    check(sum(set(f) <= set(lines) for f in frames) == 14, "all-special basis count")
    check(chosen and len(chosen) == 9 and chosen == [j for j, m in enumerate(masks) if m],
          "expected nine useful frames")
    bob = [frames[j] for j in chosen]
    check(len(set(flat).union(*bob)) == 33, "33-ray fingerprint")
    # Identification only after the search has finished. Check the phase
    # labels of the unordered recovered bases against the Cabello formula.
    standard = set()
    for i, j in combinations(D, 2):
        for phase in ((2, 0), (-1, 1), (-1, -1)):
            pair = [axes()[3-i-j]]
            for sign in (1,-1):
                ray = [Z]*3
                ray[i] = (2, 0)
                ray[j] = tuple(sign*z for z in phase)
                pair.append(canonical(ray))
            standard.add(frozenset(pair))
    check(set(map(frozenset, bob)) == standard, "Cabello phase fingerprint")
    words = list(product(*alice))
    # Cross-check each word directly, independently of the generator's bit sets.
    private = []
    hit = Counter()
    for j, word in enumerate(words):
        lost = [i for i, f in enumerate(bob) if all(any(inner(u, v) == Z for u in word) for v in f)]
        check(lost, "classical response survives")
        check(lost == [i for i, a in enumerate(chosen) if masks[a] >> j & 1], "word mismatch")
        if len(lost) == 1:
            private.append(word)
        hit.update(lost)
    check(sorted(hit.values()) == [50]*9 and len(private) == 72, "word fingerprint")
    check(all(sum(all(any(inner(u, v) == Z for u in word) for v in f)
                  for word in private) == 8 for f in bob), "private multiplicities")
    print("PASS 85 single-ray signatures, 158 candidate settings, 9 useful, 243 words covered")
    return flat, words, private, lines, bob


def singleton_mixtures(doc, words, forms):
    cuts = []
    for row in doc["cuts"]:
        j, h = row["word"], row["H"]
        check(type(j) is int and 0 <= j < len(words), "cut word index")
        check(len(h) == 9 and all(type(q) is int for q in h), "Hermitian encoding")
        for u in words[j]:
            check(positive([-a for a in h], forms[u], False), "invalid singleton cut")
        cuts.append(h)
    n = len(cuts)
    check(n == 36, "singleton count")
    identity = tuple(range(n))
    group = {identity}
    queue = [identity]
    for perm in doc["permutations"]:
        check(all(type(k) is int for k in perm) and sorted(perm) == list(identity),
              "mixture-index permutation")
    while queue:
        perm = queue.pop()
        for gen in doc["permutations"]:
            composed = tuple(gen[i] for i in perm)
            if composed not in group:
                group.add(composed)
                queue.append(composed)
    check(len(group) == 144, "mixture orbit size")
    def expand(seeds):
        mixed = set()
        for seed in seeds:
            check(seed and all(type(i) is int and 0 <= i < n and type(w) is int and w > 0
                               for i, w in seed), "nonpositive or invalid mixture")
            for perm in group:
                mixed.add(tuple(sum(w*cuts[perm[i]][j] for i, w in seed) for j in range(9)))
        return mixed
    old = expand(doc["mixtures"])
    new = expand(doc["additional"])
    check(len(old) == 1836 and len(doc["additional"]) == 22, "incorrect mixture counts")
    check(len(new) == 2880 and old.isdisjoint(new), "additional mixture count")
    return old, new


def forbidden(lines, flat, forms, mixtures):
    """A bit is set if that mixture is strictly positive on the whole type."""
    ls = [compression(u, u)[0] for u in lines]
    terms = [sum(1 << j for j, row in enumerate(mixtures) if dot(r, row) > 0) for r in ls]
    for u in flat:
        terms.append(sum(1 << j for j, row in enumerate(mixtures) if positive(row, forms[u], True)))
    return terms


def closures(private, lines, flat, good, count):
    """All intersections of admissible types that escape the dual tests."""
    all_forms = (1 << count)-1
    # lookup[b][mask] lists duals strictly positive on the indicated types in block b
    lookup = []
    for off in range(0, len(good), 8):
        table = [all_forms]
        for bits in good[off:off+8]:
            table += [x & bits for x in table]
        lookup.append(table)

    def possible(mask):
        common = all_forms
        for table in lookup:
            common &= table[mask & 255]
            if not common:
                return True
            mask >>= 8
        return False

    states = {(1 << len(good))-1}
    by_word = []
    for w in private:
        a = sum(1 << i for i, r in enumerate(lines) if any(inner(u, r) == Z for u in w))
        b = sum(1 << (len(lines)+i) for i, u in enumerate(flat) if u in w)
        by_word.append(a | b)
    for w in by_word:
        new = {m & w for m in states} - states
        states.update(m for m in new if possible(m))

    # The closure of a type intersection is the complete set of words admitting it.
    top = {}
    for m in states:
        word_set = sum(1 << i for i, w in enumerate(by_word) if m & w == m)
        n = bin(word_set).count("1")
        check(n <= 8, "an unseparated nine-word target remains")
        if n == 8:
            check(word_set not in top, "duplicate closed eight-word target")
            top[word_set] = m
    return top


def partitions(blocks, size):
    def rec(left, taken):
        if not left:
            yield taken
            return
        pivot = left & -left
        for words in blocks:
            if words & pivot and words & left == words:
                yield from rec(left ^ words, taken+[words])
    return list(rec((1 << size)-1, []))


def coordinate(f):
    a = set(axes()) & set(f)
    check(len(a) == 1, "a recovered basis lacks a unique axis")
    e = next(iter(a))
    k = axes().index(e)
    for v in f:
        if v != e:
            check(v[k] == Z and all(abs2(v[i]) > 0 for i in D if i != k),
                  "nonaxis columns must have both plane components")
    return k


def anisotropic(rays):
    """Produce an exact obstruction to scalar G on the six-ray sets."""
    for e in axes():
        for v in rays:
            q = tuple(Z if x != Z else y for x, y in zip(e, v))
            if all(z == Z for z in q):
                continue
            r = inner(q, q)[0]
            # 2 |e* u|² ||q||² >= 3 |q* u|² for every eligible ray
            if all(2*abs2(inner(e, u))*r >= 3*abs2(inner(q, u)) for u in rays):
                return True
    return False


def verify():
    flat, words, private, lines, bob = directions()
    forms = {u: compression(*plane(u)) for u in flat}
    doc = json.loads(Path(__file__).with_name("mixtures.json").read_text())
    old, new = singleton_mixtures(doc, words, forms)
    old_good = forbidden(lines, flat, forms, old)
    base = closures(private, lines, flat, old_good, len(old))
    check(len(base) == 4212, "earlier eight-word block count")
    new_good = forbidden(lines, flat, forms, new)
    merged = [x | (y << len(old)) for x, y in zip(old_good, new_good)]
    top = closures(private, lines, flat, merged, len(old)+len(new))
    check(len(top) == 27 and top.items() <= base.items(), "incorrect refined blocks")
    print("PASS 36 cuts,", len(old), "original and", len(new), "additional forms,",
          len(base), "->", len(top), "eight-word blocks")
    reference = {frozenset(b): coordinate(b) for b in bob}
    axes_seen = {}
    for w, m in top.items():
        check(m >> len(lines) == 0, "unexpected free plane in an eight-word target")
        group = frozenset(lines[i] for i in indices(m))
        if group in reference:
            axes_seen[w] = reference[group]
        else:
            check(len(group) == 6 and anisotropic(group), "noncanonical scalar obstruction")
    check(len(axes_seen) == 9, "wrong count of canonical blocks")
    covers = partitions(top, 72)
    check(len(covers) == 4, "incomplete or incorrect cover census")
    for cover in covers:
        check({axes_seen[w] for w in cover if w in axes_seen} == set(D),
              "partition lacks a three-axis certificate")
    counts = sorted(sum(w in axes_seen for w in c) for c in covers)
    check(counts == [3, 3, 3, 9], "wrong partition profile")
    print("PASS four partitions with", counts, "canonical blocks, each contains all three axes")
    print("PASS 18 noncanonical blocks contradict scalar G, one canonical partition remains")


if __name__ == "__main__":
    verify()
