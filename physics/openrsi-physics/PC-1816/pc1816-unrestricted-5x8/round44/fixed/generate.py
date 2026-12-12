"""Exact line-incidence generator for fixed qutrit rays. No Bob data required."""
import argparse
from collections import Counter
from functools import reduce
from itertools import combinations, product
import json
from math import gcd
from operator import and_, or_
from pathlib import Path

D = range(3)
Z = (0, 0)


def mul(u, v):
    a, b = u
    c, d = v
    return a*c-3*b*d, a*d+b*c


def bar(z):
    return z[0], -z[1]


def inner(u, v):
    return tuple(map(sum, zip(*(mul(bar(x), y) for x, y in zip(u, v)))))


def canonical(v):
    """Canonical projective integral coordinates in Q(sqrt(-3))."""
    if len(v) != 3 or any(len(z) != 2 or any(type(t) is not int for t in z) for z in v):
        raise ValueError("a ray requires three integer pairs")
    t = next((bar(x) for x in v if tuple(x) != Z), None)
    if t is None:
        raise ValueError("zero vector")
    w = [mul(x, t) for x in v]
    d = gcd(*(i for z in w for i in z))
    return tuple((a//d, b//d) for a, b in w)


def perp(u, v):
    def cofactor(i, j):
        a, b = mul(u[i], v[j])
        c, d = mul(u[j], v[i])
        return a-c, d-b
    return canonical([cofactor((k+1) % 3, (k+2) % 3) for k in D])


def axes():
    return tuple(tuple((int(i == j), 0) for i in D) for j in D)


def cabello_alice():
    """Signed Fourier rays in the steered convention."""
    phases = ((2, 0), (-1, 1), (-1, -1))
    result = [axes()]
    for flip in (None, 2, 1, 0):
        result.append(tuple(canonical([tuple(x*(-1 if i == flip else 1)
                                             for x in phases[i*j % 3]) for i in D])
                            for j in (1, 0, 2)))
    return result


def plane(u):
    e = next(v for v in axes() if v != u)
    v = perp(u, e)
    return v, perp(u, v)


def indices(n):
    while n:
        yield (n & -n).bit_length()-1
        n &= n-1


def signature(alice, ray):
    return sum(1 << i for i, u in enumerate(alice) if inner(u, ray) == Z)


def signatures(alice):
    """Every possible individual zero set, with a direction witnessing it.

    alice is flat, in setting and answer order. A signature is an integer
    whose bit i is set iff the pairing with slot i vanishes. Inputs need not
    be unit vectors. Repeated rays are kept as separate slots.
    """
    slots = [canonical(u) for u in alice]
    unique = sorted(set(slots))
    if not slots:
        raise ValueError("at least one Alice ray needed")

    def find(mask, candidates):
        for v in candidates:
            if signature(slots, v) == mask:
                return canonical(v)
        raise ArithmeticError("finite avoidance argument failed")

    # The curve (1,t,t²) hits each forbidden plane at most twice.
    ans = {0: find(0, (((1, 0), (t, 0), (t*t, 0)) for t in range(2*len(unique)+1)))}
    for u in unique:
        mask = sum(1 << i for i, v in enumerate(slots) if v == u)
        a, b = plane(u)
        # Each other distinct ray forbids at most one integer parameter.
        ans[mask] = find(mask, (tuple((x+t*z, y+t*w) for (x, y), (z, w) in zip(a, b))
                                for t in range(len(unique))))
    for p, q in combinations(unique, 2):
        r = perp(p, q)
        ans[signature(slots, r)] = r
    return ans


def special(alice):
    """Map zero masks involving at least two distinct neighbours to their unique line."""
    flat = [canonical(v) for v in alice]
    return {m: r for m, r in signatures(flat).items() if len({flat[i] for i in indices(m)}) >= 2}


def library(alice):
    """All orthonormal triples with at least two special rays, as projective directions."""
    rays = sorted(special(alice).values())
    return sorted({tuple(sorted((v, w, perp(v, w))))
                   for v, w in combinations(rays, 2) if inner(v, w) == Z})


def excluded(alice, settings):
    slots = [u for measurement in alice for u in measurement]
    choices = []
    off = 0
    for frame in alice:
        choices.append(range(off, off+len(frame)))
        off += len(frame)
    words = [sum(1 << i for i in w) for w in product(*choices)]
    hits = {r: sum(1 << k for k, w in enumerate(words) if w & signature_mask)
            for r in set().union(*settings) for signature_mask in [signature(slots, r)]}
    return [reduce(and_, (hits[r] for r in frame)) for frame in settings], len(words)


def cover(masks, n):
    """Minimum set cover by exact recursive branching on a least-covered word."""
    if reduce(or_, masks, 0) != (1 << n)-1:
        return None
    by_word = [tuple(j for j, mask in enumerate(masks) if mask >> w & 1) for w in range(n)]
    best = list(range(len(masks)))

    def visit(left, taken):
        nonlocal best
        if not left:
            if len(taken) < len(best):
                best = taken
            return
        if len(taken)+1 >= len(best):
            return
        pivot = min((by_word[w] for w in indices(left)), key=len)
        for i in pivot:
            visit(left & ~masks[i], taken+[i])
    visit((1 << n)-1, [])
    return sorted(best)


def construct(alice):
    if not alice or not all(len(s) == 3 and all(inner(u, v) == Z for u, v in combinations(s, 2))
                            for s in alice):
        raise ValueError("this constructive search needs qutrit projective Alice bases")
    bases = library([v for s in alice for v in s])
    masks, n = excluded(alice, bases)
    answer = cover(masks, n)
    return bases, masks, n, answer


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--alice", type=Path, help="JSON array of settings of integer-pair rays")
    p.add_argument("--signatures", type=Path, help="write all possible single-column zero sets")
    p.add_argument("--witness", type=Path, help="write recovered directions in Round 43 convention")
    args = p.parse_args()
    alice = (cabello_alice() if not args.alice else
             [[canonical(u) for u in frame] for frame in json.loads(args.alice.read_text())])
    flat = [v for s in alice for v in s]
    sigs = signatures(flat)
    print("Zero-signature sizes", dict(sorted(Counter(bin(m).count("1") for m in sigs).items())))
    if args.signatures:
        args.signatures.write_text(json.dumps([dict(zeros=list(indices(m)), ray=sigs[m])
                                               for m in sorted(sigs)]) + "\n")
        if not args.witness:
            return
    bases, masks, n, answer = construct(alice)
    print(len(bases), "candidate settings,", n, "words, minimum library cover", answer)
    if args.witness:
        if answer is None:
            p.error("no witness in the generated library")
        def conjugate(frames):
            return [[[bar(z) for z in v] for v in s] for s in frames]
        data = dict(alice=conjugate(alice), bob=conjugate([bases[i] for i in answer]))
        args.witness.write_text(json.dumps(data)+"\n")


if __name__ == "__main__":
    main()
