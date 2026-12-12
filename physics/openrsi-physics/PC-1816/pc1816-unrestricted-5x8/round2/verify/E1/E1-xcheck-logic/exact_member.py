"""Standalone EXACT check of cert_member.json (standard library only), written
for the E1-xcheck audit: the numerical cvxpy test of "every word excludable at
G = I" cannot resolve words for which I lies on the boundary of C({w}) (see
boundary_probe.py), so we check the exact decompositions instead.

Field Q(sqrt(-3)): element (a, b) = a + b*sqrt(-3), a, b Fractions.
Rays (steered, as in Config): (zeta^k0, zeta^k1, zeta^k2) (scale irrelevant),
zeta = (1 + sqrt(-3))/2, exponents from the track's results.json (verified
equal to core.Engine().C.rays by gens_exact.py).
For each of the 729 words: every term vector v is nonzero and orthogonal
(sum conj(r_i) v_i = 0) to at least one ray r of the word, every weight c > 0,
and sum_t c_t v_t v_t^dag = I exactly.  Also checks the word list is complete
and reports the words whose decomposition uses a non-special vector (a vector
orthogonal to exactly one Alice ray), i.e. needs a plane generator."""
import itertools
import json
import sys
from fractions import Fraction as Fr

TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
H = Fr(1, 2)
ZETA = [(Fr(1), Fr(0)), (H, H), (-H, H), (Fr(-1), Fr(0)), (-H, -H), (H, -H)]


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - 3 * b * d, a * d + b * c)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def conj(x):
    return (x[0], -x[1])


def zero(x):
    return x[0] == 0 and x[1] == 0


def inner(u, v):
    s = (Fr(0), Fr(0))
    for a, b in zip(u, v):
        s = add(s, mul(conj(a), b))
    return s


def main():
    res = json.load(open(TR + '/results.json'))
    bases = res['configuration']['bases_sixth_root_exponents']
    cm = json.load(open(TR + '/cert_member.json'))
    assert cm['bases'] == bases, 'cert_member bases differ from results.json'
    rays = [[tuple(ZETA[k] for k in r) for r in B] for B in bases]
    allrays = [r for B in rays for r in B]
    m = len(bases)
    seen = set()
    nonspecial_words = []
    bad = []
    maxterms = 0
    for item in cm['words']:
        w = tuple(item['word'])
        seen.add(w)
        wr = [rays[x][o] for x, o in enumerate(w)]
        S = [[(Fr(0), Fr(0)) for _ in range(3)] for _ in range(3)]
        uses_plane = False
        maxterms = max(maxterms, len(item['terms']))
        for vec, cstr in item['terms']:
            v = tuple((Fr(p), Fr(q)) for p, q in vec)
            c = Fr(cstr)
            if c <= 0 or all(zero(t) for t in v):
                bad.append((w, 'nonpositive weight or zero vector'))
                continue
            if not any(zero(inner(r, v)) for r in wr):
                bad.append((w, 'term vector not orthogonal to any ray of the word'))
            ninc = sum(1 for r in allrays if zero(inner(r, v)))
            if ninc < 2:
                uses_plane = True
            for i in range(3):
                for j in range(3):
                    S[i][j] = add(S[i][j], mul((c, Fr(0)), mul(v[i], conj(v[j]))))
        for i in range(3):
            for j in range(3):
                target = (Fr(1), Fr(0)) if i == j else (Fr(0), Fr(0))
                if S[i][j] != target:
                    bad.append((w, 'sum c v v^dag != I at (%d,%d)' % (i, j)))
        if uses_plane:
            nonspecial_words.append(list(w))
    complete = seen == set(itertools.product(range(3), repeat=m))
    out = {'words_checked': len(cm['words']), 'distinct_words': len(seen), 'complete_729': complete,
           'failures': len(bad), 'failure_examples': [str(b) for b in bad[:10]], 'max_terms': maxterms,
           'words_needing_non_special_vectors': len(nonspecial_words),
           'examples_non_special': nonspecial_words[:20],
           'verdict': 'PASS' if (complete and not bad) else 'FAIL'}
    print(json.dumps(out, indent=1))
    json.dump(out, open('exact_member.json', 'w'), indent=1)
    return 0 if out['verdict'] == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())
