"""Standalone exact checker (standard library only; written separately from
geom.py/oracle.py with a different number representation).

Numbers of Q(sqrt(-3)) are pairs (r, t) of Fractions meaning r + t*sqrt(-3)
(= r + i*sqrt(3)*t).  The six sixth roots of unity are entered directly:
z^k = (cos(k pi/3), sin(k pi/3)/sqrt(3)).  The configuration is rebuilt from
the basis exponents (cross-checked against the track's results.json), special
lines are conj(a x b) for all pairs of distinct rays (deduplicated by exact
cross product), planes are spanned by the two other rays of a basis.

For every certificate H (Hermitian, entries in Q(sqrt(-3))) the checker
recomputes its exact OK set (lines with v^dag H v >= 0, planes with PSD
compression) and requires Tr H < 0.  Every set of families.json must have all
its eligible generators (generators whose mask contains every word of the set)
inside the OK set of some certificate; then the set is not excludable by one
Bob POVM at G = I (Tr(H X) >= 0 on the cone, Tr(H I) < 0).
Usage: python3 check_certs.py families.json certs_all.json"""
import itertools
import json
import sys
from fractions import Fraction as F

H2 = F(1, 2)
ROOT6 = [(F(1), F(0)), (H2, H2), (-H2, H2), (F(-1), F(0)), (-H2, -H2), (H2, -H2)]
BASES = [[[0, 0, 0], [0, 2, 4], [0, 4, 2]], [[0, 0, 1], [0, 2, 5], [0, 4, 3]],
         [[0, 0, 2], [0, 2, 0], [0, 4, 4]], [[0, 0, 4], [0, 2, 2], [0, 4, 0]],
         [[0, 1, 0], [0, 3, 4], [0, 5, 2]], [[0, 1, 3], [0, 3, 1], [0, 5, 5]]]


def mul(p, q):
    return (p[0] * q[0] - 3 * p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def cj(p):
    return (p[0], -p[1])


ZERO = (F(0), F(0))


def inner(u, v):
    s = ZERO
    for a, b in zip(u, v):
        s = add(s, mul(cj(a), b))
    return s


def cross(u, v):
    return [sub(mul(u[1], v[2]), mul(u[2], v[1])), sub(mul(u[2], v[0]), mul(u[0], v[2])),
            sub(mul(u[0], v[1]), mul(u[1], v[0]))]


def hform(H, u, v):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(cj(u[i]), H[i][j]), v[j]))
    return s


def main():
    fams = json.load(open(sys.argv[1]))
    cj_ = json.load(open(sys.argv[2]))
    den = cj_['den']
    rays = [[ROOT6[k % 6] for k in t] for B in BASES for t in B]
    m = 6
    words = list(itertools.product(range(3), repeat=m))
    for B in range(m):
        for o1, o2 in itertools.combinations(range(3), 2):
            assert inner(rays[3 * B + o1], rays[3 * B + o2]) == ZERO
    lines = []
    for a, b in itertools.combinations(rays, 2):
        v = [cj(x) for x in cross(a, b)]
        assert any(x != ZERO for x in v)
        if not any(all(x == ZERO for x in cross(v, u)) for u in lines):
            lines.append(v)
    inc = [[s for s in range(18) if inner(rays[s], v) == ZERO] for v in lines]
    fixm = [[sum(1 << i for i, w in enumerate(words) if w[x] == o) for o in range(3)] for x in range(m)]
    masks = []
    for I in inc:
        h = 0
        for s in I:
            h |= fixm[s // 3][s % 3]
        masks.append(h)
    planes = []
    for s in range(18):
        x, o = divmod(s, 3)
        planes.append([rays[3 * x + p] for p in range(3) if p != o])
        masks.append(fixm[x][o])
    nl = len(lines)
    assert nl == 108 and len(masks) == 126 and len(set(masks)) == 126
    oks = []
    for Hraw in cj_['certs']:
        H = [[(F(Hraw[i][j][0], den), F(Hraw[i][j][1], den)) for j in range(3)] for i in range(3)]
        for i in range(3):
            assert H[i][i][1] == 0
            for j in range(3):
                assert H[j][i] == cj(H[i][j])
        assert H[0][0][0] + H[1][1][0] + H[2][2][0] < 0
        ok = 0
        for g, v in enumerate(lines):
            val = hform(H, v, v)
            assert val[1] == 0
            if val[0] >= 0:
                ok |= 1 << g
        for p, (u1, u2) in enumerate(planes):
            a = hform(H, u1, u1)[0]
            c = hform(H, u2, u2)[0]
            b = hform(H, u1, u2)
            if a >= 0 and c >= 0 and a * c - (b[0] ** 2 + 3 * b[1] ** 2) >= 0:
                ok |= 1 << (nl + p)
        oks.append(ok)
    elig_w = [0] * len(words)
    for g, mk in enumerate(masks):
        for w in range(len(words)):
            if (mk >> w) & 1:
                elig_w[w] |= 1 << g
    out = {}
    for name, sets in fams.items():
        fail = 0
        last = 0
        for s in sets:
            E = (1 << 126) - 1
            for w in s:
                E &= elig_w[w]
            if E & ~oks[last] == 0:
                continue
            for k, ok in enumerate(oks):
                if E & ~ok == 0:
                    last = k
                    break
            else:
                fail += 1
        out[name] = {'sets': len(sets), 'not_certified': fail}
        print(name, out[name], flush=True)
    allok = all(v['not_certified'] == 0 for v in out.values())
    print('certificates %d (all with Tr H < 0); ALL SETS CERTIFIED NOT EXCLUDABLE AT G = I: %s' % (len(oks), allok))


if __name__ == '__main__':
    main()
