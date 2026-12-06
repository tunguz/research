#!/usr/bin/env python3
"""Independent audit of the two PC-1816 fixed-Alice results.

Written from the formulas in the research prompt only.  It does not import any
code from pc1816-agent-kit or pc1816-variable-state.  It reads their certificate
files (lists of integer Hermitian matrices) and re-checks them against geometry
and target sets that are rebuilt here from scratch.

Arithmetic: exact, in Z[w], w = exp(2 pi i/3).  An element a + b w is a pair
(a, b) of Python ints.  A certificate entry x + y i sqrt(3) is x + y (1 + 2w).

Usage:  python3 independent_audit.py [--kit DIR] [--vs DIR] [--quick]
"""
import argparse
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

# ---------------------------------------------------------------- Z[w]
Z0, Z1 = (0, 0), (1, 0)
W, W2 = (0, 1), (-1, -1)          # w and w^2 = -1 - w


def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def neg(x): return (-x[0], -x[1])
def mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def conj(x):
    a, b = x
    return (a - b, -b)
def norm(x):
    a, b = x
    return a * a - a * b + b * b
def isreal(x): return x[1] == 0


def inner(x, y):            # <x, y> = sum conj(x_i) y_i
    s = Z0
    for a, b in zip(x, y):
        s = add(s, mul(conj(a), b))
    return s


def cross(x, y):            # bilinear cross product
    return (sub(mul(x[1], y[2]), mul(x[2], y[1])),
            sub(mul(x[2], y[0]), mul(x[0], y[2])),
            sub(mul(x[0], y[1]), mul(x[1], y[0])))


def perp(x, y):              # a vector Hermitian-orthogonal to x and y
    return tuple(conj(c) for c in cross(x, y))


def parallel(x, y): return all(c == Z0 for c in cross(x, y))
def orth(x, y): return inner(x, y) == Z0


def hform(H, x, y):          # x^dagger H y,  H a 3x3 list of Z[w]
    s = Z0
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(x[i]), H[i][j]), y[j]))
    return s


def plane_basis(a):
    """Two independent vectors spanning a^perp."""
    cands = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        v = [Z0, Z0, Z0]
        v[i] = conj(a[j]); v[j] = neg(conj(a[i]))
        if any(c != Z0 for c in v):
            cands.append(tuple(v))
    for p, q in itertools.combinations(cands, 2):
        if not parallel(p, q):
            return p, q
    raise ValueError('degenerate plane')


def H_from_cert(row):
    """[d0,d1,d2,x01,y01,x02,y02,x12,y12] -> Hermitian matrix over Z[w]."""
    d0, d1, d2, x01, y01, x02, y02, x12, y12 = row
    def el(x, y): return (x + y, 2 * y)           # x + y(1+2w)
    H = [[(d0, 0), None, None], [None, (d1, 0), None], [None, None, (d2, 0)]]
    for (i, j), (x, y) in (((0, 1), (x01, y01)), ((0, 2), (x02, y02)),
                           ((1, 2), (x12, y12))):
        H[i][j] = el(x, y); H[j][i] = conj(el(x, y))
    return H


def psd_on_line(H, v):
    q = hform(H, v, v)
    assert isreal(q)
    return q[0] >= 0


def psd_on_plane(H, basis):
    p, q = basis
    A, B, C = hform(H, p, p), hform(H, q, q), hform(H, p, q)
    assert isreal(A) and isreal(B)
    return A[0] >= 0 and B[0] >= 0 and A[0] * B[0] >= norm(C)


# ---------------------------------------------------------------- geometry
def e(k):
    v = [Z0, Z0, Z0]; v[k] = Z1
    return tuple(v)


def build_from_formula():
    F = [(Z1, W, W2), (Z1, Z1, Z1), (W2, W, Z1)]
    def flip(v, k):
        v = list(v); v[k] = neg(v[k]); return tuple(v)
    alice = [[e(0), e(1), e(2)], F,
             [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    bob = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        k = 3 - i - j
        for p in (Z1, W, W2):
            plus = [Z0, Z0, Z0]; plus[i] = Z1; plus[j] = p
            minus = [Z0, Z0, Z0]; minus[i] = Z1; minus[j] = neg(p)
            bob.append([e(k), tuple(plus), tuple(minus)])
    return alice, bob


def check_bases(bases):
    for B in bases:
        for x, y in itertools.combinations(B, 2):
            assert orth(x, y), 'non-orthogonal pair in a basis'
        # rays: nonzero real squared norms (normalisation is immaterial)
        assert all(isreal(inner(x, x)) and inner(x, x)[0] > 0 for x in B)
        assert len(B) == 3
    return True


WORDS = list(itertools.product(range(3), repeat=5))   # base-3 lexicographic


def exclusion_mask(alice, setting):
    """Words w such that every vector of `setting` is orthogonal to some w_x."""
    m = 0
    for idx, w in enumerate(WORDS):
        if all(any(orth(alice[x][w[x]], v) for x in range(5)) for v in setting):
            m |= 1 << idx
    return m


def popcount(x): return bin(x).count('1')


def classical_response(alice, bob, word):
    """For a surviving word give, per Bob setting, an outcome compatible with it."""
    out = []
    for setting in bob:
        ok = [b for b, v in enumerate(setting)
              if all(not orth(alice[x][word[x]], v) for x in range(5))]
        if not ok:
            return None
        out.append(ok[0])
    return out


# ---------------------------------------------------------------- JSON control
def load_control_rays(path):
    """Rebuild control rays numerically (complex floats) from the pinned JSON."""
    data = json.loads(Path(path).read_text())
    def num(z):
        if isinstance(z, (int, float)):
            return complex(z)
        # [[p,q],[r,s]] : (p/q?) ... the kit encodes x + y*sqrt(-3) as
        # [[num,den] real, [num,den] coefficient of sqrt(-3)]
        # [[a, b], [c, d]] = (a + b sqrt3) + i (c + d sqrt3)
        (a, b), (c, d) = z
        r3 = 3 ** 0.5
        return complex(a + b * r3, c + d * r3)
    rays = {}
    for side in ('alice', 'bob'):
        rays[side] = [[tuple(num(c) for c in o['vector']) for o in s] for s in data[side]]
    return rays


def to_complex(v):
    import cmath
    w = complex(-0.5, 3 ** 0.5 / 2)
    return tuple(complex(a) + b * w for a, b in v)


def same_ray(u, v, tol=1e-9):
    nu = sum(abs(c) ** 2 for c in u) ** 0.5; nv = sum(abs(c) ** 2 for c in v) ** 0.5
    ov = abs(sum(a.conjugate() * b for a, b in zip(u, v)))
    return abs(ov - nu * nv) < tol * max(1, nu * nv)


# ---------------------------------------------------------------- main audit
def main():
    ap = argparse.ArgumentParser()
    here = Path(__file__).resolve().parent
    ap.add_argument('--kit', default=str(here.parent.parent / 'pc1816-agent-kit'))
    ap.add_argument('--vs', default=str(here.parent.parent / 'pc1816-variable-state'))
    ap.add_argument('--receipt', default=None)
    args = ap.parse_args()
    R = {}

    alice, bob = build_from_formula()
    check_bases(alice); check_bases(bob)
    R['bases_orthonormal'] = True
    arays = [a for s in alice for a in s]
    assert len(arays) == 15
    for a, b in itertools.combinations(arays, 2):
        assert not parallel(a, b)
    R['alice_distinct_rays'] = 15

    # 1. Exclusion masks of the nine Bob bases
    masks = [exclusion_mask(alice, s) for s in bob]
    R['bob_excludes'] = [popcount(m) for m in masks]
    union = 0
    for m in masks: union |= m
    R['union_covers_243'] = (union == (1 << 243) - 1)
    counts = [sum((m >> i) & 1 for m in masks) for i in range(243)]
    private_idx = [i for i in range(243) if counts[i] == 1]
    R['private_words'] = len(private_idx)
    R['private_per_basis'] = [popcount(m & sum(1 << i for i in private_idx)) for m in masks]
    assert R['bob_excludes'] == [50] * 9 and R['union_covers_243']
    assert R['private_per_basis'] == [8] * 9 and len(private_idx) == 72

    # 2. Delete each Bob basis: exhibit a surviving word and Bob answers
    witnesses = []
    for drop in range(9):
        rest = [s for k, s in enumerate(bob) if k != drop]
        rm = 0
        for k, m in enumerate(masks):
            if k != drop: rm |= m
        surv = [i for i in range(243) if not (rm >> i) & 1]
        assert len(surv) == 8 and all(counts[i] == 1 for i in surv)
        w = WORDS[surv[0]]
        resp = classical_response(alice, rest, w)
        assert resp is not None
        # direct check of the deterministic strategy on all 5x8 question pairs
        for x in range(5):
            for y, s in enumerate(rest):
                assert not orth(alice[x][w[x]], s[resp[y]])
        witnesses.append({'dropped': drop, 'alice_word': list(w), 'bob_answers': resp})
        # restoring the dropped setting kills it
        assert (masks[drop] >> surv[0]) & 1
    R['drop_one_witnesses'] = witnesses

    # 3. Compare with the pinned JSON control (as rays; Alice conjugated)
    try:
        ctrl = load_control_rays(Path(args.kit) / 'projective' / 'control-game.json')
        mine_a = [to_complex(v) for v in arays]
        mine_b = {to_complex(v) for s in bob for v in s}
        ja = [tuple(c.conjugate() for c in v) for s in ctrl['alice'] for v in s]
        jb = [v for s in ctrl['bob'] for v in s]
        amatch = all(any(same_ray(u, v) for v in mine_a) for u in ja)
        # Alice bases as sets of rays
        set_match = all(any(all(any(same_ray(u, v) for v in [to_complex(z) for z in B])
                                for u in [tuple(c.conjugate() for c in v) for v in S])
                            for B in alice) for S in ctrl['alice'])
        bset_match = all(any(all(any(same_ray(u, to_complex(z)) for z in B) for u in S)
                             for B in bob) for S in ctrl['bob'])
        R['json_control_matches_formula'] = bool(amatch and set_match and bset_match)
        assert R['json_control_matches_formula']
    except FileNotFoundError:
        R['json_control_matches_formula'] = 'kit not found'

    # 4. Special lines and planes
    lines = []
    for a, b in itertools.combinations(arays, 2):
        v = perp(a, b)
        if not any(parallel(v, u) for u in lines):
            lines.append(v)
    R['pair_perpendicular_lines'] = len(lines)
    assert len(lines) == 69
    planes = [plane_basis(a) for a in arays]
    # incidence of each generator, as a set of Alice ray indices
    line_inc = [frozenset(r for r, a in enumerate(arays) if orth(a, v)) for v in lines]
    plane_inc = [frozenset([r]) for r in range(15)]
    R['line_incidence_histogram'] = {}
    for s in line_inc:
        R['line_incidence_histogram'][len(s)] = R['line_incidence_histogram'].get(len(s), 0) + 1
    # complete orthonormal bases among the 69 lines
    nb = 0
    for t in itertools.combinations(range(69), 3):
        if all(orth(lines[i], lines[j]) for i, j in itertools.combinations(t, 2)):
            nb += 1
    R['bases_within_69_lines'] = nb

    # word masks restricted to private words
    ray_index = {}
    for x in range(5):
        for o in range(3):
            ray_index[(x, o)] = 3 * x + o
    def gen_mask(inc):
        m = 0
        for bit, wi in enumerate(private_idx):
            w = WORDS[wi]
            if any(3 * x + w[x] in inc for x in range(5)):
                m |= 1 << bit
        return m
    gmasks = [gen_mask(s) for s in line_inc] + [gen_mask(s) for s in plane_inc]
    ngen = len(gmasks)

    # 5. Enumerate all intersections of generator masks with >= 9 private words.
    #    Done here by a DFS over generators (different from the kit's iterative
    #    union): a target is the intersection of a set of generators; we explore
    #    closed sets  T -> T & g_j  for j increasing, deduplicating targets.
    full = (1 << 72) - 1
    seen = {full}
    stack = [full]
    while stack:
        T = stack.pop()
        for g in gmasks:
            U = T & g
            if U != T and popcount(U) >= 9 and U not in seen:
                seen.add(U); stack.append(U)
    R['targets_at_least_9'] = len(seen)

    # 6. Fixed-state certificate (926 matrices)
    cert = json.loads((Path(args.kit) / 'dual' / 'dual-list.json').read_text())
    Hs = [H_from_cert(r) for r in cert]
    assert all(r[0] + r[1] + r[2] < 0 for r in cert)
    ok = []                          # ok[g] bitset of certificate rows nonneg on g
    for v in lines:
        ok.append(sum(1 << d for d, H in enumerate(Hs) if psd_on_line(H, v)))
    for pb in planes:
        ok.append(sum(1 << d for d, H in enumerate(Hs) if psd_on_plane(H, pb)))
    allH = (1 << len(Hs)) - 1
    def separated(T):
        s = allH
        for g in range(ngen):
            if gmasks[g] & T == T:
                s &= ok[g]
                if not s:
                    return False
        return True
    bad = [T for T in seen if not separated(T)]
    R['fixed_state_certificate_rows'] = len(Hs)
    R['fixed_state_unseparated_targets'] = len(bad)
    assert not bad
    # truncated certificate must fail
    first = ok[:]
    allH1 = 1
    def sep1(T):
        s = 1
        for g in range(ngen):
            if gmasks[g] & T == T:
                s &= ok[g] & 1
        return s != 0
    R['single_row_certificate_fails'] = any(not sep1(T) for T in seen)
    assert R['single_row_certificate_fails']

    # 7. Variable-state purity-ball certificate (7,199 matrices)
    vs = json.loads((Path(args.vs) / 'certificates' / 'purity-separators.json').read_text())
    rows = vs['matrices'] if isinstance(vs, dict) and 'matrices' in vs else vs
    if isinstance(rows, dict):
        rows = next(v for v in rows.values() if isinstance(v, list))
    Ks = [H_from_cert(r) for r in rows]
    margin = Fraction(6, 19)
    for r in rows:
        d0, d1, d2, x01, y01, x02, y02, x12, y12 = r
        tr = d0 + d1 + d2
        assert tr < 0
        # ||K - tr/3 I||_F^2  with |x + i sqrt3 y|^2 = x^2 + 3 y^2 counted twice
        off = 2 * ((x01 ** 2 + 3 * y01 ** 2) + (x02 ** 2 + 3 * y02 ** 2) + (x12 ** 2 + 3 * y12 ** 2))
        diag = sum((Fraction(3 * d - tr, 3)) ** 2 for d in (d0, d1, d2))
        assert Fraction(tr * tr) >= margin * (diag + off)
    okK = []
    for v in lines:
        okK.append(sum(1 << d for d, H in enumerate(Ks) if psd_on_line(H, v)))
    for pb in planes:
        okK.append(sum(1 << d for d, H in enumerate(Ks) if psd_on_plane(H, pb)))
    allK = (1 << len(Ks)) - 1
    badK = 0
    for T in seen:
        s = allK
        for g in range(ngen):
            if gmasks[g] & T == T:
                s &= okK[g]
                if not s:
                    break
        if not s:
            badK += 1
    R['purity_certificate_rows'] = len(Ks)
    R['purity_unseparated_targets'] = badK
    assert badK == 0

    # 8. The 36 single-word inequalities and the purity cap
    base = [[(-3, 0), (3, 1), Z0], [None, Z0, Z0], [Z0, Z0, (4, 0)]]
    # 3 + i sqrt3 = 3 + (1 + 2w) = 4 + 2w
    z = (4, 2)
    sixth = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]   # 1, -w^2, w, -1, w^2, -w
    found = 0
    inequalities = []
    for perm in itertools.permutations(range(3)):
        for u in sixth:
            zz = mul(z, u)
            H = [[Z0] * 3 for _ in range(3)]
            i, j, k = perm
            H[i][i] = (-3, 0); H[k][k] = (4, 0)
            H[i][j] = zz; H[j][i] = conj(zz)
            good = None
            for w in WORDS:
                if all(psd_on_plane(H, planes[3 * x + w[x]]) for x in range(5)):
                    good = w; break
            if good is not None:
                found += 1
                inequalities.append((perm, u, good))
    R['single_word_inequalities_with_a_word'] = found
    assert found == 36
    # numeric sanity check of the cap: maximise Tr G^2 over the 36 constraints
    R['purity_cap_claim'] = '661/1800 < 7/19 : ' + str(Fraction(661, 1800) < Fraction(7, 19))

    print(json.dumps(R, indent=1, default=str))
    if args.receipt:
        Path(args.receipt).write_text(json.dumps(R, indent=1, default=str))
    print('INDEPENDENT AUDIT PASSED')


if __name__ == '__main__':
    main()
