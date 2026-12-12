#!/usr/bin/env python3
"""Verifier C5: exact check (own arithmetic in Q(w), w = exp(2 pi i/3), as
pairs of Fractions a + b w) of the track's single-word Farkas certificates for
the nine orbits carrying the round-one near-threshold bounds (6 < lb <= 6.05).
Checks for the certified word u of each orbit:
  tr H < 0;  v^dag H v >= 0 for every special line v (common perpendicular of
  two non-parallel slot rays, own exact construction) orthogonal to a ray of u;
  H restricted to a-perp PSD (2x2 minors on an exact basis) for each ray a of u.
Also confirms that the certificate's rays agree with the own E57 construction.
Usage: exact_dead9.py OUT.json"""
import itertools
import json
import sys
from fractions import Fraction as Fr

TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors/results/'

Z = (Fr(0), Fr(0))
ONE = (Fr(1), Fr(0))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def conj(x):
    return (x[0] - x[1], -x[1])


def neg(x):
    return (-x[0], -x[1])


def iszero(x):
    return x[0] == 0 and x[1] == 0


def to_c(x):
    import cmath
    w = cmath.exp(2j * cmath.pi / 3)
    return float(x[0]) + float(x[1]) * w


def dot(u, v):          # u^dag v
    s = Z
    for a, b in zip(u, v):
        s = add(s, mul(conj(a), b))
    return s


def cross(a, b):
    return [sub(mul(a[1], b[2]), mul(a[2], b[1])), sub(mul(a[2], b[0]), mul(a[0], b[2])), sub(mul(a[0], b[1]), mul(a[1], b[0]))]


def perp(a, b):          # conj(a x b): orthogonal to a and b in the u^dag v sense
    return [conj(z) for z in cross(a, b)]


def parallel(a, b):
    return all(iszero(z) for z in cross(a, b))


def herm_form(H, v):     # v^dag H v
    s = Z
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(v[i]), H[i][j]), v[j]))
    return s


def e57_exact():
    # 6th roots of unity in Q(w): exp(2 pi i k/6), k = 0..5
    roots = [ONE, (Fr(1), Fr(1)), (Fr(0), Fr(1)), (Fr(-1), Fr(0)), (Fr(-1), Fr(-1)), (Fr(0), Fr(-1))]
    vals = [Z] + roots
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = list(v)
        if all(iszero(z) for z in v):
            continue
        if any(parallel(v, r) for r in rays):
            continue
        rays.append(v)
    n = len(rays)
    O = [[iszero(dot(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not O[i][j]:
                continue
            for k in range(j + 1, n):
                if O[i][k] and O[j][k]:
                    bases.append((i, j, k))
    return rays, bases


def parse(z):
    return (Fr(z[0]), Fr(z[1]))


def check(idx, cw, rays, bases):
    word = cw['word']
    if isinstance(word, str):
        word = json.loads(word)
    slots = [rays[i] for b in idx for i in bases[b]]
    wrays = [rays[bases[b][o]] for b, o in zip(idx, word)]
    ri_ok = [bases[b][o] for b, o in zip(idx, word)] == list(cw['ray_indices'])
    cert = cw['certificate']
    if isinstance(cert, str):
        import ast
        cert = ast.literal_eval(cert)
    H = [[parse(cert['H'][i][j]) for j in range(3)] for i in range(3)]
    herm = all(H[i][j] == conj(H[j][i]) for i in range(3) for j in range(3))
    tr = add(add(H[0][0], H[1][1]), H[2][2])
    tr_ok = tr[1] == 0 and tr[0] < 0
    # special lines
    lines = []
    for a, b in itertools.combinations(slots, 2):
        if parallel(a, b):
            continue
        p = perp(a, b)
        if not any(parallel(p, q) for q in lines):
            lines.append(p)
    hitting = [v for v in lines if any(iszero(dot(a, v)) for a in wrays)]
    minval = None
    lines_ok = True
    for v in hitting:
        q = herm_form(H, v)
        if q[1] != 0 or q[0] < 0:
            lines_ok = False
        nv = dot(v, v)[0]
        val = q[0] / nv
        minval = val if minval is None else min(minval, val)
    planes_ok = True
    for a in wrays:
        # exact basis of a-perp: two independent vectors among perp(a, e_k)
        E = [[ONE, Z, Z], [Z, ONE, Z], [Z, Z, ONE]]
        cands = [perp(a, e) for e in E]
        cands = [c for c in cands if not all(iszero(z) for z in c)]
        U = None
        for c1, c2 in itertools.combinations(cands, 2):
            if not parallel(c1, c2):
                U = (c1, c2)
                break
        m00 = herm_form(H, U[0])
        m11 = herm_form(H, U[1])
        m01 = Z
        for i in range(3):
            for j in range(3):
                m01 = add(m01, mul(mul(conj(U[0][i]), H[i][j]), U[1][j]))
        det = sub(mul(m00, m11), mul(m01, conj(m01)))
        if not (m00[1] == 0 and m11[1] == 0 and det[1] == 0 and m00[0] >= 0 and m11[0] >= 0 and det[0] >= 0):
            planes_ok = False
    return {'idx': idx, 'word': word, 'ray_indices_match_own_library': ri_ok, 'hermitian': herm,
            'trace': str(tr[0]), 'trace_negative': tr_ok, 'n_lines_total': len(lines), 'n_lines_hitting_word': len(hitting),
            'lines_nonneg_exact': lines_ok, 'min_normalized_line_value': float(minval) if minval is not None else None,
            'planes_psd_exact': planes_ok, 'certificate_valid': bool(ri_ok and herm and tr_ok and lines_ok and planes_ok)}


def main():
    rays, bases = e57_exact()
    assert len(rays) == 57 and len(bases) == 22, (len(rays), len(bases))
    r1 = [json.loads(l) for l in open(SURV + 'e57_seven.jsonl')]
    near = sorted([(r['lb'], r['idx']) for r in r1 if r.get('lb') is not None and 6 < r['lb'] <= 6.05])
    dead = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(TR + 'dead7_exact.jsonl')}
    out = []
    for lb, idx in near:
        res = check(idx, dead[tuple(idx)]['certified_word'], rays, bases)
        res['round1_lb'] = lb
        out.append(res)
        print(json.dumps(res), flush=True)
    summ = {'n': len(out), 'all_valid': all(r['certificate_valid'] for r in out), 'records': out}
    json.dump(summ, open(sys.argv[1], 'w'), indent=1)
    print('all valid:', summ['all_valid'])


if __name__ == '__main__':
    main()
