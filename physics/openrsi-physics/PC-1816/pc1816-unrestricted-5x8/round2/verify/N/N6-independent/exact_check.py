#!/usr/bin/env python3
"""Independent EXACT re-check for claim N6 (E57 seven-basis orbits).
Written from scratch (only the input JSON files of track N are read).

Arithmetic: Q(sqrt(-3)) with elements x + y*s, s^2 = -3, stored as integer
pairs after clearing denominators (positive rescalings only).  E57 values:
0 and the 6th roots of unity exp(2 pi i k/6) = (cos, sin): scaled by 2 they are
2, 1+s, -1+s, -2, -1-s, 1-s.

1. Library: rays = nonzero vectors of product(vals, repeat=3) up to scalars,
   first representative kept, proportionality tested by Cauchy-Schwarz
   equality |<u,v>|^2 = <u,u><v,v> (exact).  Bases = pairwise orthogonal
   triples i<j<k in lexicographic order (same convention as track N /
   search/library_sweep.py, which only fixes the indexing).
2. Orbits: monomial group (coordinate permutations x diagonal 6th-root phases
   x optional complex conjugation) acting on bases; Burnside count of orbits of
   7-subsets; canonical forms of the 644 representatives (pairwise distinct?).
3. Certificates: for each (idx, words w_j, H_j): H_j Hermitian; for every ray a
   of w_j, K = P H_j P with P = <a,a> I - a a^dag is PSD (all 7 principal
   minors >= 0)  <=>  H_j PSD on a^perp; S = -sum_j H_j positive definite via
   the characteristic-polynomial test e1, e2, e3 > 0 (all roots real).
Usage: exact_check.py wcerts_e57_seven.json classify_e57_seven.jsonl supports.jsonl jobs_e57_seven.json out.json
"""
import itertools
import json
import sys
import time
from fractions import Fraction
from math import gcd


# ---------- integer Z[s]-pairs (x + y s), s^2 = -3 ----------
def mul(a, b):
    return (a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def cj(a):
    return (a[0], -a[1])


ZERO = (0, 0)


def ip(u, v):  # <u, v> = sum conj(u_i) v_i
    r = ZERO
    for a, b in zip(u, v):
        r = add(r, mul(cj(a), b))
    return r


def norm2(z):  # |z|^2 = x^2 + 3 y^2 (real integer)
    return z[0] * z[0] + 3 * z[1] * z[1]


VALS = [ZERO, (2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]   # 2*exp(2 pi i k/6), k=0..5


def build_library():
    rays = []
    for v in itertools.product(VALS, repeat=3):
        if all(c == ZERO for c in v):
            continue
        nv = sum(norm2(c) for c in v)
        dup = False
        for r in rays:
            z = ip(r, v)
            assert z[1] == 0 or True
            if norm2(z) == nv * sum(norm2(c) for c in r):
                dup = True
                break
        if not dup:
            rays.append(tuple(v))
    n = len(rays)
    orth = [[ip(rays[i], rays[j]) == ZERO for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    return rays, bases


def ray_index(rays, v):
    nv = sum(norm2(c) for c in v)
    for t, r in enumerate(rays):
        if norm2(ip(r, v)) == nv * sum(norm2(c) for c in r):
            return t
    raise ValueError('not a ray')


def symmetry_perms(rays, bases):
    phases = VALS[1:]
    bidx = {frozenset(b): t for t, b in enumerate(bases)}
    perms = set()
    for p in itertools.permutations(range(3)):
        for d in itertools.product(range(6), repeat=3):
            for conj in (False, True):
                rmap = []
                for r in rays:
                    v = [r[p[i]] for i in range(3)]
                    if conj:
                        v = [cj(c) for c in v]
                    v = [mul(phases[d[i]], v[i]) for i in range(3)]
                    rmap.append(ray_index(rays, v))
                bp = tuple(bidx[frozenset(rmap[q] for q in b)] for b in bases)
                perms.add(bp)
    return sorted(perms)


def burnside_k_subsets(perms, n, k):
    tot = 0
    for p in perms:
        seen = [False] * n
        cyc = []
        for i in range(n):
            if not seen[i]:
                L = 0
                j = i
                while not seen[j]:
                    seen[j] = True
                    j = p[j]
                    L += 1
                cyc.append(L)
        poly = [1] + [0] * k
        for L in cyc:
            new = poly[:]
            for e in range(k + 1 - L):
                new[e + L] += poly[e]
            poly = new
        tot += poly[k]
    assert tot % len(perms) == 0
    return tot // len(perms)


def canon(perms, idx):
    return min(tuple(sorted(p[i] for i in idx)) for p in perms)


# ---------- certificate checks ----------
def h_entry_frac(p, q):
    """p + q*omega with omega = (-1 + s)/2  ->  (p - q/2) + (q/2) s  as Fractions."""
    p, q = Fraction(p), Fraction(q)
    return (p - q / 2, q / 2)


def lcm(a, b):
    return a * b // gcd(a, b)


def int_matrix(Hf):
    D = 1
    for row in Hf:
        for z in row:
            D = lcm(D, z[0].denominator)
            D = lcm(D, z[1].denominator)
    return [[(int(z[0] * D), int(z[1] * D)) for z in row] for row in Hf]


def matmul(A, B):
    return [[(lambda i, j: _dot(A, B, i, j))(i, j) for j in range(3)] for i in range(3)]


def _dot(A, B, i, j):
    r = ZERO
    for k in range(3):
        r = add(r, mul(A[i][k], B[k][j]))
    return r


def proj_perp(a):
    na = sum(norm2(c) for c in a)
    P = [[sub((na, 0) if i == j else ZERO, mul(a[i], cj(a[j]))) for j in range(3)] for i in range(3)]
    return P


def det2(M, i, j):
    return sub(mul(M[i][i], M[j][j]), mul(M[i][j], M[j][i]))


def det3(M):
    t1 = mul(M[0][0], sub(mul(M[1][1], M[2][2]), mul(M[1][2], M[2][1])))
    t2 = mul(M[0][1], sub(mul(M[1][0], M[2][2]), mul(M[1][2], M[2][0])))
    t3 = mul(M[0][2], sub(mul(M[1][0], M[2][1]), mul(M[1][1], M[2][0])))
    return add(sub(t1, t2), t3)


def psd_principal(M):
    vals = [M[0][0], M[1][1], M[2][2], det2(M, 0, 1), det2(M, 0, 2), det2(M, 1, 2), det3(M)]
    for v in vals:
        if v[1] != 0:
            return False, 'nonreal minor'
        if v[0] < 0:
            return False, 'negative minor'
    return True, ''


def check_cert(c, rays, bases):
    idx = c['idx']
    m = len(idx)
    if c['lib'] != 'e57' or m != 7 or len(set(idx)) != 7:
        return False, 'bad header'
    al = [[rays[t] for t in bases[b]] for b in idx]
    for B in al:
        for i in range(3):
            for j in range(i + 1, 3):
                if ip(B[i], B[j]) != ZERO:
                    return False, 'basis not orthogonal'
    if len(c['words']) != len(c['H']) or not c['words']:
        return False, 'len mismatch'
    S = [[(Fraction(0), Fraction(0)) for _ in range(3)] for _ in range(3)]
    Pcache = {}
    for w, Hs in zip(c['words'], c['H']):
        if len(w) != m or any(o not in (0, 1, 2) for o in w):
            return False, 'bad word'
        Hf = [[h_entry_frac(p, q) for p, q in row] for row in Hs]
        for i in range(3):
            for j in range(3):
                if Hf[i][j] != (Hf[j][i][0], -Hf[j][i][1]):
                    return False, 'not Hermitian'
                S[i][j] = (S[i][j][0] - Hf[i][j][0], S[i][j][1] - Hf[i][j][1])
        Hi = int_matrix(Hf)
        for x in range(m):
            key = (x, w[x])
            if key not in Pcache:
                Pcache[key] = proj_perp(al[x][w[x]])
            P = Pcache[key]
            K = matmul(matmul(P, Hi), P)
            ok, why = psd_principal(K)
            if not ok:
                return False, 'H not PSD on a^perp (%s) word %s setting %d' % (why, w, x)
    # S positive definite: e1, e2, e3 > 0 (exact Fractions)
    Si = int_matrix(S)
    e1 = add(add(Si[0][0], Si[1][1]), Si[2][2])
    e2 = add(add(det2(Si, 0, 1), det2(Si, 0, 2)), det2(Si, 1, 2))
    e3 = det3(Si)
    for e in (e1, e2, e3):
        if e[1] != 0 or e[0] <= 0:
            return False, '-sum H not PD'
    return True, 'ok'


def main():
    certf, clsf, supf, jobsf, outf = sys.argv[1:6]
    t0 = time.time()
    rays, bases = build_library()
    out = {'n_rays': len(rays), 'n_bases': len(bases)}
    print('rays', len(rays), 'bases', len(bases), flush=True)
    perms = symmetry_perms(rays, bases)
    out['group_order_on_bases'] = len(perms)
    norb = burnside_k_subsets(perms, len(bases), 7)
    out['burnside_7subset_orbits'] = norb
    jobs = json.load(open(jobsf))
    reps = [tuple(j['idx']) for j in jobs]
    can = [canon(perms, r) for r in reps]
    out['n_reps'] = len(reps)
    out['reps_pairwise_inequivalent'] = len(set(can)) == len(can)
    print('group', len(perms), 'orbits', norb, 'reps', len(reps), 'distinct canon', len(set(can)), flush=True)
    # classification counts
    cls = [json.loads(l) for l in open(clsf) if l.strip()]
    sup = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(supf) if l.strip()}
    final = {}
    for r in cls:
        r2 = sup.get(tuple(r['idx']), r)
        final[tuple(r['idx'])] = r2['W']
    from collections import Counter
    out['classify_counts'] = dict(Counter(final.values()))
    out['classify_n'] = len(final)
    out['classify_set_equals_reps'] = set(final) == set(reps)
    print('classes', out['classify_counts'], flush=True)
    # certificates
    data = json.load(open(certf))
    certs = data['certificates'] if isinstance(data, dict) else data
    out['n_certs'] = len(certs)
    cidx = [tuple(c['idx']) for c in certs]
    out['cert_idx_distinct'] = len(set(cidx)) == len(cidx)
    out['cert_idx_subset_of_reps'] = set(cidx) <= set(reps)
    empty_cls = {k for k, v in final.items() if v == 'empty'}
    out['cert_set_equals_classified_empty'] = set(cidx) == empty_cls
    out['n_classified_empty'] = len(empty_cls)
    nok = 0
    fails = []
    nwords = []
    for t, c in enumerate(certs):
        ok, why = check_cert(c, rays, bases)
        nwords.append(len(c['words']))
        if ok:
            nok += 1
        else:
            fails.append({'idx': c['idx'], 'why': why})
        if (t + 1) % 50 == 0:
            print('checked', t + 1, 'ok', nok, '%.1fs' % (time.time() - t0), flush=True)
    out['certs_verified'] = nok
    out['cert_failures'] = fails
    out['words_per_cert_min_max'] = [min(nwords), max(nwords)]
    out['time_s'] = round(time.time() - t0, 1)
    json.dump(out, open(outf, 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'cert_failures'}), flush=True)
    print('failures', len(fails), flush=True)


if __name__ == '__main__':
    main()
