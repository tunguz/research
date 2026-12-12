#!/usr/bin/env python3
"""Independent exact re-check of claim C2 (track E2, any-state 7x6 exclusion).

Written from scratch for the adversarial verification; shares no code with
the track (only reads its JSONL certificate files).  Arithmetic: elements of
Q(w), w = exp(2 pi i/3), stored as pairs (a, b) = a + b w with Python ints
or Fractions (w^2 = -1 - w, conj(a + b w) = (a - b) - b w).

The E57 rays are rebuilt exactly in Z[w] in the same enumeration order as
search/library_sweep.library('e57') (product over {0} u 6th roots of unity,
first representative of each projective class), and the 22 orthonormal bases
as lexicographic triples of mutually orthogonal rays.  The float library is
imported only to confirm that the indexing agrees.

Per certified record (7 distinct bases, 7 distinct words, all 21 pairs):
  (a) for every a1 in w1, a2 in w2 (49 pairs):
        non-parallel  -> v = conj(a1 x a2), checked nonzero and orthogonal
                         to a1 and a2 exactly, and v^dag H0 v >= 0 (real);
        parallel      -> H0 restricted to a1-perp is PSD: 2x2 compression
                         on an explicit exact basis of a1-perp, diag >= 0
                         and det >= 0;
  (b) each multiplier H_w is Hermitian, its word is a valid word of the
      configuration, and H_w restricted to a-perp is PSD for all 7 rays a
      of w (same 2x2 compression test);
  (c) M = -(H0 + sum H_w) is positive definite: the coefficients
      c1 = tr M, c2 = sum of principal 2x2 minors, c3 = det M of its
      characteristic polynomial are all > 0 (exact; Hermitian => real roots).
Usage: verify_c2.py out.json file1.jsonl [file2.jsonl ...]
"""
import itertools
import json
import math
import os
import sys
from fractions import Fraction as Fr
from functools import reduce

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'


# ---------------------------------------------------------------- Q(w) ----
def mul(x, y):
    a, b = x
    c, d = y
    bd = b * d
    return (a * c - bd, a * d + b * c - bd)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def neg(x):
    return (-x[0], -x[1])


def cj(x):
    return (x[0] - x[1], -x[1])


def iszero(x):
    return x[0] == 0 and x[1] == 0


def to_c(x):
    return complex(float(x[0]) - float(x[1]) / 2, float(x[1]) * math.sqrt(3) / 2)


Z = (0, 0)


def ip(x, y):
    """<x, y> = sum conj(x_m) y_m"""
    s = Z
    for m in range(3):
        s = add(s, mul(cj(x[m]), y[m]))
    return s


def cross(x, y):
    return [sub(mul(x[1], y[2]), mul(x[2], y[1])),
            sub(mul(x[2], y[0]), mul(x[0], y[2])),
            sub(mul(x[0], y[1]), mul(x[1], y[0]))]


def qform(H, u, v):
    """u^dag H v"""
    s = Z
    for m in range(3):
        if iszero(u[m]):
            continue
        cu = cj(u[m])
        for n in range(3):
            if iszero(v[n]):
                continue
            s = add(s, mul(mul(cu, H[m][n]), v[n]))
    return s


def real_of(x):
    if x[1] != 0:
        raise ValueError('not real')
    return x[0]


# ------------------------------------------------------------- library ----
VALS = [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]   # 0, e^{2 pi i k/6}


def build_e57():
    rays, keys = [], set()
    for v in itertools.product(VALS, repeat=3):
        if all(iszero(t) for t in v):
            continue
        u = next(t for t in v if not iszero(t))
        key = tuple(mul(cj(u), t) for t in v)       # unit entries: conj = inverse
        if key in keys:
            continue
        keys.add(key)
        rays.append([tuple(t) for t in v])
    n = len(rays)
    orth = [[iszero(ip(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    return rays, bases


def crosscheck_float_library(rays, bases):
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import numpy as np
    import library_sweep as LS
    LS.init('e57')
    assert len(LS.RAYS) == len(rays), (len(LS.RAYS), len(rays))
    worst = 0.0
    for r, R in zip(rays, LS.RAYS):
        z = np.array([to_c(t) for t in r])
        z = z / np.linalg.norm(z)
        worst = max(worst, abs(abs(np.vdot(z, np.asarray(R))) - 1))
    assert worst < 1e-12, worst
    assert [tuple(b) for b in LS.BASES] == [tuple(b) for b in bases]
    return {'rays': len(rays), 'bases': len(bases), 'max_ray_mismatch': worst}


# --------------------------------------------------------------- checks ---
def decode(Hs):
    H = [[(Fr(Hs[i][j][0]), Fr(Hs[i][j][1])) for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(3):
            if H[j][i] != cj(H[i][j]):
                raise ValueError('not Hermitian')
    return H


def integerize(H):
    den = reduce(lambda a, b: a * b // math.gcd(a, b),
                 [x.denominator for row in H for e in row for x in e], 1)
    return [[(int(e[0] * den), int(e[1] * den)) for e in row] for row in H]


PLANE_CACHE = {}


def plane_basis(a):
    key = tuple(a)
    if key in PLANE_CACHE:
        return PLANE_CACHE[key]
    k = next(m for m in range(3) if not iszero(a[m]))
    i, j = [m for m in range(3) if m != k]
    e1 = [Z, Z, Z]
    e2 = [Z, Z, Z]
    e1[i] = cj(a[k]); e1[k] = neg(cj(a[i]))
    e2[j] = cj(a[k]); e2[k] = neg(cj(a[j]))
    # self-certify: orthogonal to a and linearly independent
    assert iszero(ip(a, e1)) and iszero(ip(a, e2))
    assert not iszero(sub(mul(e1[i], e2[j]), mul(e1[j], e2[i])))
    PLANE_CACHE[key] = (e1, e2)
    return e1, e2


def psd_on_perp(Hi, a):
    e1, e2 = plane_basis(a)
    b11 = real_of(qform(Hi, e1, e1))
    b22 = real_of(qform(Hi, e2, e2))
    b12 = qform(Hi, e1, e2)
    det = b11 * b22 - real_of(mul(b12, cj(b12)))
    return b11 >= 0 and b22 >= 0 and det >= 0


def parallel(a1, a2):
    g = ip(a1, a2)
    return real_of(mul(g, cj(g))) == real_of(ip(a1, a1)) * real_of(ip(a2, a2))


def charpoly_pd(M):
    c1 = add(add(M[0][0], M[1][1]), M[2][2])
    c2 = Z
    for i, j in ((0, 1), (0, 2), (1, 2)):
        c2 = add(c2, sub(mul(M[i][i], M[j][j]), mul(M[i][j], M[j][i])))
    c3 = sub(add(mul(M[0][0], sub(mul(M[1][1], M[2][2]), mul(M[1][2], M[2][1]))),
                 mul(M[0][2], sub(mul(M[1][0], M[2][1]), mul(M[1][1], M[2][0])))),
             mul(M[0][1], sub(mul(M[1][0], M[2][2]), mul(M[1][2], M[2][0]))))
    c1, c2, c3 = real_of(c1), real_of(c2), real_of(c3)
    return c1 > 0 and c2 > 0 and c3 > 0, (c1, c2, c3)


def min_eig_float(M):
    import numpy as np
    A = np.array([[to_c(M[i][j]) for j in range(3)] for i in range(3)])
    return float(np.linalg.eigvalsh((A + A.conj().T) / 2).min())


def check_record(r, rays, bases):
    idx = r['idx']
    res = {'idx': idx, 'ok': False, 'why': None}
    try:
        if r.get('lib') != 'e57':
            raise ValueError('library is not e57')
        if len(idx) != 7 or len(set(idx)) != 7 or not all(0 <= b < len(bases) for b in idx):
            raise ValueError('idx is not 7 distinct bases')
        clique = [tuple(w) for w in r['clique']]

        def valid(w):
            return len(w) == 7 and all(o in (0, 1, 2) for o in w)
        if len(clique) != 7 or len(set(clique)) != 7 or not all(valid(w) for w in clique):
            raise ValueError('clique is not 7 distinct valid words')

        def wrays(w):
            return [rays[bases[idx[x]][o]] for x, o in enumerate(w)]
        certs = {}
        for p in r['pairs']:
            if p.get('certificate'):
                certs.setdefault(frozenset((tuple(p['pair'][0]), tuple(p['pair'][1]))), []).append(p['certificate'])
        nwords, mineig, n_shared, n_perp = [], [], 0, 0
        for w1, w2 in itertools.combinations(clique, 2):
            cl = certs.get(frozenset((w1, w2)))
            if not cl:
                raise ValueError('missing certificate for pair %s %s' % (w1, w2))
            c = cl[0]
            H0 = decode(c['H0'])
            H0i = integerize(H0)
            for a1 in wrays(w1):
                for a2 in wrays(w2):
                    if parallel(a1, a2):
                        n_shared += 1
                        if not psd_on_perp(H0i, a1):
                            raise ValueError('H0 not PSD on a shared plane')
                    else:
                        n_perp += 1
                        v = [cj(t) for t in cross(a1, a2)]
                        assert not all(iszero(t) for t in v)
                        assert iszero(ip(a1, v)) and iszero(ip(a2, v))
                        if real_of(qform(H0i, v, v)) < 0:
                            raise ValueError('H0 negative on a common perpendicular')
            S = [[H0[i][j] for j in range(3)] for i in range(3)]
            for w, Hs in c['words']:
                w = tuple(w)
                if not valid(w):
                    raise ValueError('invalid multiplier word')
                H = decode(Hs)
                Hi = integerize(H)
                for a in wrays(w):
                    if not psd_on_perp(Hi, a):
                        raise ValueError('multiplier not PSD on a plane of its word')
                S = [[add(S[i][j], H[i][j]) for j in range(3)] for i in range(3)]
            M = [[neg(S[i][j]) for j in range(3)] for i in range(3)]
            pd, _ = charpoly_pd(M)
            if not pd:
                raise ValueError('-(H0 + sum H_w) not positive definite')
            nwords.append(len(c['words']))
            mineig.append(min_eig_float(M))
        res.update(ok=True, nwords_min=min(nwords), nwords_max=max(nwords),
                   distinct_words_used=None, min_eig_negsum=min(mineig),
                   n_shared_plane_checks=n_shared, n_perp_checks=n_perp)
    except Exception as e:   # noqa: BLE001
        res['why'] = '%s: %s' % (type(e).__name__, e)
    return res


def _worker(args):
    line, = args
    r = json.loads(line)
    rays, bases = build_e57()
    if r.get('err') or not r.get('all_pairs_certified'):
        return {'idx': r.get('idx'), 'skipped': True, 'flag': r.get('all_pairs_certified'), 'err': r.get('err')}
    return check_record(r, rays, bases)


def main():
    out_path = sys.argv[1]
    files = sys.argv[2:]
    rays, bases = build_e57()
    lib = crosscheck_float_library(rays, bases)
    jobs = []
    for f in files:
        for line in open(f):
            if line.strip():
                jobs.append((f, line))
    from multiprocessing import get_context
    with get_context('spawn').Pool(2) as pool:
        results = pool.map(_worker, [(l,) for _, l in jobs], chunksize=1)
    per_file = {}
    for (f, _), res in zip(jobs, results):
        res['file'] = os.path.basename(f)
        d = per_file.setdefault(os.path.basename(f), {'records': 0, 'verified': 0, 'failed': 0, 'skipped': 0})
        d['records'] += 1
        if res.get('skipped'):
            d['skipped'] += 1
        elif res['ok']:
            d['verified'] += 1
        else:
            d['failed'] += 1
    verified = [tuple(r['idx']) for r in results if not r.get('skipped') and r['ok']]
    summary = {'library': lib, 'per_file': per_file, 'verified_total': len(verified),
               'verified_distinct_idx': len(set(verified)),
               'failed': [(r['file'], r['idx'], r['why']) for r in results if not r.get('skipped') and not r['ok']],
               'nwords_range': [min([r['nwords_min'] for r in results if r.get('ok')], default=None),
                                max([r['nwords_max'] for r in results if r.get('ok')], default=None)],
               'min_eig_negsum_min': min([r['min_eig_negsum'] for r in results if r.get('ok')], default=None)}
    json.dump({'summary': summary, 'records': results}, open(out_path, 'w'), indent=1)
    print(json.dumps(summary, indent=1))


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    main()
