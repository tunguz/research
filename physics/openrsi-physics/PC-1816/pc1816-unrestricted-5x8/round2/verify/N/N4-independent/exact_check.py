#!/usr/bin/env python3
"""Independent EXACT re-check (verifier N4) of track N's W-emptiness certificates.

Independent of track N's verify_wempty.py: a single number field
K = Q(sqrt3)(i) is used for every library (element = (x, y) meaning x + i*y with
x, y in Q(sqrt3), each stored as (p, q) = p + q*sqrt3 with Fractions);
rays are canonicalised by dividing by the first nonzero coordinate (hash
lookup) instead of pairwise proportionality tests; "H is PSD on a^perp" is
tested as "P H P is PSD" with P = |a|^2 I - a a^dag (all principal minors >= 0)
instead of a 2x2 compression; -sum H > 0 via leading principal minors.

Library order is validated against round one's float library
(search/library_sweep.library + bases_of): same number of rays, same rank-one
projectors index by index (to 1e-12), identical basis triples.

Usage: python -B exact_check.py WCERTS.json OUT.json [--part k --nparts n]
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as F

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'

# ---------- Q(sqrt3) ----------
Z = (F(0), F(0))
ONE = (F(1), F(0))


def radd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def rsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def rmul(x, y):
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def rinv(x):
    n = x[0] * x[0] - 3 * x[1] * x[1]
    assert n != 0
    return (x[0] / n, -x[1] / n)


def rsign(x):
    p, q = x
    if q == 0:
        return (p > 0) - (p < 0)
    if p == 0:
        return (q > 0) - (q < 0)
    if p > 0 and q > 0:
        return 1
    if p < 0 and q < 0:
        return -1
    d = p * p - 3 * q * q          # p, q of opposite signs
    s = (d > 0) - (d < 0)
    return s if p > 0 else -s


def rfloat(x):
    return float(x[0]) + float(x[1]) * 3 ** 0.5


# ---------- K = Q(sqrt3)(i) ----------
CZ = (Z, Z)
CONE = (ONE, Z)


def cadd(a, b):
    return (radd(a[0], b[0]), radd(a[1], b[1]))


def csub(a, b):
    return (rsub(a[0], b[0]), rsub(a[1], b[1]))


def cmul(a, b):
    return (rsub(rmul(a[0], b[0]), rmul(a[1], b[1])), radd(rmul(a[0], b[1]), rmul(a[1], b[0])))


def cconj(a):
    return (a[0], (-a[1][0], -a[1][1]))


def ciszero(a):
    return a[0] == Z and a[1] == Z


def cinv(a):
    n = radd(rmul(a[0], a[0]), rmul(a[1], a[1]))
    ni = rinv(n)
    c = cconj(a)
    return (rmul(c[0], ni), rmul(c[1], ni))


def cfloat(a):
    return complex(rfloat(a[0]), rfloat(a[1]))


def C(re_p=0, re_q=0, im_p=0, im_q=0):
    return ((F(re_p), F(re_q)), (F(im_p), F(im_q)))


H2 = F(1, 2)


def lib_vals(lib):
    if lib == 'e57':     # exp(2 pi i k/6), k = 0..5
        return [CZ, C(1), C(H2, 0, 0, H2), C(-H2, 0, 0, H2), C(-1), C(-H2, 0, 0, -H2), C(H2, 0, 0, -H2)]
    if lib == 'u12':     # exp(2 pi i k/12) = cos(pi k/6) + i sin(pi k/6)
        cs = [C(1), C(0, H2), C(H2), C(0), C(-H2), C(0, -H2), C(-1), C(0, -H2), C(-H2), C(0), C(H2), C(0, H2)]
        sn = [C(0), C(H2), C(0, H2), C(1), C(0, H2), C(H2), C(0), C(-H2), C(0, -H2), C(-1), C(0, -H2), C(-H2)]
        out = [CZ]
        for c, s in zip(cs, sn):
            out.append((c[0], s[0]))     # real part c, imaginary part s (both real)
        return out
    if lib == 'gauss2':
        return [C(0), C(1), C(-1), C(0, 0, 1), C(0, 0, -1), C(1, 0, 1), C(1, 0, -1), C(-1, 0, 1), C(-1, 0, -1)]
    if lib == 'real2':
        return [C(0), C(1), C(-1), C(2), C(-2)]
    raise ValueError(lib)


def herm(u, v):
    s = CZ
    for a, b in zip(u, v):
        s = cadd(s, cmul(cconj(a), b))
    return s


def canon(v):
    for k in range(3):
        if not ciszero(v[k]):
            inv = cinv(v[k])
            return tuple(cmul(x, inv) for x in v)
    return None


_LIB = {}


def library(lib):
    if lib in _LIB:
        return _LIB[lib]
    vals = lib_vals(lib)
    seen = set()
    rays = []
    for v in itertools.product(vals, repeat=3):
        c = canon(v)
        if c is None:
            continue
        if c in seen:
            continue
        seen.add(c)
        rays.append(list(v))
    import numpy as np
    R = np.array([[cfloat(x) for x in r] for r in rays])
    Gm = np.abs(R.conj() @ R.T)
    n = len(rays)
    orth = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if Gm[i, j] < 1e-6:                      # candidate; confirm exactly
                ok = ciszero(herm(rays[i], rays[j]))
                assert ok, ('float-orthogonal but not exactly', lib, i, j)
                orth[i][j] = orth[j][i] = True
            else:
                assert Gm[i, j] > 1e-3               # robustly nonzero
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    _LIB[lib] = (rays, bases)
    return rays, bases


def crosscheck_round_one(lib):
    """Compare with round one's float library definitions (search/library_sweep)."""
    import numpy as np
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import library_sweep as LS
    fr = LS.library(lib)
    fb = LS.bases_of(fr)
    rays, bases = library(lib)
    assert len(fr) == len(rays), (lib, len(fr), len(rays))
    for a, b in zip(fr, rays):
        b = np.array([cfloat(x) for x in b])
        b = b / np.linalg.norm(b)
        Pa = np.outer(a, a.conj())
        Pb = np.outer(b, b.conj())
        assert np.abs(Pa - Pb).max() < 1e-12
    assert [tuple(t) for t in fb] == [tuple(t) for t in bases], lib
    return len(rays), len(bases)


def h_entry(lib, p, q):
    p, q = F(p), F(q)
    if lib == 'e57':          # p + q*omega, omega = -1/2 + i*sqrt3/2
        return ((p - q / 2, F(0)), (F(0), q / 2))
    if lib in ('real2', 'gauss2', 'u12'):     # p + q*i
        return ((p, F(0)), (q, F(0)))
    raise ValueError(lib)


def matmul(A, B):
    return [[cadd(cadd(cmul(A[i][0], B[0][j]), cmul(A[i][1], B[1][j])), cmul(A[i][2], B[2][j]))
             for j in range(3)] for i in range(3)]


def is_real(a):
    return a[1] == Z


def det3(M):
    t1 = cmul(M[0][0], csub(cmul(M[1][1], M[2][2]), cmul(M[1][2], M[2][1])))
    t2 = cmul(M[0][1], csub(cmul(M[1][0], M[2][2]), cmul(M[1][2], M[2][0])))
    t3 = cmul(M[0][2], csub(cmul(M[1][0], M[2][1]), cmul(M[1][1], M[2][0])))
    return cadd(csub(t1, t2), t3)


def psd_all_minors(M):
    """M Hermitian 3x3 over K: PSD iff all principal minors >= 0."""
    for i in range(3):
        assert is_real(M[i][i])
        if rsign(M[i][i][0]) < 0:
            return False
    for i, j in ((0, 1), (0, 2), (1, 2)):
        d = csub(cmul(M[i][i], M[j][j]), cmul(M[i][j], M[j][i]))
        assert is_real(d)
        if rsign(d[0]) < 0:
            return False
    d = det3(M)
    assert is_real(d)
    return rsign(d[0]) >= 0


def proj_perp(a):
    """P = (a^dag a) I - a a^dag  (positive multiple of the projector onto a^perp)."""
    n = herm(a, a)
    return [[csub(n if i == j else CZ, cmul(a[i], cconj(a[j]))) for j in range(3)] for i in range(3)]


def check_cert(c):
    lib, idx = c['lib'], c['idx']
    rays, bases = library(lib)
    m = len(idx)
    if len(set(idx)) != m or not all(0 <= b < len(bases) for b in idx):
        return False, 'bad idx'
    al = [[rays[k] for k in bases[b]] for b in idx]
    for Bs in al:                       # each Alice setting an orthogonal basis
        for i in range(3):
            for j in range(i + 1, 3):
                if not ciszero(herm(Bs[i], Bs[j])):
                    return False, 'basis not orthogonal'
    Pcache = {}
    S = [[CZ] * 3 for _ in range(3)]
    if len(c['words']) != len(c['H']) or not c['words']:
        return False, 'words/H mismatch'
    for w, Hs in zip(c['words'], c['H']):
        if len(w) != m or any(o not in (0, 1, 2) for o in w):
            return False, 'bad word'
        H = [[h_entry(lib, p, q) for p, q in row] for row in Hs]
        for i in range(3):
            for j in range(3):
                if H[i][j] != cconj(H[j][i]):
                    return False, 'H not Hermitian'
                S[i][j] = csub(S[i][j], H[i][j])
        for x in range(m):
            key = (x, w[x])
            if key not in Pcache:
                Pcache[key] = proj_perp(al[x][w[x]])
            P = Pcache[key]
            M = matmul(matmul(P, H), P)
            if not psd_all_minors(M):
                return False, 'H not PSD on a^perp (word %s, setting %d)' % (w, x)
    # -sum H positive definite: leading principal minors > 0
    m1 = S[0][0]
    m2 = csub(cmul(S[0][0], S[1][1]), cmul(S[0][1], S[1][0]))
    m3 = det3(S)
    for mm in (m1, m2, m3):
        if not is_real(mm) or rsign(mm[0]) <= 0:
            return False, '-sum H not positive definite'
    return True, 'ok'


def main():
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    fn, out = sys.argv[1], sys.argv[2]
    part, nparts = 0, 1
    if '--part' in sys.argv:
        part = int(sys.argv[sys.argv.index('--part') + 1])
        nparts = int(sys.argv[sys.argv.index('--nparts') + 1])
    t0 = time.time()
    libinfo = {}
    for lib in ('e57', 'real2', 'gauss2', 'u12'):
        libinfo[lib] = crosscheck_round_one(lib)
        print('library', lib, 'rays/bases', libinfo[lib], 'matches round one', '%.1fs' % (time.time() - t0), flush=True)
    data = json.load(open(fn))
    certs = data['certificates'] if isinstance(data, dict) else data
    res = []
    for n, c in enumerate(certs):
        if n % nparts != part:
            continue
        ok, why = check_cert(c)
        res.append({'lib': c['lib'], 'idx': c['idx'], 'ok': ok, 'why': why, 'nwords': len(c['words'])})
        if len(res) % 200 == 0:
            print(len(res), 'checked', sum(r['ok'] for r in res), 'ok', '%.0fs' % (time.time() - t0), flush=True)
    json.dump({'input': fn, 'part': part, 'nparts': nparts, 'library_rays_bases': libinfo,
               'n': len(res), 'n_ok': sum(r['ok'] for r in res), 'results': res,
               'time_s': time.time() - t0}, open(out, 'w'))
    print('done', len(res), 'checked', sum(r['ok'] for r in res), 'ok', '%.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
