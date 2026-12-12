#!/usr/bin/env python3
"""Independent exact re-verification of the E2 any-state certificates (claim C2).

Written from scratch (no code from the track):
 * E57 rays rebuilt exactly in Z[w] (w = exp(2 pi i/3)), same enumeration order as
   search/library_sweep.library('e57') (product over {0, zeta^0..zeta^5}, zeta =
   exp(i pi/3) = 1 + w, dedupe up to phase keeping first occurrence); bases = all
   orthogonal triples i<j<k in lexicographic order.  Optionally cross-checked
   against the float library (--crosscheck-library).
 * Arithmetic: elements of Q(w) as pairs (a, b) = a + b w with Python integers after
   scaling every certificate matrix by the positive lcm of its denominators.
 * H >= 0 on a^perp: Gram matrix on an explicit basis {x1, x2} of a^perp
   (x = conj(a x e_k)), PSD iff trace >= 0 and det >= 0  (2x2 Hermitian).
 * Lines: v = conj(a1 x a2), checked exactly orthogonal to a1 and a2; v^dag H0 v >= 0.
 * Negative definiteness of S = H0 + sum H_w: N = -S positive definite iff the
   elementary symmetric functions e1, e2, e3 of its eigenvalues are > 0
   (trace, sum of principal 2x2 minors, det); also Gaussian-elimination pivots.
Usage: indep_verify.py OUT.json CERTFILE.jsonl [CERTFILE2.jsonl ...]
"""
import itertools
import json
import math
import sys
from fractions import Fraction as Fr

# ---------- Z[w] arithmetic: (a, b) = a + b w, w^2 = -1 - w ----------
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def cj(x): return (x[0] - x[1], -x[1])
def neg(x): return (-x[0], -x[1])
ZERO = (0, 0)
def iszero(x): return x[0] == 0 and x[1] == 0
def real(x):
    assert x[1] == 0, 'not real'
    return x[0]

ZETA = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]   # exp(i pi k/3)
VALS = [ZERO] + ZETA

def inv_unit(u):
    k = ZETA.index(u)
    return ZETA[(6 - k) % 6]

def canon(v):
    k = next(i for i in range(3) if not iszero(v[i]))
    u = inv_unit(v[k])
    return tuple(mul(u, x) for x in v)

def e57_rays():
    rays, seen = [], set()
    for v in itertools.product(VALS, repeat=3):
        if all(iszero(x) for x in v):
            continue
        c = canon(v)
        if c not in seen:
            seen.add(c); rays.append(c)
    return rays

def dot(x, y):  # x^dag y
    s = ZERO
    for i in range(3):
        s = add(s, mul(cj(x[i]), y[i]))
    return s

def cross(x, y):
    return (sub(mul(x[1], y[2]), mul(x[2], y[1])), sub(mul(x[2], y[0]), mul(x[0], y[2])),
            sub(mul(x[0], y[1]), mul(x[1], y[0])))

def bases_of(rays):
    n = len(rays)
    orth = [[iszero(dot(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    out.append((i, j, k))
    return out

def form(H, x, y):  # x^dag H y
    s = ZERO
    for i in range(3):
        if iszero(x[i]):
            continue
        t = ZERO
        for j in range(3):
            t = add(t, mul(H[i][j], y[j]))
        s = add(s, mul(cj(x[i]), t))
    return s

PERP = {}
def perp_basis(a):
    if a in PERP:
        return PERP[a]
    E = [((1, 0), ZERO, ZERO), (ZERO, (1, 0), ZERO), (ZERO, ZERO, (1, 0))]
    xs = [tuple(cj(t) for t in cross(a, e)) for e in E]
    xs = [x for x in xs if not all(iszero(t) for t in x)]
    for x1, x2 in itertools.combinations(xs, 2):
        if not all(iszero(t) for t in cross(x1, x2)):
            assert iszero(dot(a, x1)) and iszero(dot(a, x2))
            PERP[a] = (x1, x2)
            return PERP[a]
    raise RuntimeError('no perp basis')

def psd_on_perp(H, a):
    x1, x2 = perp_basis(a)
    m11 = real(form(H, x1, x1)); m22 = real(form(H, x2, x2)); m12 = form(H, x1, x2)
    m21 = form(H, x2, x1)
    assert m21 == cj(m12)
    det = m11 * m22 - real(mul(m12, m21))
    return (m11 + m22) >= 0 and det >= 0

def parse(Hs):
    """[[ [p,q] strings ]] -> (integer matrix in Z[w], positive scale D) with H = Hint / D."""
    F = [[(Fr(Hs[i][j][0]), Fr(Hs[i][j][1])) for j in range(3)] for i in range(3)]
    D = 1
    for i in range(3):
        for j in range(3):
            for t in F[i][j]:
                D = D * t.denominator // math.gcd(D, t.denominator)
    Hint = [[(int(F[i][j][0] * D), int(F[i][j][1] * D)) for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(3):
            if Hint[j][i] != cj(Hint[i][j]):
                raise ValueError('not Hermitian')
    return Hint, D

def det3(M):
    a = mul(M[0][0], sub(mul(M[1][1], M[2][2]), mul(M[1][2], M[2][1])))
    b = mul(M[0][1], sub(mul(M[1][0], M[2][2]), mul(M[1][2], M[2][0])))
    c = mul(M[0][2], sub(mul(M[1][0], M[2][1]), mul(M[1][1], M[2][0])))
    return add(sub(a, b), c)

def pd_symfun(N):
    e1 = real(N[0][0]) + real(N[1][1]) + real(N[2][2])
    e2 = sum(real(sub(mul(N[i][i], N[j][j]), mul(N[i][j], N[j][i]))) for i, j in ((0, 1), (0, 2), (1, 2)))
    e3 = real(det3(N))
    return e1 > 0 and e2 > 0 and e3 > 0

def pd_pivots(N):
    # Hermitian Gaussian elimination over Q(w) using Fractions (Schur complements)
    M = [[(Fr(N[i][j][0]), Fr(N[i][j][1])) for j in range(3)] for i in range(3)]
    def fmul(x, y):
        a, b = x; c, d = y
        return (a * c - b * d, a * d + b * c - b * d)
    for k in range(3):
        p = M[k][k]
        if p[1] != 0 or not p[0] > 0:
            return False
        for i in range(k + 1, 3):
            for j in range(k + 1, 3):
                t = fmul(M[i][k], M[k][j])
                M[i][j] = (M[i][j][0] - t[0] / p[0], M[i][j][1] - t[1] / p[0])
    return True

def main():
    out_path = sys.argv[1]
    files = sys.argv[2:]
    rays = e57_rays()
    bases = bases_of(rays)
    info = {'n_rays': len(rays), 'n_bases': len(bases)}
    if '--crosscheck-library' in files:
        files.remove('--crosscheck-library')
        import numpy as np
        sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
        import library_sweep as LS
        LS.init('e57')
        w = complex(-0.5, math.sqrt(3) / 2)
        ok = len(LS.RAYS) == len(rays) and [tuple(b) for b in LS.BASES] == bases
        for r, R in zip(rays, LS.RAYS):
            z = np.array([a + b * w for a, b in r]); z = z / np.linalg.norm(z)
            ok = ok and abs(abs(np.vdot(z, R)) - 1) < 1e-12
        info['library_crosscheck'] = bool(ok)
    print(info, flush=True)
    results = {'info': info, 'files': {}}
    for path in files:
        recs = [json.loads(l) for l in open(path) if l.strip()]
        fres = {'records': len(recs), 'verified': [], 'failed': [], 'skipped': [], 'max_words': 0, 'min_words': 10 ** 9}
        for r in recs:
            idx = tuple(r['idx'])
            if r.get('lib') != 'e57':
                fres['failed'].append([list(idx), 'lib not e57']); continue
            if r.get('err') or not r.get('all_pairs_certified'):
                fres['skipped'].append(list(idx)); continue
            why = None
            if len(idx) != 7 or len(set(idx)) != 7 or not all(0 <= b < len(bases) for b in idx):
                why = 'bad idx'
            for b in idx:
                B = [rays[i] for i in bases[b]]
                for x, y in itertools.combinations(B, 2):
                    if not iszero(dot(x, y)):
                        why = 'basis not orthogonal'
            clique = [tuple(w) for w in r['clique']]
            if len(clique) < 7 or len(set(clique)) != len(clique) or not all(len(w) == 7 and all(o in (0, 1, 2) for o in w) for w in clique):
                why = why or 'bad clique'
            def wrays(w):
                return [rays[bases[idx[x]][o]] for x, o in enumerate(w)]
            certs = {}
            for p in r['pairs']:
                certs[frozenset([tuple(p['pair'][0]), tuple(p['pair'][1])])] = p.get('certificate')
            for w1, w2 in itertools.combinations(clique, 2):
                if why:
                    break
                c = certs.get(frozenset([w1, w2]))
                if not c:
                    why = 'missing pair'; break
                H0, D0 = parse(c['H0'])
                nshared = nlines = 0
                for a in wrays(w1):
                    for b in wrays(w2):
                        cr = cross(a, b)
                        if all(iszero(t) for t in cr):
                            nshared += 1
                            if not psd_on_perp(H0, a):
                                why = 'H0 not PSD on shared plane'
                        else:
                            v = tuple(cj(t) for t in cr)
                            assert iszero(dot(a, v)) and iszero(dot(b, v))
                            nlines += 1
                            if real(form(H0, v, v)) < 0:
                                why = 'H0 negative on line'
                mats = [(H0, D0)]
                nw = len(c['words'])
                fres['max_words'] = max(fres['max_words'], nw); fres['min_words'] = min(fres['min_words'], nw)
                for w, Hs in c['words']:
                    w = tuple(w)
                    if len(w) != 7 or not all(o in (0, 1, 2) for o in w):
                        why = 'bad word'; break
                    H, D = parse(Hs)
                    for a in wrays(w):
                        if not psd_on_perp(H, a):
                            why = 'H_w not PSD on plane'; break
                    mats.append((H, D))
                if why:
                    break
                L = 1
                for _, D in mats:
                    L = L * D // math.gcd(L, D)
                S = [[ZERO] * 3 for _ in range(3)]
                for H, D in mats:
                    f = L // D
                    for i in range(3):
                        for j in range(3):
                            S[i][j] = add(S[i][j], (H[i][j][0] * f, H[i][j][1] * f))
                N = [[neg(S[i][j]) for j in range(3)] for i in range(3)]
                a1 = pd_symfun(N); a2 = pd_pivots(N)
                if a1 != a2:
                    why = 'PD tests disagree'
                elif not a1:
                    why = 'sum not negative definite'
            if why:
                fres['failed'].append([list(idx), why])
            else:
                fres['verified'].append(list(idx))
        print(path.split('/')[-1], 'records', fres['records'], 'verified', len(fres['verified']), 'failed', fres['failed'],
              'skipped', fres['skipped'], 'words/pair', fres['min_words'], fres['max_words'], flush=True)
        results['files'][path] = fres
    json.dump(results, open(out_path, 'w'), indent=1)

if __name__ == '__main__':
    main()
