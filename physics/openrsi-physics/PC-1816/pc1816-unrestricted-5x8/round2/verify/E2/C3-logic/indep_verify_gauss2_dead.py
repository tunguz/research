#!/usr/bin/env python3
"""Independent exact re-verification (skeptic C3-logic, track E2) of the six
gauss2 dead-word certificates in round2/e57/seven/results/gauss2_exact.jsonl.

Shares no code with the track or with the round-one verifier:
  * the gauss2 library is rebuilt in exact Gaussian-integer arithmetic
    (entries {0, +-1, +-i, +-1+-i}), rays kept in first-appearance order of
    itertools.product with exact proportionality as the ray equivalence, bases
    = exactly orthogonal triples i<j<k (same enumeration order as the archive);
    the result is compared entry-by-entry (as projective rays) against the
    float library used by the track (search/library_sweep.py), read-only;
  * the word's rays are taken from this exact library (the 'rays' field in
    the record is only compared, never trusted);
  * H is read as p + q i with Fractions, checked Hermitian, tr H < 0 exactly;
  * PSD of H on each plane a^perp is checked through an explicit exact basis
    {b1, b2} of a^perp (b1 = conj(a x e_k), b2 = conj(a x b1)) and the 2x2
    compression C = B^dag H B: C11 >= 0, C22 >= 0, det C >= 0 (exact).
Weak duality: if I = sum_a P_a with P_a >= 0 and P_a a = 0, then
tr H = sum_a tr(H P_a) >= 0; so tr H < 0 shows the word is not excludable by
any single Bob POVM at G = I (any normalisation of G = I, the test is
scale-invariant).  Also a mutation test: every certificate must FAIL when
checked against a perturbed word / perturbed H / flipped trace.
Writes indep_verify_gauss2_dead.json next to this script."""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CERTS = os.path.join(ROOT, 'round2/e57/seven/results/gauss2_exact.jsonl')


# ---------- exact Gaussian rationals as (re, im) pairs of Fractions ----------
def g(re, im=0):
    return (Fr(re), Fr(im))


def gadd(x, y): return (x[0] + y[0], x[1] + y[1])
def gsub(x, y): return (x[0] - y[0], x[1] - y[1])
def gmul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def gconj(x): return (x[0], -x[1])
def gzero(x): return x[0] == 0 and x[1] == 0


ZERO = g(0)


def ip(u, v):
    """<u, v> = sum conj(u_i) v_i."""
    s = ZERO
    for a, b in zip(u, v):
        s = gadd(s, gmul(gconj(a), b))
    return s


def proportional(u, v):
    for i, j in itertools.combinations(range(3), 2):
        if not gzero(gsub(gmul(u[i], v[j]), gmul(u[j], v[i]))):
            return False
    return True


def cross(u, v):
    return (gsub(gmul(u[1], v[2]), gmul(u[2], v[1])),
            gsub(gmul(u[2], v[0]), gmul(u[0], v[2])),
            gsub(gmul(u[0], v[1]), gmul(u[1], v[0])))


def exact_gauss2():
    vals = [g(0), g(1), g(-1), g(0, 1), g(0, -1), g(1, 1), g(1, -1), g(-1, 1), g(-1, -1)]
    rays = []
    for v in itertools.product(vals, repeat=3):
        if all(gzero(c) for c in v):
            continue
        if not any(proportional(v, r) for r in rays):
            rays.append(tuple(v))
    n = len(rays)
    orth = [[gzero(ip(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    return rays, bases


def compress_psd(H, a):
    """Exact test that H restricted to a^perp is PSD, via an explicit basis."""
    for k in range(3):
        e = [g(0)] * 3
        e[k] = g(1)
        b1 = tuple(gconj(c) for c in cross(a, e))
        if not all(gzero(c) for c in b1):
            break
    b2 = tuple(gconj(c) for c in cross(a, b1))
    assert gzero(ip(a, b1)) and gzero(ip(a, b2)) and gzero(ip(b1, b2))
    assert not all(gzero(c) for c in b2)
    B = [b1, b2]

    def Hv(v):
        return tuple(sum_g([gmul(H[i][j], v[j]) for j in range(3)]) for i in range(3))
    C = [[ip(B[r], Hv(B[s])) for s in range(2)] for r in range(2)]
    assert C[0][0][1] == 0 and C[1][1][1] == 0 and C[0][1] == gconj(C[1][0])
    det = gsub(gmul(C[0][0], C[1][1]), gmul(C[0][1], C[1][0]))
    assert det[1] == 0
    return C[0][0][0] >= 0 and C[1][1][0] >= 0 and det[0] >= 0, (C[0][0][0], C[1][1][0], det[0])


def sum_g(xs):
    s = ZERO
    for x in xs:
        s = gadd(s, x)
    return s


def check_cert(rays_w, H, trace_claim):
    """Return (ok, reason, details)."""
    for i in range(3):
        for j in range(3):
            if H[i][j] != gconj(H[j][i]):
                return False, 'not Hermitian', None
    tr = sum_g([H[i][i] for i in range(3)])
    if tr[1] != 0 or not tr[0] < 0:
        return False, 'trace not negative', None
    if trace_claim is not None and Fr(trace_claim) != tr[0]:
        return False, 'trace mismatch', None
    det = []
    for x, a in enumerate(rays_w):
        ok, d = compress_psd(H, a)
        det.append([str(t) for t in d])
        if not ok:
            return False, 'not PSD on plane of setting %d' % x, det
    return True, None, {'trace': str(tr[0]), 'compressions': det}


def main():
    rays, bases = exact_gauss2()
    out = {'n_rays': len(rays), 'n_bases': len(bases)}
    # compare with the float library (read-only import, -B so no pycache)
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import numpy as np
    import library_sweep as LS
    LS.init('gauss2')
    same = len(LS.RAYS) == len(rays) and [tuple(b) for b in LS.BASES] == bases
    if same:
        for r, f in zip(rays, LS.RAYS):
            z = np.array([complex(float(c[0]), float(c[1])) for c in r])
            z = z / np.linalg.norm(z)
            if abs(abs(np.vdot(z, f)) - 1) > 1e-12:
                same = False
                break
    out['library_matches_float_library'] = same
    recs = [json.loads(l) for l in open(CERTS) if l.strip()]
    out['records'] = len(recs)
    res = []
    for r in recs:
        idx = r['idx']
        cw = r['certified_word']
        word = cw['word']
        assert len(word) == len(idx) == 5 and all(0 <= t < 3 for t in word)
        # Alice bases exactly orthonormal-up-to-scale (mutually orthogonal rays)
        for b in idx:
            B = bases[b]
            assert all(gzero(ip(rays[i], rays[j])) for i, j in itertools.combinations(B, 2))
        ray_ids = [bases[idx[x]][word[x]] for x in range(5)]
        rays_w = [rays[i] for i in ray_ids]
        # compare with the record's 'rays' (projectively) and ray_indices
        rec_rays = [tuple(g(Fr(c[0]), Fr(c[1])) for c in v) for v in cw['rays']]
        rays_agree = all(proportional(u, v) for u, v in zip(rays_w, rec_rays))
        H = [[g(Fr(cw['certificate']['H'][i][j][0]), Fr(cw['certificate']['H'][i][j][1]))
              for j in range(3)] for i in range(3)]
        ok, why, det = check_cert(rays_w, H, cw['certificate']['trace'])
        # mutation tests: these must all fail
        muts = {}
        # (1) H checked against every other word of the configuration that is
        #     NOT in the numerically-dead list must fail for at least most; we
        #     record how many other words this same H also certifies.
        also = 0
        for w2 in itertools.product(range(3), repeat=5):
            if list(w2) == word:
                continue
            rw = [rays[bases[idx[x]][w2[x]]] for x in range(5)]
            ok2, _, _ = check_cert(rw, H, None)
            also += ok2
        muts['other_words_also_certified_by_same_H'] = also
        # (2) shift trace by + (|tr| + 1/10^6): make tr >= 0 -> must fail
        Hm = [row[:] for row in H]
        tr = sum_g([H[i][i] for i in range(3)])[0]
        Hm[0][0] = gadd(Hm[0][0], g(-tr + Fr(1, 10 ** 6)))
        muts['trace_shift_rejected'] = not check_cert(rays_w, Hm, None)[0]
        # (3) remove the margin: H - eps*Q-ish; subtract a large multiple of
        #     identity restricted test: H - 2*I should fail PSD on some plane
        Hm2 = [[gsub(H[i][j], g(2) if i == j else ZERO) for j in range(3)] for i in range(3)]
        muts['H_minus_2I_rejected'] = not check_cert(rays_w, Hm2, None)[0]
        res.append({'idx': idx, 'word': word, 'ray_ids_exact_library': ray_ids,
                    'record_ray_indices': cw.get('ray_indices'),
                    'ray_ids_match_record': ray_ids == cw.get('ray_indices'),
                    'rays_match_record': rays_agree, 'verified': ok, 'reason': why,
                    'details': det, 'mutations': muts})
        print(idx, word, 'verified' if ok else 'FAILED: %s' % why, 'ray ids match:', ray_ids == cw.get('ray_indices'),
              muts, flush=True)
    out['results'] = res
    out['verified'] = sum(1 for x in res if x['verified'])
    json.dump(out, open(os.path.join(HERE, 'indep_verify_gauss2_dead.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'results'}))


if __name__ == '__main__':
    main()
