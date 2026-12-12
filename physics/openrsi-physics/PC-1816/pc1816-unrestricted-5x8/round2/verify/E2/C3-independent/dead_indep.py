#!/usr/bin/env python3
"""Independent re-check (own code) that the 6 gauss2 leftover orbits each have
an Alice word that no Bob POVM excludes at G = I.

Model: word w = (a_1..a_5), one ray per Alice basis.  A Bob setting excludes w
at G = I iff I = sum_t X_t with X_t PSD and X_t a_t = 0, i.e. I lies in the
cone sum_t PSD(a_t-perp).  Dual (Farkas) certificate that it does not:
  H Hermitian, tr H < 0, and B_t^dag H B_t PSD for every t, where the columns
  of B_t span a_t-perp (here: the two other rays of the same library basis).

Step 1 (numerical, CVXPY + SCS, operator-norm box -I <= H <= I):
  min tr H over all 243 words of each orbit -> numerically dead words.
Step 2 (numerical, CVXPY + Clarabel): margin SDP  max s  s.t.
  B_t^dag H B_t >= s I (B_t orthonormal columns), tr H = -1, -5I <= H <= 5I.
Step 3 (EXACT): round H to Q(i) with denominator D and check, with exact
  Gaussian-rational arithmetic (fractions.Fraction), Hermiticity, tr H < 0 and
  PSD of every 2x2 matrix B_t^dag H B_t with B_t the exact Gaussian-integer
  library vectors (diagonal >= 0 and determinant >= 0), plus exact
  orthogonality of the B_t columns to a_t and their independence.
  Also checks conj(H) against the conjugated rays (steered convention).
Also re-verifies the track's own 6 certificates with this exact checker.
"""
import json
import os
import sys
import time
import itertools
from fractions import Fraction as F

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import glib

ORBITS = [[1, 9, 23, 37, 39], [1, 39, 45, 63, 68], [3, 9, 17, 19, 23],
          [3, 9, 17, 19, 24], [3, 15, 35, 38, 62], [3, 15, 36, 37, 62]]
TRACK_EXACT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/gauss2_exact.jsonl'


def cvec(g):
    return np.array([complex(x[0], x[1]) for x in g])


def word_data(orb, w):
    """For each Alice basis t: (ray a_t, [u_t, v_t]) exact Gaussian integer vectors."""
    out = []
    for t, b in enumerate(orb):
        tri = glib.BASES[b]
        a = glib.RAYS[tri[w[t]]]
        others = [glib.RAYS[tri[k]] for k in range(3) if k != w[t]]
        out.append((a, others))
    return out


def numeric_B(others):
    B = np.array([cvec(u) / np.sqrt(glib.norm2(u)) for u in others]).T  # 3x2
    return B


def sdp_min_trace(wd):
    H = cp.Variable((3, 3), hermitian=True)
    cons = [H << np.eye(3), H >> -np.eye(3)]
    for a, others in wd:
        B = numeric_B(others)
        M = B.conj().T @ H @ B
        cons.append((M + M.H) / 2 >> 0)
    prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    prob.solve(solver=cp.SCS, eps_abs=1e-9, eps_rel=1e-9, max_iters=200000)
    return prob.value, prob.status


def sdp_margin(wd):
    H = cp.Variable((3, 3), hermitian=True)
    s = cp.Variable()
    cons = [H << 5 * np.eye(3), H >> -5 * np.eye(3), cp.real(cp.trace(H)) == -1]
    for a, others in wd:
        B = numeric_B(others)
        M = B.conj().T @ H @ B
        cons.append((M + M.H) / 2 - s * np.eye(2) >> 0)
    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL)
    return s.value, H.value, prob.status


# ---------------- exact Gaussian-rational arithmetic ----------------
def qmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def qconj(a):
    return (a[0], -a[1])


def quad(H, x, y):
    """x^dag H y with x, y exact Gaussian-integer vectors, H exact Q(i)."""
    s = (F(0), F(0))
    for i in range(3):
        for j in range(3):
            s = qadd(s, qmul(qmul(qconj((F(x[i][0]), F(x[i][1]))), H[i][j]), (F(y[j][0]), F(y[j][1]))))
    return s


def cross(u, v):
    return [glib.gadd(glib.gmul(u[1], v[2]), glib.gmul((-u[2][0], -u[2][1]), v[1])),
            glib.gadd(glib.gmul(u[2], v[0]), glib.gmul((-u[0][0], -u[0][1]), v[2])),
            glib.gadd(glib.gmul(u[0], v[1]), glib.gmul((-u[1][0], -u[1][1]), v[0]))]


def exact_check(H, wd):
    """H: 3x3 list of (Fraction, Fraction).  Returns (ok, info)."""
    for i in range(3):
        if H[i][i][1] != 0:
            return False, 'diag not real'
        for j in range(3):
            if H[j][i] != qconj(H[i][j]):
                return False, 'not hermitian'
    tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
    if not tr < 0:
        return False, 'trace not negative: %s' % tr
    mins = []
    for a, (u, v) in wd:
        if glib.ip(a, u) != (0, 0) or glib.ip(a, v) != (0, 0):
            return False, 'perp basis not orthogonal to a'
        if all(c == (0, 0) for c in cross(u, v)):
            return False, 'perp basis dependent'
        m11 = quad(H, u, u)
        m22 = quad(H, v, v)
        m12 = quad(H, u, v)
        if m11[1] != 0 or m22[1] != 0:
            return False, 'non-real diagonal of restriction'
        det = m11[0] * m22[0] - (m12[0] ** 2 + m12[1] ** 2)
        if m11[0] < 0 or m22[0] < 0 or det < 0:
            return False, 'restriction not PSD'
        mins.append(float(min(m11[0], m22[0], det)))
    return True, {'trace': str(tr), 'min_restriction_entry_or_det': min(mins)}


def conj_wd(wd):
    cj = lambda g: tuple(glib.gconj(x) for x in g)
    return [(cj(a), [cj(u) for u in others]) for a, others in wd]


def conjH(H):
    return [[qconj(H[i][j]) for j in range(3)] for i in range(3)]


def round_H(Hn, D):
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        H[i][i] = (F(round(Hn[i, i].real * D), D), F(0))
        for j in range(i + 1, 3):
            z = (F(round(Hn[i, j].real * D), D), F(round(Hn[i, j].imag * D), D))
            H[i][j] = z
            H[j][i] = qconj(z)
    return H


def main():
    out = {'orbits': [], 'track_certificates_rechecked': []}
    t0 = time.time()
    for orb in ORBITS:
        rec = {'idx': orb, 'bases': [list(glib.BASES[b]) for b in orb]}
        vals = []
        for w in itertools.product(range(3), repeat=5):
            wd = word_data(orb, w)
            val, st = sdp_min_trace(wd)
            vals.append((list(w), val, st))
        dead = [(w, v) for w, v, st in vals if v is not None and v < -1e-5]
        border = [(w, v) for w, v, st in vals if v is not None and -1e-3 < v < 1e-3 and v < -1e-7]
        bad = [(w, st) for w, v, st in vals if st not in ('optimal', 'optimal_inaccurate')]
        rec.update({'n_words': len(vals), 'n_dead_numerical_scs': len(dead),
                    'dead_words_scs': sorted(dead, key=lambda t: t[1]),
                    'borderline_words': border, 'non_optimal_status': bad})
        # certificates for every numerically dead word
        certs = []
        for w, v in sorted(dead, key=lambda t: t[1]):
            wd = word_data(orb, w)
            s, Hn, st = sdp_margin(wd)
            res = {'word': w, 'scs_value': v, 'margin': None if s is None else float(s), 'status': st}
            if s is not None and s > 0 and Hn is not None:
                for D in (100, 1000, 10000, 100000, 1000000):
                    H = round_H(Hn, D)
                    ok, info = exact_check(H, wd)
                    ok2, info2 = exact_check(conjH(H), conj_wd(wd))
                    if ok and ok2:
                        res.update({'exact_verified': True, 'den': D, 'info': info,
                                    'H': [[[str(H[i][j][0]), str(H[i][j][1])] for j in range(3)] for i in range(3)]})
                        break
                else:
                    res.update({'exact_verified': False})
            else:
                res.update({'exact_verified': False})
            certs.append(res)
        rec['certificates'] = certs
        rec['n_dead_exact_own'] = sum(1 for c in certs if c.get('exact_verified'))
        out['orbits'].append(rec)
        print(orb, 'dead(scs)', len(dead), 'exact', rec['n_dead_exact_own'], 'border', len(border),
              'bad', len(bad), '%.0fs' % (time.time() - t0), flush=True)
        json.dump(out, open(os.path.join(HERE, 'dead_indep_out.json'), 'w'), indent=1)
    # re-check the track's own certificates with this exact checker
    for l in open(TRACK_EXACT):
        r = json.loads(l)
        cw = r['certified_word']
        H = [[(F(cw['certificate']['H'][i][j][0]), F(cw['certificate']['H'][i][j][1])) for j in range(3)] for i in range(3)]
        wd = word_data(r['idx'], cw['word'])
        ok, info = exact_check(H, wd)
        ok2, info2 = exact_check(conjH(H), conj_wd(wd))
        out['track_certificates_rechecked'].append({'idx': r['idx'], 'word': cw['word'], 'ok': ok, 'ok_conj': ok2,
                                                    'info': info, 'claimed_trace': cw['certificate']['trace']})
        print('track cert', r['idx'], cw['word'], ok, ok2, info, flush=True)
    out['time'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'dead_indep_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
