#!/usr/bin/env python3
"""C8 verification (independent of track C2's exact_dead_words*.py):
Farkas certificates that an Alice word w cannot be excluded by ANY Bob POVM at
G = I.  Lemma: if H is Hermitian, tr H < 0 and U_x^dag H U_x >= 0 for an
orthonormal (or any) basis U_x of a_x^perp for every ray a_x of w, then no POVM
excludes w (each rank-one element b b^dag of an excluding POVM has b in some
a_x^perp, so b^dag H b >= 0; summing to I gives tr H >= 0).
Numerical SDP (Clarabel) maximizes the margin t with tr H = -1; then
  * real libraries (real2): H is rounded to rationals (den 10^6) and checked
    EXACTLY with integer bases of a_x^perp (2x2 compressions: diag >= 0, det >= 0);
  * complex libraries: floating-point check of the smallest compression
    eigenvalue against the margin (numerical).
Dead words are first located with povm_check.Cone (as in attain_check.py).
Usage: dead_cert.py lib idx(comma) [maxwords]"""
import json
import os
import sys
import time
import warnings
from fractions import Fraction as F
warnings.filterwarnings('ignore')
import numpy as np
import cvxpy as cp
SURV = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'povm', 'survivors'))
sys.path.insert(0, SURV)
from common import *   # noqa


def onb_perp(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def int_vec(a):
    """Recover an integer vector parallel to a real ray with entries in {0,+-1,+-2}/norm."""
    a = np.real_if_close(a / a[np.argmax(np.abs(a))])
    if np.iscomplexobj(a):
        return None
    for s in (1, 2, 3, 4, 6, 12):
        v = a * s
        if np.allclose(v, np.round(v), atol=1e-9):
            return [int(round(x)) for x in v]
    return None


def int_perp_basis(v):
    """Two independent integer vectors orthogonal to integer v."""
    cands = []
    for e in ([1, 0, 0], [0, 1, 0], [0, 0, 1]):
        c = [v[1] * e[2] - v[2] * e[1], v[2] * e[0] - v[0] * e[2], v[0] * e[1] - v[1] * e[0]]
        if any(c):
            cands.append(c)
    for i in range(len(cands)):
        for j in range(i + 1, len(cands)):
            M = np.array([cands[i], cands[j]], dtype=float)
            if np.linalg.matrix_rank(M) == 2:
                return cands[i], cands[j]
    raise ValueError


def certify(rays, real):
    Us = [onb_perp(a) for a in rays]
    if real:
        H = cp.Variable((3, 3), symmetric=True)
    else:
        H = cp.Variable((3, 3), hermitian=True)
    t = cp.Variable()
    cons = [(cp.trace(H) == -1) if real else (cp.real(cp.trace(H)) == -1),
            H << 10 * np.eye(3), H >> -10 * np.eye(3), t <= 1]   # normalization (margin is otherwise unbounded)
    for a, U in zip(rays, Us):
        if real:
            # real ray: a real orthonormal basis of a^perp (spans the complex a^perp too)
            ar = np.real(a / a[np.argmax(np.abs(a))])
            _, _, vh = np.linalg.svd(ar[None, :])
            Ur = vh[1:].T
            M = Ur.T @ H @ Ur
            cons.append((M + M.T) / 2 - t * np.eye(2) >> 0)
        else:
            M = U.conj().T @ H @ U
            cons.append(M - t * np.eye(2) >> 0)
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    if H.value is None:
        return {'status': prob.status}
    Hv = H.value
    margin_float = min(np.linalg.eigvalsh(U.conj().T @ Hv @ U).min() for U in Us)
    out = {'status': prob.status, 't': float(t.value), 'trace_float': float(np.real(np.trace(Hv))),
           'min_compression_eig_float': float(margin_float)}
    if real:
        Hq = [[F(int(round(Hv[i][j].real * 10 ** 6)), 10 ** 6) for j in range(3)] for i in range(3)]
        for i in range(3):
            for j in range(i):
                Hq[i][j] = Hq[j][i]
        tr = Hq[0][0] + Hq[1][1] + Hq[2][2]
        ok = tr < 0
        for a in rays:
            v = int_vec(a)
            if v is None:
                ok = None
                break
            assert np.allclose(np.cross(np.array(v, float), np.real(a)), 0, atol=1e-9)
            p, q = int_perp_basis(v)
            assert sum(x * y for x, y in zip(p, v)) == 0 and sum(x * y for x, y in zip(q, v)) == 0
            def form(x, y):
                return sum(F(x[i]) * Hq[i][j] * F(y[j]) for i in range(3) for j in range(3))
            pp, pq, qq = form(p, p), form(p, q), form(q, q)
            if not (pp >= 0 and qq >= 0 and pp * qq - pq * pq >= 0):
                ok = False
        out['exact_rational_check'] = ok
        out['trace_rational'] = str(tr)
    return out


if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    maxw = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    t0 = time.time()
    C = Config(alice_from(lib, idx))
    nb = len(C.words)
    cone = PC.Cone(C, None)
    real = all(np.allclose(np.imag(a / a[np.argmax(np.abs(a))]), 0) for a in C.rays)
    res = []
    for w in range(nb):
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                e |= 1 << g
        if cone.feasible(e):
            continue
        word = C.words[w]
        rays = []
        for x, o in enumerate(word):
            a = C.alice[x][o]
            if not any(same_ray(a, r) for r in rays):
                rays.append(a)
        rec = {'word_index': w, 'word': list(word), 'n_distinct_rays': len(rays)}
        rec.update(certify(rays, real))
        res.append(rec)
        print(json.dumps(rec), flush=True)
        if len(res) >= maxw:
            break
    summ = {'lib': lib, 'idx': idx, 'real': bool(real), 'n_dead_numerical': len(res),
            'n_exact_certified': sum(1 for r in res if r.get('exact_rational_check') is True),
            'all_float_margin_positive': all(r.get('min_compression_eig_float', -1) > 1e-6 and r.get('trace_float', 0) < 0 for r in res),
            'words': res, 'time': time.time() - t0}
    fn = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'dead_cert_%s_%s.json' % (lib, '-'.join(map(str, idx))))
    json.dump(summ, open(fn, 'w'), indent=1)
    print('SUMMARY', lib, idx, 'real' if real else 'complex', 'dead(numerical)', summ['n_dead_numerical'],
          'exact', summ['n_exact_certified'], 'float-margin-ok', summ['all_float_margin_positive'], '%.0fs' % summ['time'])
