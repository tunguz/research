#!/usr/bin/env python3
"""C8 verification: EXACT Farkas certificates over Q(w), w = exp(2 pi i/3), for
dead Alice words of E57 configurations (ray entries in {0} u 6th roots of
unity).  Independent re-implementation (does not use track C2's code paths for
certificates).  For each word that povm_check.Cone declares POVM-unexcludable:
numerical SDP for H (tr H = -1, max margin), rounding to Q(w) (den 10^6),
exact check: tr H < 0 and every 2x2 compression to a^perp (basis conj(a) x e_k,
exact Z[w] vectors) is PSD (diag >= 0, det >= 0).
Usage: dead_cert_qw.py idx(comma)"""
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

OM = np.exp(2j * np.pi / 3)
ROOTS = {(1, 0): 1, (0, 1): OM, (-1, -1): OM ** 2, (-1, 0): -1, (0, -1): -OM, (1, 1): -OM ** 2, (0, 0): 0}


def qadd(a, b): return (a[0] + b[0], a[1] + b[1])
def qmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])
def qconj(a): return (a[0] - a[1], -a[1])
def qnorm(a): return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]
def qfloat(a): return float(a[0]) + float(a[1]) * OM


def exact_ray(a):
    z = a / a[np.argmax(np.abs(a))]
    out = []
    for c in z:
        best = min(ROOTS, key=lambda k: abs(ROOTS[k] - c))
        assert abs(ROOTS[best] - c) < 1e-9
        out.append((F(best[0]), F(best[1])))
    v = np.array([qfloat(e) for e in out])
    assert abs(abs(np.vdot(v / np.linalg.norm(v), a)) - 1) < 1e-9
    return out


def cross(u, v):
    return [qadd(qmul(u[1], v[2]), qmul((-u[2][0], -u[2][1]), v[1])),
            qadd(qmul(u[2], v[0]), qmul((-u[0][0], -u[0][1]), v[2])),
            qadd(qmul(u[0], v[1]), qmul((-u[1][0], -u[1][1]), v[0]))]


def to_qw(z, den=10 ** 6):
    y = 2 * z.imag / np.sqrt(3)
    x = z.real + y / 2
    return (F(int(round(x * den)), den), F(int(round(y * den)), den))


def onb_perp(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def certify(rays):
    Us = [onb_perp(a) for a in rays]
    H = cp.Variable((3, 3), hermitian=True)
    t = cp.Variable()
    cons = [cp.real(cp.trace(H)) == -1, H << 10 * np.eye(3), H >> -10 * np.eye(3), t <= 1]
    cons += [U.conj().T @ H @ U - t * np.eye(2) >> 0 for U in Us]
    cp.Problem(cp.Maximize(t), cons).solve(solver=cp.CLARABEL)
    Hv = H.value
    Hq = [[None] * 3 for _ in range(3)]
    for i in range(3):
        Hq[i][i] = (F(int(round(Hv[i, i].real * 10 ** 6)), 10 ** 6), F(0))
        for j in range(i + 1, 3):
            Hq[i][j] = to_qw(Hv[i, j])
            Hq[j][i] = qconj(Hq[i][j])
    tr = Hq[0][0][0] + Hq[1][1][0] + Hq[2][2][0]
    ok = tr < 0
    for a in rays:
        ea = exact_ray(a)
        ca = [qconj(e) for e in ea]
        basis = []
        for k in range(3):
            e = [(F(0), F(0))] * 3
            e[k] = (F(1), F(0))
            b = cross(ca, e)
            # exact Hermitian orthogonality: sum conj(a_i) b_i == 0
            s = (F(0), F(0))
            for i in range(3):
                s = qadd(s, qmul(ca[i], b[i]))
            assert s == (0, 0)
            basis.append(b)
        Bf = [np.array([qfloat(c) for c in b]) for b in basis]
        pair = None
        for i in range(3):
            for j in range(i + 1, 3):
                if np.linalg.matrix_rank(np.array([Bf[i], Bf[j]]), tol=1e-9) == 2:
                    pair = (basis[i], basis[j])
                    break
            if pair:
                break
        p, q = pair

        def form(u, v):
            s = (F(0), F(0))
            for i in range(3):
                for j in range(3):
                    s = qadd(s, qmul(qmul(qconj(u[i]), Hq[i][j]), v[j]))
            return s
        pp, qq, pq = form(p, p), form(q, q), form(p, q)
        assert pp[1] == 0 and qq[1] == 0
        if not (pp[0] >= 0 and qq[0] >= 0 and pp[0] * qq[0] - qnorm(pq) >= 0):
            ok = False
    return {'t': float(t.value), 'exact_qw_check': bool(ok), 'trace': str(tr)}


if __name__ == '__main__':
    idx = [int(t) for t in sys.argv[1].split(',')]
    t0 = time.time()
    C = Config(alice_from('e57', idx))
    cone = PC.Cone(C, None)
    res = []
    for w in range(len(C.words)):
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                e |= 1 << g
        if cone.feasible(e):
            continue
        rays = []
        for x, o in enumerate(C.words[w]):
            a = C.alice[x][o]
            if not any(same_ray(a, r) for r in rays):
                rays.append(a)
        rec = {'word_index': w, 'word': list(C.words[w])}
        rec.update(certify(rays))
        res.append(rec)
        print(json.dumps(rec), flush=True)
    summ = {'lib': 'e57', 'idx': idx, 'n_dead_numerical': len(res),
            'n_exact_certified': sum(1 for r in res if r['exact_qw_check']), 'words': res, 'time': time.time() - t0}
    json.dump(summ, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out',
                                      'dead_cert_qw_e57_%s.json' % '-'.join(map(str, idx))), 'w'), indent=1)
    print('SUMMARY e57', idx, 'dead(numerical)', len(res), 'exact Q(w)', summ['n_exact_certified'], '%.0fs' % summ['time'])
