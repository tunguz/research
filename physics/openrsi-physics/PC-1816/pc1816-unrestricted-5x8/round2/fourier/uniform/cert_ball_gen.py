#!/usr/bin/env python3
"""Generate an exact ball certificate: weighted words + integer Hermitian
separators K (entries in Z[w]) such that

  * every K has Tr K < 0 and (Tr K)^2 > r^2 ||K - Tr(K) I/3||_F^2, hence
    Tr(K G) < 0 for every trace-one G with ||3G - I||_F <= r;
  * the word-first enumeration over the weighted words, discarding every
    eligible-generator set on which some K is nonnegative, leaves maximum
    weight <= CAP.

Separators are found numerically (Clarabel SOCP with a strict margin),
rounded to Z[w], and their positivity masks are computed in exact integer
arithmetic.  The standalone checker verify_ball.py re-derives everything.
Usage: cert_ball_gen.py MU.json SCALE_FOR_WEIGHTS RADIUS_NUM RADIUS_DEN OUT.json
  (radius r = RADIUS_NUM/RADIUS_DEN; weights = round(mu * SCALE))
"""
import json
import sys
import time
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
import clarabel

from geom import Geometry, zmul, zconj, zadd, ZERO
from oracle import RegionOracle3, CompositeOracle, Oracle, hvec, hmat, TW, IV, SETTINGS


# ------------------------------------------------------------------ exact helpers
def k_from_float(Kf, scale):
    """Hermitian float matrix -> integer Z[w] matrix (list of lists of pairs)."""
    K = [[None] * 3 for _ in range(3)]
    for i in range(3):
        K[i][i] = (int(round(scale * Kf[i, i].real)), 0)
        for j in range(i + 1, 3):
            z = scale * Kf[i, j]
            b = 2 * z.imag / np.sqrt(3)
            a = z.real + b / 2
            K[i][j] = (int(round(a)), int(round(b)))
            K[j][i] = zconj(K[i][j])
    return K


def qform(K, u, v):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = zadd(s, zmul(zmul(zconj(u[i]), K[i][j]), v[j]))
    return s


def pos_mask_exact(geo, K):
    m = 0
    for l, v in enumerate(geo.lines):
        q = qform(K, v, v)
        assert q[1] == 0
        if q[0] >= 0:
            m |= 1 << l
    for p, (u1, u2) in enumerate(geo.plane_basis):
        a = qform(K, u1, u1)
        b = qform(K, u2, u2)
        c = qform(K, u1, u2)
        assert a[1] == 0 and b[1] == 0
        det = a[0] * b[0] - (c[0] * c[0] - c[0] * c[1] + c[1] * c[1])
        if a[0] >= 0 and b[0] >= 0 and det >= 0:
            m |= 1 << (geo.nl + p)
    return m


def ball_ok(K, rnum, rden):
    tr = K[0][0][0] + K[1][1][0] + K[2][2][0]
    fro2 = sum(K[i][i][0] ** 2 for i in range(3))
    for i in range(3):
        for j in range(i + 1, 3):
            a, b = K[i][j]
            fro2 += 2 * (a * a - a * b + b * b)
    # (tr)^2 > r^2 (fro2 - tr^2/3)  <=>  3 rden^2 tr^2 > rnum^2 (3 fro2 - tr^2)
    return tr < 0 and 3 * rden * rden * tr * tr > rnum * rnum * (3 * fro2 - tr * tr)


# ------------------------------------------------------------------ numerical separator
class SepSolver:
    def __init__(self, geo, r):
        self.geo = geo
        self.r = r
        self.orc = Oracle(geo)
        self.sw = np.sqrt(TW)
        # plane compression maps: for plane p, 4 x 9 matrix mapping hvec(K) -> (C11, C22, ReC12, ImC12)
        self.pmaps = []
        basis = [hmat(np.eye(9)[j]) for j in range(9)]
        for U in geo.planes_f:
            M = np.zeros((4, 9))
            for j, B in enumerate(basis):
                C = U.conj().T @ B @ U
                M[:, j] = [C[0, 0].real, C[1, 1].real, C[0, 1].real, C[0, 1].imag]
            self.pmaps.append(M)

    def solve(self, E):
        L, Pl = self.geo.gens_of(E)
        n = 10                         # k (9), delta
        rows, b, cones = [], [], []
        if L:
            A = np.zeros((len(L), n))
            for t, l in enumerate(L):
                A[t, :9] = -(TW * self.orc.Lvec[l])
                A[t, 9] = 1.0
            rows.append(sp.csc_matrix(A))
            b.append(np.zeros(len(L)))
            cones.append(clarabel.NonnegativeConeT(len(L)))
        for p in Pl:
            M = self.pmaps[p]
            A = np.zeros((4, n))
            # s = (C11 + C22 - 2 delta, C11 - C22, 2 Re C12, 2 Im C12)
            A[0, :9] = -(M[0] + M[1])
            A[0, 9] = 2.0
            A[1, :9] = -(M[0] - M[1])
            A[2, :9] = -2 * M[2]
            A[3, :9] = -2 * M[3]
            rows.append(sp.csc_matrix(A))
            b.append(np.zeros(4))
            cones.append(clarabel.SecondOrderConeT(4))
        # ball: ( -delta - TrK ) / r >= || sw * hvec(K0) ||
        A = np.zeros((10, n))
        A[0, :3] = 1.0 / self.r
        A[0, 9] = 1.0 / self.r
        P0 = np.eye(9) - np.outer(IV, IV) / 3.0
        A[1:, :9] = -(self.sw[:, None] * P0)
        rows.append(sp.csc_matrix(A))
        b.append(np.zeros(10))
        cones.append(clarabel.SecondOrderConeT(10))
        # ||K||_F <= 1
        A = np.zeros((10, n))
        A[1:, :9] = -np.diag(self.sw)
        bb = np.zeros(10)
        bb[0] = 1.0
        rows.append(sp.csc_matrix(A))
        b.append(bb)
        cones.append(clarabel.SecondOrderConeT(10))
        Aall = sp.vstack(rows).tocsc()
        ball = np.concatenate(b)
        q = np.zeros(n)
        q[9] = -1.0
        sol = clarabel.DefaultSolver(sp.csc_matrix((n, n)), q, Aall, ball, cones, SETTINGS).solve()
        if 'Solved' not in str(sol.status):
            return None, None
        x = np.array(sol.x)
        return hmat(x[:9]), float(x[9])


def main():
    mu_file, wscale, rnum, rden, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    cap_target = int(sys.argv[6]) if len(sys.argv) > 6 else None
    r = rnum / rden
    geo = Geometry()
    d = json.load(open(mu_file))
    weights = {}
    for k, v in d['mu'].items():
        wv = int(round(v * wscale))
        assert abs(wv - v * wscale) < 1e-6, (k, v)
        if wv > 0:
            weights[int(k)] = wv
    total = sum(weights.values())
    words = sorted(weights, key=lambda w: -weights[w])
    reg = RegionOracle3(geo, [], ball=r)
    orc = CompositeOracle(geo, reg, [np.eye(3) / 3])
    sep = SepSolver(geo, r)
    Ks = []
    masks = []
    t0 = time.time()

    def separated(E):
        for m in masks:
            if E & ~m == 0:
                return True
        return False

    def new_separator(E):
        # grow E to a maximal infeasible superset (more generators -> separates more targets)
        Eg = E
        for g in range(geo.ng):
            if (Eg >> g) & 1:
                continue
            if not orc.feasible(Eg | (1 << g)):
                Eg |= 1 << g
        for target in (Eg, E):
            Kf, delta = sep.solve(target)
            if Kf is None or delta is None or delta < 1e-7:
                continue
            for scale in (1e3, 1e4, 1e5, 1e6):
                s = scale / np.abs(Kf).max()
                K = k_from_float(Kf, s)
                if not ball_ok(K, rnum, rden):
                    continue
                m = pos_mask_exact(geo, K)
                if E & ~m == 0:
                    return K, m, delta
        return None, None, None

    states = {geo.ALLG: 0}
    failures = []
    for idx, w in enumerate(words):
        add = {}
        for E, val in states.items():
            E2 = E & geo.elig[w]
            v2 = val + weights[w]
            if v2 <= max(states.get(E2, -1), add.get(E2, -1)):
                continue
            add[E2] = v2
        for E2, v2 in add.items():
            if separated(E2):
                continue
            if orc.feasible(E2):
                states[E2] = v2
                continue
            K, m, delta = new_separator(E2)
            if K is None:
                failures.append(E2)
                states[E2] = v2          # keep as unseparated (conservative)
                continue
            Ks.append(K)
            masks.append(m)
        print(json.dumps({'word': idx, 'states': len(states), 'separators': len(Ks), 'failures': len(failures),
                          'cap': max(states.values()), 'time': round(time.time() - t0, 1)}), flush=True)
    cap = max(states.values())
    cert = {
        'configuration': 'mubF6_s6:000|001|002|003|004|005 (standard basis + diag(1,1,zeta^b)F, b=0..5)',
        'radius_squared': [rnum * rnum, rden * rden],
        'weighted_words': [[list(geo.words[w]), weights[w]] for w in words],
        'total_weight': total,
        'cap': cap,
        'separators': [[[list(K[i][j]) for j in range(3)] for i in range(3)] for K in Ks],
        'ray_table': [[[list(z) for z in a] for a in B] for B in geo.alice],
    }
    json.dump(cert, open(out, 'w'))
    print(json.dumps({'total_weight': total, 'cap': cap, 'separators': len(Ks), 'states': len(states),
                      'failures': len(failures), 'bound_settings': -(-total // cap) if cap else None,
                      'time': round(time.time() - t0, 1)}))


if __name__ == '__main__':
    main()
