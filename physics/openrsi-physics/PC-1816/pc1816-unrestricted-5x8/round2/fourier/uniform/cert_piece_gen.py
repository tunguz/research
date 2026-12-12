#!/usr/bin/env python3
"""Exact certificate for a convex piece  R = W'_exact n {Tr(X_j G) >= 0} [n B(r)]
(exact single-word-cut polytope, extra integer half-spaces X_j, optional ball).
Without a ball, K' is a negative multiple of the identity (Tr(K' G) < 0 trivially).

Separator for a target E:  K = Q*K' - S*sum_i c_i H_i   (integers), where
  * K' (integer Z[w] matrix) satisfies the ball margin, so Tr(K' G) < 0 on B(r);
  * c_i >= 0 integers and H_i exact single-word cuts, so Tr(H_i G) >= 0 on W;
hence Tr(K G) < 0 on R.  K is nonnegative on every generator of E (exact
positivity mask).  Word-first enumeration as in cert_ball_gen.py.
Usage: cert_piece_gen.py MU.json WSCALE RNUM RDEN CUTS_EXACT.json EXTRA_INT.json OUT.json
  (RNUM = 0 means no ball; EXTRA_INT.json: list of integer Hermitian matrices [[[a,b],..],..] over Z[w])
"""
import json
import sys
import time

import numpy as np
import scipy.sparse as sp
import clarabel

from geom import Geometry, zfloat
from oracle import RegionOracle3, CompositeOracle, Oracle, hvec, hmat, TW, IV, SETTINGS
from cert_ball_gen import k_from_float, pos_mask_exact, ball_ok, SepSolver


def load_exact_cuts(path):
    d = json.load(open(path))
    ints, floats, norms = [], [], []
    for c in d['cuts']:
        K = [[tuple(c['H'][i][j]) for j in range(3)] for i in range(3)]
        H = np.zeros((3, 3), dtype=complex)
        for i in range(3):
            for j in range(3):
                H[i, j] = zfloat(K[i][j])
        n = np.linalg.norm(H)
        ints.append(K)
        floats.append(H / n)
        norms.append(n)
    return d['cuts'], ints, floats, norms


class BPSolver(SepSolver):
    def __init__(self, geo, r, Hf):
        super().__init__(geo, r)
        self.Hf = Hf
        self.Hv = np.array([hvec(H) for H in Hf])          # N x 9 (hvec, unweighted)

    def solve_bp(self, E):
        """variables: k' (9), y (N), delta.  K = K' - sum y_i H_i."""
        L, Pl = self.geo.gens_of(E)
        N = len(self.Hf)
        n = 9 + N + 1
        rows, b, cones = [], [], []
        # linear map hvec(K) = k' - Hv^T y
        Kmap = np.zeros((9, n))
        Kmap[:, :9] = np.eye(9)
        Kmap[:, 9:9 + N] = -self.Hv.T
        nn = []
        if L:
            A = np.zeros((len(L), n))
            for t, l in enumerate(L):
                A[t] = -(TW * self.orc.Lvec[l]) @ Kmap
                A[t, -1] += 1.0
            nn.append(A)
        Ay = np.zeros((N, n))
        Ay[:, 9:9 + N] = -np.eye(N)
        nn.append(Ay)
        Anf = np.vstack(nn)
        rows.append(sp.csc_matrix(Anf))
        b.append(np.zeros(len(Anf)))
        cones.append(clarabel.NonnegativeConeT(len(Anf)))
        for p in Pl:
            M = self.pmaps[p] @ Kmap
            A = np.zeros((4, n))
            A[0] = -(M[0] + M[1])
            A[0, -1] += 2.0
            A[1] = -(M[0] - M[1])
            A[2] = -2 * M[2]
            A[3] = -2 * M[3]
            rows.append(sp.csc_matrix(A))
            b.append(np.zeros(4))
            cones.append(clarabel.SecondOrderConeT(4))
        if getattr(self, 'noball', False):
            # K' = -kappa I : off-diagonal zero, equal diagonal, trace <= -delta
            A = np.zeros((8, n))
            A[0, 0], A[0, 1] = 1, -1
            A[1, 1], A[1, 2] = 1, -1
            for t in range(6):
                A[2 + t, 3 + t] = 1
            rows.append(sp.csc_matrix(A))
            b.append(np.zeros(8))
            cones.append(clarabel.ZeroConeT(8))
            A = np.zeros((1, n))
            A[0, :3] = 1.0
            A[0, -1] = 1.0
            rows.append(sp.csc_matrix(A))
            b.append(np.zeros(1))
            cones.append(clarabel.NonnegativeConeT(1))
        # ball margin on K'
        A = np.zeros((10, n))
        A[0, :3] = 1.0 / self.r
        A[0, -1] = 1.0 / self.r
        P0 = np.eye(9) - np.outer(IV, IV) / 3.0
        A[1:, :9] = -(self.sw[:, None] * P0)
        if not getattr(self, 'noball', False):
            rows.append(sp.csc_matrix(A))
            b.append(np.zeros(10))
            cones.append(clarabel.SecondOrderConeT(10))
        # ||K'|| <= 1, sum y <= 20
        A = np.zeros((10, n))
        A[1:, :9] = -np.diag(self.sw)
        bb = np.zeros(10)
        bb[0] = 1.0
        rows.append(sp.csc_matrix(A))
        b.append(bb)
        cones.append(clarabel.SecondOrderConeT(10))
        A = np.zeros((1, n))
        A[0, 9:9 + N] = 1.0
        rows.append(sp.csc_matrix(A))
        b.append(np.array([20.0]))
        cones.append(clarabel.NonnegativeConeT(1))
        Aall = sp.vstack(rows).tocsc()
        ball = np.concatenate(b)
        q = np.zeros(n)
        q[-1] = -1.0
        sol = clarabel.DefaultSolver(sp.csc_matrix((n, n)), q, Aall, ball, cones, SETTINGS).solve()
        if 'Solved' not in str(sol.status):
            return None, None, None
        x = np.array(sol.x)
        return hmat(x[:9]), np.maximum(x[9:9 + N], 0), float(x[-1])


def combine(Kp_int, cints, Hints, S, Q):
    """K = Q*K' - S*sum c_i H_i (exact integers)."""
    K = [[(Q * Kp_int[i][j][0], Q * Kp_int[i][j][1]) for j in range(3)] for i in range(3)]
    for idx, c in cints:
        H = Hints[idx]
        for i in range(3):
            for j in range(3):
                K[i][j] = (K[i][j][0] - S * c * H[i][j][0], K[i][j][1] - S * c * H[i][j][1])
    return K


def main():
    mu_file, wscale, rnum, rden, cuts_file, extra_file, out = (sys.argv[1], float(sys.argv[2]), int(sys.argv[3]),
                                                    int(sys.argv[4]), sys.argv[5], sys.argv[6], sys.argv[7])
    r = rnum / rden if rnum > 0 else None
    geo = Geometry()
    cuts_raw, Hints, Hf, Hn = load_exact_cuts(cuts_file)
    extra_int = json.load(open(extra_file))
    nbase = len(Hints)
    for X in extra_int:
        K = [[tuple(X[i][j]) for j in range(3)] for i in range(3)]
        H = np.zeros((3, 3), dtype=complex)
        for i in range(3):
            for j in range(3):
                H[i, j] = zfloat(K[i][j])
        n = np.linalg.norm(H)
        cuts_raw.append({'word': None, 'H': X})
        Hints.append(K)
        Hf.append(H / n)
        Hn.append(n)
    d = json.load(open(mu_file))
    weights = {}
    for k, v in d['mu'].items():
        wv = int(round(v * wscale))
        assert abs(wv - v * wscale) < 1e-6, (k, v)
        if wv > 0:
            weights[int(k)] = wv
    total = sum(weights.values())
    words = sorted(weights, key=lambda w: -weights[w])
    reg = RegionOracle3(geo, Hf, ball=r)
    wit = [np.eye(3) / 3] if all(np.real(np.trace(H @ np.eye(3) / 3)) >= -1e-12 for H in Hf) else []
    orc = CompositeOracle(geo, reg, wit)
    sep = BPSolver(geo, r if r is not None else 1e9, Hf)
    sep.noball = r is None
    seps = []
    masks = []
    t0 = time.time()

    def separated(E):
        return any(E & ~m == 0 for m in masks)

    def new_separator(E):
        Eg = E
        for g in range(geo.ng):
            if (Eg >> g) & 1:
                continue
            if not orc.feasible(Eg | (1 << g)):
                Eg |= 1 << g
        for target in (Eg, E):
            Kf, y, delta = sep.solve_bp(target)
            if Kf is None or delta < 1e-7:
                continue
            for scale in (1e4, 1e5, 1e6, 1e7):
                S = int(scale / max(np.abs(Kf).max(), 1e-12)) or 1
                Kp = k_from_float(Kf, S)
                if r is None:
                    kap = max(1, int(round(-S * Kf[0, 0].real)))
                    Kp = [[((-kap if i == j else 0), 0) for j in range(3)] for i in range(3)]
                elif not ball_ok(Kp, rnum, rden):
                    continue
                # coefficient of H_int_i is y_i / norm_i ~ c_i / QT (integers c_i >= 0)
                QT = 10 ** 13
                cints = []
                for i, yi in enumerate(y):
                    if yi > 1e-10:
                        c = int(round(yi / Hn[i] * QT))
                        if c > 0:
                            cints.append((i, c))
                Qd = QT
                Kc = combine(Kp, cints, Hints, S, Qd)
                m = pos_mask_exact(geo, Kc)
                if E & ~m == 0:
                    return {'Kp': Kp, 'S': S, 'Q': Qd, 'c': cints}, m
        return None, None

    states = {geo.ALLG: 0}
    failures = 0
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
            s, m = new_separator(E2)
            if s is None:
                failures += 1
                states[E2] = v2
                continue
            seps.append(s)
            masks.append(m)
        print(json.dumps({'word': idx, 'states': len(states), 'separators': len(seps), 'failures': failures,
                          'cap': max(states.values()), 'time': round(time.time() - t0, 1)}), flush=True)
    cap = max(states.values())
    used = sorted({i for s in seps for i, _ in s['c']})
    remap = {i: k for k, i in enumerate(used)}
    cert = {
        'configuration': 'mubF6_s6:000|001|002|003|004|005 (standard basis + diag(1,1,zeta^b)F, b=0..5)',
        'region': 'exact single-word-cut polytope n extra half-spaces' + ('' if r is None else ' n ball ||3G-I||_F <= r'),
        'radius_squared': None if r is None else [rnum * rnum, rden * rden],
        'extra': extra_int,
        'n_cut_slots': len(used),
        'weighted_words': [[list(geo.words[w]), weights[w]] for w in words],
        'total_weight': total,
        'cap': cap,
        'cuts': [cuts_raw[i] for i in used],
        'separators': [{'Kp': [[list(s['Kp'][i][j]) for j in range(3)] for i in range(3)], 'S': s['S'], 'Q': s['Q'],
                        'c': [[remap[i], c] for i, c in s['c']]} for s in seps],
        'ray_table': [[[list(z) for z in a] for a in B] for B in geo.alice],
    }
    json.dump(cert, open(out, 'w'))
    print(json.dumps({'total_weight': total, 'cap': cap, 'separators': len(seps), 'cuts_used': len(used),
                      'states': len(states), 'failures': failures, 'time': round(time.time() - t0, 1)}))


if __name__ == '__main__':
    main()
