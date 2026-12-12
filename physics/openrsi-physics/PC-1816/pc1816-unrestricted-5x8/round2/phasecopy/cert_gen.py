#!/usr/bin/env python3
"""Exact certificates (Q(omega)) for Z6c classes.  Each is found by a
numerical SDP with a margin, rounded to Q(omega) and checked exactly here
(qw.py); verify_certs.py re-checks every stored certificate independently.

Kinds (all Farkas-type; see verify_certs.py for the statements):
  dead   : word w and H with H|a^perp >= 0 for every ray a of w, tr H < 0
           -> w is not excludable at G = I (no game at the max. ent. state).
  wempty : words w_j and H_j (H_j|a^perp >= 0 on the rays of w_j) with
           -(sum H_j) positive definite -> W empty (no game at any state).
  pairI  : words w1, w2 and H with v^dag H v >= 0 for every line
           v = perp(a, b), a in w1, b in w2, a != b, H|a^perp >= 0 for every
           ray common to w1, w2, and tr H < 0 -> no Bob setting at G = I
           excludes both words.
  pairW  : as pairI, plus words w_j and H_j as in wempty, with
           -(H + sum H_j) positive definite -> at every marginal G at which
           every word is excludable (every G in W), no Bob setting excludes
           both w1 and w2.
"""
import json
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import qw  # noqa: E402

warnings.filterwarnings('ignore')
DENS = (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 9)


class ExactClass:
    def __init__(self, seed, gen):
        seeds = CM.load_seeds()
        O = CM.seed_matrix(seeds[seed])
        self.seed, self.gen = seed, tuple(gen)
        self.cols = qw.exact_seed_columns(O)
        self.bases = qw.exact_config(self.cols, gen)
        qw.check_orthonormal_bases(self.bases)
        self.al = CM.distinct_bases(CM.z6c_config(O, *gen))
        assert qw.match_float(self.bases, self.al), 'exact/float mismatch'
        self.m = len(self.bases)
        self.fl = [[np.array([qw.to_c(t) for t in v]) for v in B] for B in self.bases]
        self.fl = [[v / np.linalg.norm(v) for v in B] for B in self.fl]
        self.planes = {}
        for x, B in enumerate(self.bases):
            for o, a in enumerate(B):
                u, v = qw.plane(a)
                self.planes[(x, o)] = (u, v)

    def word_rays(self, w):
        return [self.bases[x][o] for x, o in enumerate(w)]

    def U_float(self, x, o):
        a = self.fl[x][o]
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        return np.array([vh[1].conj(), vh[2].conj()]).T

    def pair_generators(self, w1, w2):
        """exact lines perp(a, b) (a in w1, b in w2, a != b) and common rays."""
        lines, common = [], []
        R1, R2 = self.word_rays(w1), self.word_rays(w2)
        for a in R1:
            for b in R2:
                if qw.same_ray(a, b):
                    if not any(qw.same_ray(a, c) for c in common):
                        common.append(a)
                    continue
                v = qw.perp(a, b)
                if not any(qw.same_ray(v, l) for l in lines):
                    lines.append(v)
        return lines, common


def fl_vec(v):
    z = np.array([qw.to_c(t) for t in v])
    return z / np.linalg.norm(z)


def U_of(a_exact):
    a = fl_vec(a_exact)
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def round_herm(Hv, den):
    Hv = (Hv + Hv.conj().T) / 2
    M = [[None] * 3 for _ in range(3)]
    for i in range(3):
        M[i][i] = (qw.F(Hv[i, i].real).limit_denominator(den), qw.F(0))
        for j in range(i + 1, 3):
            M[i][j] = qw.from_c(Hv[i, j], den)
            M[j][i] = qw.conj(M[i][j])
    return M


def enc_herm(M):
    return [[[str(z[0]), str(z[1])] for z in row] for row in M]


def solve_sdp(EC, words, pair=None, at_I=False, bound=50.0, Gf=None):
    """Generic certificate SDP.  words: list of word tuples with H_j;
    pair: (lines, common) for the pair matrix H; at_I: use tr(H) <= -1
    instead of the positive-definiteness of -(H + sum H_j)."""
    import cvxpy as cp
    eps = cp.Variable()
    cons = []
    Hj = [cp.Variable((3, 3), hermitian=True) for _ in words]
    for H, w in zip(Hj, words):
        for x, o in enumerate(w):
            U = EC.U_float(x, o)
            cons.append(U.conj().T @ H @ U - eps * np.eye(2) >> 0)
        cons += [cp.abs(cp.real(H)) <= bound, cp.abs(cp.imag(H)) <= bound]
    Hp = None
    if pair is not None:
        lines, common = pair
        Hp = cp.Variable((3, 3), hermitian=True)
        for v in lines:
            vf = fl_vec(v)
            cons.append(cp.real(vf.conj() @ Hp @ vf) >= eps)
        for a in common:
            U = U_of(a)
            cons.append(U.conj().T @ Hp @ U - eps * np.eye(2) >> 0)
        cons += [cp.abs(cp.real(Hp)) <= bound, cp.abs(cp.imag(Hp)) <= bound]
    tot = sum(Hj) if Hj else 0
    if Hp is not None:
        tot = tot + Hp
    if Gf is not None:
        cons.append(cp.real(cp.trace(tot @ Gf)) <= -1)
    elif at_I:
        cons.append(cp.real(cp.trace(tot)) <= -1)
    else:
        cons.append(-tot - np.eye(3) >> 0)
    prob = cp.Problem(cp.Maximize(eps), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception as e:
        return None, None, {'status': 'error ' + repr(e)}
    if prob.status not in ('optimal', 'optimal_inaccurate') or eps.value is None or eps.value <= 1e-8:
        return None, None, {'status': prob.status, 'eps': None if eps.value is None else float(eps.value)}
    return ([H.value for H in Hj], None if Hp is None else Hp.value, {'status': prob.status, 'eps': float(eps.value)})


def exact_check(EC, words, Hs, pair=None, Hp=None, at_I=False, Gx=None):
    for H, w in zip(Hs, words):
        for x, o in enumerate(w):
            u, v = EC.planes[(x, o)]
            if not qw.psd2(H, u, v):
                return False
    tot = [[qw.ZERO] * 3 for _ in range(3)]
    for H in Hs + ([Hp] if Hp is not None else []):
        for i in range(3):
            for j in range(3):
                tot[i][j] = qw.add(tot[i][j], H[i][j])
    if Hp is not None:
        lines, common = pair
        for l in lines:
            val = qw.form(Hp, l, l)
            assert val[1] == 0
            if val[0] < 0:
                return False
        for a in common:
            u, v = qw.plane(a)
            if not qw.psd2(Hp, u, v):
                return False
    if Gx is not None:
        s = qw.ZERO
        for i in range(3):
            for j in range(3):
                s = qw.add(s, qw.mul(tot[i][j], Gx[j][i]))
        return s[1] == 0 and s[0] < 0
    if at_I:
        tr = qw.trace(tot)
        return tr[1] == 0 and tr[0] < 0
    neg = [[qw.neg(t) for t in row] for row in tot]
    return qw.posdef3(neg)


def certify(EC, words, pair_words=None, at_I=False, bound=50.0, Gx=None):
    pair = EC.pair_generators(*pair_words) if pair_words is not None else None
    Gf = None
    if Gx is not None:
        Gf = np.array([[qw.to_c(t) for t in row] for row in Gx])
        Gf = 3 * Gf / np.trace(Gf).real          # scale like G = I (exact check is scale-free)
    Hs_n, Hp_n, info = solve_sdp(EC, words, pair, at_I, bound, Gf)
    for b2 in (bound * 40, bound * 2000):
        if not (Hs_n is None and Hp_n is None):
            break
        # small separation margin: allow larger entries (the exact checks are scale-free)
        Hs_n, Hp_n, info = solve_sdp(EC, words, pair, at_I, b2, Gf)
    if Hs_n is None and Hp_n is None:
        return None, info
    # drop negligible word matrices
    keep = [i for i, H in enumerate(Hs_n) if np.abs(H).max() > 1e-7]
    for den in DENS:
        Hs = [round_herm(Hs_n[i], den) for i in keep]
        Hp = round_herm(Hp_n, den) if Hp_n is not None else None
        ws = [words[i] for i in keep]
        if exact_check(EC, ws, Hs, pair, Hp, at_I, Gx):
            cert = {'words': [list(map(int, w)) for w in ws], 'H': [enc_herm(H) for H in Hs], 'den': den,
                    'eps': info['eps']}
            if Hp is not None:
                cert['pair'] = [list(map(int, pw)) for pw in pair_words]
                cert['H_pair'] = enc_herm(Hp)
            return cert, info
    return None, {'status': 'rounding failed', 'eps': info['eps']}


def class_header(EC):
    return {'seed': EC.seed, 'gen': list(EC.gen), 'm': EC.m,
            'seed_columns_Zomega': [[list(t) for t in c] for c in EC.cols],
            'field': 'Q(omega), pairs (p, q) = p + q*omega'}


def exact_point(Gf, den=10 ** 4):
    """Round a float marginal to an exact Hermitian Q(omega) matrix of trace 1;
    returns None unless it is exactly positive definite."""
    Gf = np.asarray(Gf, dtype=complex)
    Gf = (Gf + Gf.conj().T) / 2
    Gf = Gf / np.trace(Gf).real
    M = round_herm(Gf, den)
    tr = qw.add(M[0][0], M[1][1])
    M[2][2] = qw.sub(qw.ONE, tr)
    if not qw.posdef3(M):
        return None
    return M
