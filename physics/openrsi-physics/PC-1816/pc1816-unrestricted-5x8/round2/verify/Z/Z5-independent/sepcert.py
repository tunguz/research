#!/usr/bin/env python3
"""For points flagged by wcheck.py (some word with t* < 0), build an EXACT
certificate that the word is not excludable at that G, i.e. G is outside W:
  H Hermitian over Q(omega), H >= 0 on a^perp for every ray a of the word,
  tr(H G) < 0.
(Separation: every G' in sum_a PSD(a^perp) has tr(H G') >= 0.)
H is found numerically (cvxpy/Clarabel), rounded to Q(omega) with
denominator D, shifted by delta*I, and then checked exactly with zcheck's
integer Z[omega] arithmetic.

Usage: python sepcert.py OUT.json wcheck_0.json [wcheck_1.json ...]
"""
import json
import math
import os
import sys
from fractions import Fraction as Fr
from itertools import product

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np
import cvxpy as cp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zcheck as Z

CERTS = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/phasecopy/certs'
W = complex(-0.5, math.sqrt(3) / 2)


def cvec(v):
    return np.array([t[0] + t[1] * W for t in v], dtype=complex)


def perpE(a):
    a = a / np.linalg.norm(a)
    P = np.eye(3) - np.outer(a, a.conj())
    w, V = np.linalg.eigh(P)
    return V[:, w > 0.5]


def find_H(rays, G):
    H = cp.Variable((3, 3), hermitian=True)
    cons = [H << np.eye(3), H >> -np.eye(3)]
    for a in rays:
        E = perpE(a)
        cons.append(E.conj().T @ H @ E >> 0)
    prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H @ G))), cons)
    prob.solve(solver=cp.CLARABEL)
    return H.value, prob.value


def to_pq(c, D):
    q = c.imag / (math.sqrt(3) / 2)
    p = c.real + q / 2
    return Fr(round(p * D), D), Fr(round(q * D), D)


def rationalize(H, D, delta):
    Hr = [[None] * 3 for _ in range(3)]
    for i in range(3):
        Hr[i][i] = (Fr(round(H[i, i].real * D), D) + delta, Fr(0))
        for j in range(i + 1, 3):
            p, q = to_pq(H[i, j], D)
            Hr[i][j] = (p, q)
            # conj(p + q w) = (p - q) - q w
            Hr[j][i] = (p - q, -q)
    return Hr


def exact_check(bases, word, Hf, Gf):
    Hi, _ = Z.to_int_matrix(Hf)
    Gi, _ = Z.to_int_matrix(Gf)
    if not Z.is_hermitian(Hi):
        return False, 'not Hermitian'
    for x, o in enumerate(word):
        if not Z.psd_on_perp(Hi, bases[x][o]):
            return False, 'not PSD on perp'
    t = Z.real_of(Z.trace_prod(Hi, Gi))
    return t < 0, 'tr(HG) sign %d' % (1 if t > 0 else (-1 if t < 0 else 0))


def main():
    out = sys.argv[1]
    flagged = []
    for f in sys.argv[2:]:
        for r in json.load(open(f)):
            for p in r['points']:
                if p['min_t'] < -1e-7:
                    flagged.append((r['file'], p['label'], p['worst_word'], p['min_t']))
    res = []
    for fn, label, word, mt in flagged:
        cert = json.load(open(os.path.join(CERTS, fn)))
        cols, bases = Z.build_config(cert)
        P = [q for q in cert['points'] if q['label'] == label][0]
        Gf = Z.parse_matrix(P['G'])
        G = np.array([[float(p) + float(q) * W for (p, q) in row] for row in Gf])
        rays = [cvec(bases[x][o]) for x, o in enumerate(word)]
        H, val = find_H(rays, G)
        ok, why, used = False, '', None
        for D in (10 ** 6, 10 ** 8, 10 ** 10):
            for delta in (Fr(1, 10 ** 7), Fr(1, 10 ** 8), Fr(1, 10 ** 9)):
                Hf = rationalize(H, D, delta)
                ok, why = exact_check(bases, word, Hf, Gf)
                if ok:
                    used = (D, str(delta))
                    break
            if ok:
                break
        rec = {'file': fn, 'label': label, 'word': word, 'wcheck_min_t': mt, 'dual_value': val,
               'exact_outside_W': ok, 'why': why, 'D_delta': used,
               'H_exact_pq': [[[str(x[0]), str(x[1])] for x in row] for row in Hf] if ok else None}
        res.append(rec)
        print(fn, label, word, 'min_t=%.3e dual=%.3e exact_outside_W=%s %s %s' % (mt, val, ok, why, used), flush=True)
        json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
