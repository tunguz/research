#!/usr/bin/env python3
"""Sanity check of the exact arithmetic in indep_verify_c2.py: for every
(H_j, ray) pair and for S, the exact values tr M, E2(M), det M (M = P H P,
P = (a^dag a) I - a a^dag) and tr S, E2(S), det S are converted to floats
(p + q sqrt3) and compared with numpy; exact sign_q3 is compared with float
signs on random inputs.
Run: python -B crosscheck_exact_vs_float.py <wcert_fourier.json> <out.json>
"""
import json
import math
import random
import sys
from fractions import Fraction as Fr

import numpy as np

import indep_verify_c2 as V


def kfloat(x):
    s3 = math.sqrt(3)
    return complex(float(x[0]) + float(x[1]) * s3, float(x[2]) + float(x[3]) * s3)


def e2np(M):
    return sum(M[i, i] * M[j, j] - M[i, j] * M[j, i] for i in range(3) for j in range(i + 1, 3))


def main():
    certs = json.load(open(sys.argv[1]))
    maxrel = 0.0
    n = 0
    for name in sorted(certs):
        c = certs[name]
        rays = [[V.ray_from_label(r) for r in B] for B in c['exact_rays']]
        Hs = [V.parse_H(H) for H in c['H']]
        for H, w in zip(Hs, c['words']):
            Hn = np.array([[kfloat(H[i][j]) for j in range(3)] for i in range(3)])
            for x, o in enumerate(w):
                a = rays[x][o]
                an = np.array([kfloat(t) for t in a])
                Pn = np.vdot(an, an).real * np.eye(3) - np.outer(an, an.conj())
                Mn = Pn @ Hn @ Pn
                P = V.proj_perp(a)
                M = V.matmul(V.matmul(P, H), P)
                for ex, fl in ((V.tr(M), np.trace(Mn)), (V.e2(M), e2np(Mn)), (V.det(M), np.linalg.det(Mn))):
                    e = kfloat(ex)
                    scale = max(1.0, abs(fl), np.abs(Mn).max() ** 2)
                    maxrel = max(maxrel, abs(e - fl) / scale)
                    n += 1
        S = [[V.Z] * 3 for _ in range(3)]
        for H in Hs:
            for i in range(3):
                for j in range(3):
                    S[i][j] = V.ksub(S[i][j], H[i][j])
        Sn = np.array([[kfloat(S[i][j]) for j in range(3)] for i in range(3)])
        for ex, fl in ((V.tr(S), np.trace(Sn)), (V.e2(S), e2np(Sn)), (V.det(S), np.linalg.det(Sn))):
            maxrel = max(maxrel, abs(kfloat(ex) - fl) / max(1.0, abs(fl)))
            n += 1
    # exact sign vs float sign
    random.seed(7)
    bad = 0
    for _ in range(20000):
        p = Fr(random.randint(-10 ** 6, 10 ** 6), random.randint(1, 1000))
        q = Fr(random.randint(-10 ** 6, 10 ** 6), random.randint(1, 1000))
        f = float(p) + float(q) * math.sqrt(3)
        if abs(f) > 1e-6 and (V.sign_q3(p, q) > 0) != (f > 0):
            bad += 1
    out = {'n_values_compared': n, 'max_relative_discrepancy': maxrel, 'sign_q3_mismatches_of_20000': bad}
    print(out)
    json.dump(out, open(sys.argv[2], 'w'), indent=1)


if __name__ == '__main__':
    main()
