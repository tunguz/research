#!/usr/bin/env python3
"""Sanity tests of the independent checker's arithmetic and PSD tests (skeptic Z2)."""
import random
import numpy as np
from fractions import Fraction as Fr
import indep_verify as IV

random.seed(0)
def rnd():
    return IV.E(Fr(random.randint(-9, 9), random.randint(1, 5)), Fr(random.randint(-9, 9), random.randint(1, 5)))
bad = 0
for _ in range(2000):
    x, y = rnd(), rnd()
    bad += abs((x * y).c() - x.c() * y.c()) > 1e-9
    bad += abs((x + y).c() - (x.c() + y.c())) > 1e-9
    bad += abs(x.conj().c() - x.c().conjugate()) > 1e-9
print('arithmetic mismatches:', bad)
# PSD-on-plane and line tests vs numpy on random Hermitian H and random rays
mism = 0
for _ in range(300):
    a = [rnd() for _ in range(3)]
    b = [rnd() for _ in range(3)]
    if all(t.iszero() for t in a) or all(t.iszero() for t in b) or IV.parallel(a, b):
        continue
    H = [[None]*3 for _ in range(3)]
    for i in range(3):
        H[i][i] = IV.E(Fr(random.randint(-5, 9), random.randint(1, 3)))
        for j in range(i+1, 3):
            H[i][j] = rnd(); H[j][i] = H[i][j].conj()
    Hc = np.array([[H[i][j].c() for j in range(3)] for i in range(3)])
    ac = np.array([t.c() for t in a]); bc = np.array([t.c() for t in b])
    # plane: numpy projector
    P = np.eye(3) - np.outer(ac, ac.conj()) / np.vdot(ac, ac)
    ev = np.linalg.eigvalsh(P @ Hc @ P)
    num = ev.min() >= -1e-9
    if abs(ev.min()) > 1e-7:
        mism += (num != IV.psd_on_plane(H, a))
    v = IV.line(a, b); vc = np.array([t.c() for t in v])
    assert abs(np.vdot(ac, vc)) < 1e-9 and abs(np.vdot(bc, vc)) < 1e-9
    val = np.vdot(vc, Hc @ vc).real
    if abs(val) > 1e-7:
        mism += ((val >= 0) != (IV.form(H, v, v).re() >= 0))
    S = [[H[i][j] for j in range(3)] for i in range(3)]
    ok, _ = IV.charpoly_pd(S)
    evH = np.linalg.eigvalsh(Hc)
    if abs(evH.min()) > 1e-7:
        mism += (ok != (evH.min() > 0))
print('PSD/line/PD test mismatches vs numpy:', mism)
