#!/usr/bin/env python3
"""Unit test of the plane-PSD tests: verify_certs.psd_on_perp (K = Q(sqrt(-3)))
and z4_check.psd_on_plane (Q(w)) against numpy eigenvalues of the compression
of H to a^perp, on random Hermitian H and rays a with small Eisenstein entries."""
import importlib.util, json, os, random, sys
import numpy as np
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from z4_check import PC, E, Fr, psd_on_plane
spec = importlib.util.spec_from_file_location('vc', os.path.join(PC, 'verify_certs.py'))
vc = importlib.util.module_from_spec(spec); spec.loader.exec_module(vc)
random.seed(1)
agree = dis = border = 0
cnt = {'psd': 0, 'notpsd': 0}
for it in range(3000):
    r = lambda: random.randint(-3, 3)
    Hpq = [[None] * 3 for _ in range(3)]
    for i in range(3):
        Hpq[i][i] = (r() + (random.choice([0, 0, 4]) if i == 0 else 0), 0)
        for j in range(i + 1, 3):
            p, q = r(), r()
            Hpq[i][j] = (p, q); Hpq[j][i] = (p - q, -q)  # conj(p + q w) = (p - q) - q w
    a_pq = [(r(), r()) for _ in range(3)]
    if all(x == (0, 0) for x in a_pq):
        continue
    Hk = vc.mat(Hpq); ak = [vc.from_pq(*z) for z in a_pq]
    He = [[E(*z) for z in row] for row in Hpq]; ae = [E(*z) for z in a_pq]
    w = np.exp(2j * np.pi / 3)
    Hn = np.array([[p + q * w for p, q in row] for row in Hpq]); an = np.array([p + q * w for p, q in a_pq])
    an = an / np.linalg.norm(an)
    P = np.eye(3) - np.outer(an, an.conj())
    ev = np.linalg.eigvalsh(P @ Hn @ P)
    # compression has one structural zero (a itself); drop the eigenvalue closest to the a-direction
    vals = sorted(ev, key=abs)[1:]
    num = min(vals) >= -1e-9
    if min(abs(x) for x in vals) < 1e-7:
        border += 1
    k1 = vc.psd_on_perp(Hk, ak); k2 = psd_on_plane(He, ae)
    cnt['psd' if num else 'notpsd'] += 1
    if k1 == k2 == num:
        agree += 1
    else:
        dis += 1
        print('DISAGREE', Hpq, a_pq, k1, k2, ev)
res = {'tests': agree + dis, 'agree': agree, 'disagree': dis, 'near_singular_cases': border, 'counts': cnt}
print(res); json.dump(res, open(os.path.join(HERE, 'z4_unit_psd.json'), 'w'), indent=1)
