#!/usr/bin/env python3
"""EXACT check that a word of E57 [1,4,11,12,16,17] is unexcludable at G = I:
a Hermitian H over Q(omega) with H >= 0 on a^perp for every ray a of the word and
tr H < 0.  (If I = sum_x P_x with P_x >= 0 on a_x^perp then tr H = sum tr(H P_x) >= 0.)
Float SDP (cvxpy/Clarabel) for H, rounding to Q(omega) (denominator 10^6), exact
check with verify_wempty's exact arithmetic (plane, psd_on).
Usage: python dead_at_I_cert.py 1,4,11,12,16,17 1,1,0,0,0,0 out.json"""
import json
import os
import sys
from fractions import Fraction

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
import cvxpy as cp  # noqa: E402

sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate')
import verify_wempty as VW  # noqa: E402

OM = np.exp(2j * np.pi / 3)
S3 = np.sqrt(3) / 2


def qc(x):
    return complex(float(x.p) + float(x.q) * OM)


def main():
    idx = [int(t) for t in sys.argv[1].split(',')]
    w = [int(t) for t in sys.argv[2].split(',')]
    rays, bases = VW.library('e57')
    al = [[rays[k] for k in bases[b]] for b in idx]
    m = len(al)
    H = cp.Variable((3, 3), hermitian=True)
    t = cp.Variable()
    cons = [cp.real(cp.trace(H)) == -1]
    for x in range(m):
        u, v = VW.plane(al[x][w[x]])
        B = np.array([[qc(z) for z in u], [qc(z) for z in v]]).T
        B = B / np.linalg.norm(B, axis=0)
        cons.append(B.conj().T @ H @ B - t * np.eye(2) >> 0)
    pr = cp.Problem(cp.Maximize(t), cons + [t <= 1])
    pr.solve(solver=cp.CLARABEL)
    Hf = H.value
    # round to Q(omega): z = p + q*omega, q = Im z / (sqrt3/2), p = Re z + q/2
    Hq = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            z = Hf[i, j]
            if i == j:
                Hq[i][j] = VW.Q(Fraction(float(z.real)).limit_denominator(10 ** 6), 0, True)
            elif i < j:
                q = z.imag / S3
                p = z.real + q / 2
                Hq[i][j] = VW.Q(Fraction(float(p)).limit_denominator(10 ** 6), Fraction(float(q)).limit_denominator(10 ** 6), True)
    for i in range(3):
        for j in range(i):
            Hq[i][j] = Hq[j][i].conj()
    tr = Hq[0][0] + Hq[1][1] + Hq[2][2]
    ok = tr.isreal() and tr.p < 0
    for x in range(m):
        u, v = VW.plane(al[x][w[x]])
        ok = ok and VW.psd_on(Hq, u, v)
    res = {'lib': 'e57', 'idx': idx, 'word': w, 'float_margin_t': float(t.value), 'exact_trace': str(tr.p),
           'H': [[[str(Hq[i][j].p), str(Hq[i][j].q)] for j in range(3)] for i in range(3)],
           'exact_unexcludable_at_I': bool(ok)}
    json.dump(res, open(sys.argv[3], 'w'), indent=1)
    print(json.dumps({k: res[k] for k in res if k != 'H'}))


if __name__ == '__main__':
    main()
