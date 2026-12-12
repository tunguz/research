#!/usr/bin/env python3
"""Plane-check controls for indep_verify_c1.py.
(a) unit tests of the exact 2x2 PSD test on a^perp for synthetic Z;
(b) for certificates (my own, my_cert.json) whose E(K) contains a plane a^perp,
    subtract t*u0 u0^dag (u0 = numerical min-eigenvector of Z on a^perp,
    t = lambda_min + 0.25, rationalized) so that the plane block becomes
    indefinite while the line constraints are expected to survive; run the
    verifier and record the first failure reason (should be 'plane not PSD').
Usage: python -B plane_control.py my_cert.json
"""
import copy
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify_c1 as V  # noqa: E402


def plane_psd(Z, a):
    for k in range(3):
        pass
    cands = []
    for k in range(3):
        ek = [V.zeta12x2(0) if i == k else V.ZERO for i in range(3)]
        cands.append(V.vconj(V.cross(a, ek)))
    for i in range(3):
        for j in range(i + 1, 3):
            u, v = cands[i], cands[j]
            if not V.is_zero_vec(u) and not V.is_zero_vec(v) and not V.parallel(u, v):
                g11, g22, g12 = V.form(Z, u, u), V.form(Z, v, v), V.form(Z, u, v)
                det = V.qsub(V.qmul(g11, g22), V.qmul(g12, V.qconj(g12)))
                return V.sign_real(g11) >= 0 and V.sign_real(g22) >= 0 and V.sign_real(det) >= 0
    raise AssertionError


def main():
    out = {}
    # (a) unit tests
    e0 = [V.zeta12x2(0), V.ZERO, V.ZERO]
    f1 = [V.zeta12x2(0), V.zeta12x2(4), V.zeta12x2(8)]           # 2*(1, w, w^2)
    D = lambda a, b, c: [[(a, 0, 0, 0), V.ZERO, V.ZERO], [V.ZERO, (b, 0, 0, 0), V.ZERO], [V.ZERO, V.ZERO, (c, 0, 0, 0)]]
    tests = [
        ('diag(-5,1,1) on e0^perp is PSD', plane_psd(D(-5, 1, 1), e0), True),
        ('diag(1,-1,1) on e0^perp not PSD', plane_psd(D(1, -1, 1), e0), False),
        ('diag(1,1,-1) on e0^perp not PSD', plane_psd(D(1, 1, -1), e0), False),
        ('diag(9,0,0) on e0^perp is PSD (zero block)', plane_psd(D(9, 0, 0), e0), True),
    ]
    # Z = I - 3 f f^dag/|f|^2 * s : on f^perp equals I (PSD) for any s; Z = -I + 2 f f^dag/|f|^2... on f^perp = -I (not PSD)
    # f f^dag has entries (1/3) w^{j-k}: use J = 3 * f f^dag / |f|^2 with entries w^{j-k} (in Z[w])
    w = lambda n: tuple(x for x in V.zeta12x2(4 * n))           # 2*w^n
    J = [[w(j - k) for k in range(3)] for j in range(3)]       # 2*w^{j-k} = 2*(3 f f^dag/|f|^2)
    Zp = [[V.qsub((2 if j == k else 0, 0, 0, 0), J[j][k]) if False else V.qsub(J[j][k], (0, 0, 0, 0)) for k in range(3)] for j in range(3)]
    # Zp = J (rank one along f): on f^perp it is 0 -> PSD;  Zn = J - 2I: on f^perp it is -2I -> not PSD
    Zn = [[V.qsub(J[j][k], (2 if j == k else 0, 0, 0, 0)) for k in range(3)] for j in range(3)]
    tests.append(('rank-one along f is PSD on f^perp', plane_psd(Zp, f1), True))
    tests.append(('J - 2I is not PSD on f^perp', plane_psd(Zn, f1), False))
    out['unit_tests'] = [{'test': t, 'got': g, 'expected': e, 'ok': g == e} for t, g, e in tests]
    # (b) end-to-end plane mutations
    certpath = sys.argv[1]
    cert = json.load(open(certpath))
    S = V.main(certpath=certpath, return_setup=True)
    supp, lmask, pmask, planes = S['supp'], S['lmask'], S['pmask'], S['planes']
    idx = {w_: t for t, w_ in enumerate(supp)}
    tmpdir = tempfile.mkdtemp(prefix='c1plane_', dir='/private/tmp/claude-501/s/047177606681/scratchpad')
    muts = []
    for n, c in enumerate(cert['certificates']):
        K = sum(1 << idx[w_] for w_ in c['set'])
        Ps = [q for q, mk in enumerate(pmask) if (mk & K) == K]
        if not Ps:
            continue
        q = Ps[0]
        a = np.array([V.qc(x) for x in planes[q]])
        a = a / np.linalg.norm(a)
        Zn_ = np.array([[complex(float(Fraction(p)), float(Fraction(r))) for p, r in row] for row in c['Z']])
        # orthonormal basis of a^perp
        Q = np.linalg.svd(a.reshape(1, 3).conj())[2][1:].conj().T          # 3x2, columns orthonormal, orthogonal to a
        B = Q.conj().T @ Zn_ @ Q
        lam, vec = np.linalg.eigh(B)
        u0 = Q @ vec[:, 0]
        t = lam[0] + 0.25
        P = np.outer(u0, u0.conj())
        mc = copy.deepcopy(cert)
        Zc = mc['certificates'][n]['Z']
        den = 1 << 20
        for i in range(3):
            for j in range(i, 3):
                re = Fraction(Zc[i][j][0]) - Fraction(round(t * P[i, j].real * den), den)
                im = Fraction(Zc[i][j][1]) - Fraction(round(t * P[i, j].imag * den), den) if i != j else Fraction(0)
                Zc[i][j] = [str(re), str(im)]
                if i != j:
                    Zc[j][i] = [str(re), str(-im)]
        p_in = os.path.join(tmpdir, 'pm_%d.json' % n)
        p_out = os.path.join(tmpdir, 'pm_%d_out.json' % n)
        json.dump(mc, open(p_in, 'w'))
        r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'indep_verify_c1.py'), p_in, p_out],
                           capture_output=True, text=True)
        res = json.load(open(p_out))
        why = res['failures_sample'][0][0] if res['failures_sample'] else None
        muts.append({'certificate': n, 'set': c['set'], 'plane': q, 'lambda_min_block': float(lam[0]),
                     'rejected': r.returncode != 0, 'first_failure_reason': why})
        if len(muts) >= 6:
            break
    out['plane_mutations'] = muts
    out['all_ok'] = all(x['ok'] for x in out['unit_tests']) and all(m['rejected'] for m in muts)
    out['n_plane_specific_rejections'] = sum(1 for m in muts if m['first_failure_reason'] == 'plane not PSD')
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(HERE, 'plane_control.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
