#!/usr/bin/env python3
"""My own separators for every minimal heavy closed set (independent of the
track's Z matrices): SCS (not Clarabel) on a Frobenius-bounded formulation,
rationalized with power-of-two denominators, then checked exactly with the
arithmetic of indep_verify_c1.py.  Writes my_cert.json in the same two-field
format ('mu_numerators_over_18' copied from the track = the dual weights,
'certificates' = my separators), to be re-checked by indep_verify_c1.py.

Usage: python -B sep_search.py TRACK_CERT.json OUT_CERT.json
"""
import json
import os
import sys
import time
from fractions import Fraction

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify_c1 as V  # noqa: E402

FRO = float(os.environ.get('SEP_FRO', '500'))   # Frobenius bound on Z at trace -1 (first run used 10: too tight)


def numvec(v):
    return np.array([V.qc(x) for x in v])


def exact_check(Zfr, Ls, Ps, lines, pbases):
    from math import gcd
    L = 1
    for row in Zfr:
        for p, q in row:
            for fr in (p, q):
                L = L * fr.denominator // gcd(L, fr.denominator)
    Z = [[(int(p * L), int(q * L), 0, 0) for p, q in row] for row in Zfr]
    tr = V.qadd(V.qadd(Z[0][0], Z[1][1]), Z[2][2])
    if V.sign_real(tr) >= 0:
        return False
    for g in Ls:
        if V.sign_real(V.form(Z, lines[g], lines[g])) < 0:
            return False
    for q in Ps:
        u, v = pbases[q]
        g11, g22, g12 = V.form(Z, u, u), V.form(Z, v, v), V.form(Z, u, v)
        det = V.qsub(V.qmul(g11, g22), V.qmul(g12, V.qconj(g12)))
        if V.sign_real(g11) < 0 or V.sign_real(g22) < 0 or V.sign_real(det) < 0:
            return False
    return True


def main():
    import cvxpy as cp
    track, out = sys.argv[1], sys.argv[2]
    t0 = time.time()
    S = V.main(certpath=track, return_setup=True)
    lines, planes, lmask, pmask = S['lines'], S['planes'], S['lmask'], S['pmask']
    supp, minimal = S['supp'], S['minimal']
    # plane bases (exact, same construction as the verifier) and orthonormal numeric versions
    pbases = []
    for a in planes:
        cands = []
        for k in range(3):
            ek = [V.zeta12x2(0) if i == k else V.ZERO for i in range(3)]
            cands.append(V.vconj(V.cross(a, ek)))
        done = False
        for i in range(3):
            for j in range(i + 1, 3):
                u, v = cands[i], cands[j]
                if not done and not V.is_zero_vec(u) and not V.is_zero_vec(v) and not V.parallel(u, v):
                    pbases.append((u, v))
                    done = True
    nl = [numvec(p) / np.linalg.norm(numvec(p)) for p in lines]
    nP = []
    for (u, v) in pbases:
        Q, _ = np.linalg.qr(np.array([numvec(u), numvec(v)]).T)
        nP.append(Q)
    certs = []
    nfail = 0
    stats = {'sizes_E': [], 'den': [], 'margin': []}
    for it, K in enumerate(minimal):
        Ls = [g for g, mk in enumerate(lmask) if (mk & K) == K]
        Ps = [q for q, mk in enumerate(pmask) if (mk & K) == K]
        stats['sizes_E'].append((len(Ls), len(Ps)))
        Z = cp.Variable((3, 3), hermitian=True)
        d = cp.Variable()
        cons = [cp.real(cp.trace(Z)) == -1, cp.norm(Z, 'fro') <= FRO, d <= 1]
        for g in Ls:
            p = nl[g]
            cons.append(cp.real(p.conj() @ Z @ p) >= d)
        for q in Ps:
            U = nP[q]
            cons.append(U.conj().T @ Z @ U - d * np.eye(2) >> 0)
        prob = cp.Problem(cp.Maximize(d), cons)
        try:
            prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
        except Exception as e:  # noqa: BLE001
            print('solver error', e, flush=True)
        ok = False
        if d.value is not None and d.value > 1e-7:
            Zv = (Z.value + Z.value.conj().T) / 2
            for den in [2 ** k for k in range(2, 31, 2)]:
                Zfr = [[None] * 3 for _ in range(3)]
                for i in range(3):
                    Zfr[i][i] = (Fraction(round(Zv[i, i].real * den), den), Fraction(0))
                    for j in range(i + 1, 3):
                        re = Fraction(round(Zv[i, j].real * den), den)
                        im = Fraction(round(Zv[i, j].imag * den), den)
                        Zfr[i][j] = (re, im)
                        Zfr[j][i] = (re, -im)
                if exact_check(Zfr, Ls, Ps, lines, pbases):
                    certs.append({'set': [supp[t] for t in range(len(supp)) if (K >> t) & 1],
                                  'Z': [[[str(p), str(q)] for p, q in row] for row in Zfr]})
                    stats['den'].append(den)
                    stats['margin'].append(float(d.value))
                    ok = True
                    break
        if not ok:
            nfail += 1
            certs.append({'set': [supp[t] for t in range(len(supp)) if (K >> t) & 1], 'Z': None,
                          'status': prob.status, 'margin': None if d.value is None else float(d.value)})
            print('no exact separator for minimal set', it, prob.status, d.value, flush=True)
        if it % 200 == 0:
            print('progress', it, len(minimal), 'fails', nfail, '%.1fs' % (time.time() - t0), flush=True)
    tc = json.load(open(track))
    outd = {'name': tc['name'], 'note': 'separators computed independently (SCS, power-of-two rationalization)',
            'exact_rays': tc['exact_rays'], 'mu_numerators_over_18': tc['mu_numerators_over_18'],
            'certificates': certs}
    json.dump(outd, open(out, 'w'))
    E = np.array(stats['sizes_E'])
    summ = {'minimal_sets': len(minimal), 'separators_found': len(minimal) - nfail, 'failed': nfail,
            'E_lines_min_max_mean': [int(E[:, 0].min()), int(E[:, 0].max()), float(E[:, 0].mean())],
            'E_planes_min_max_mean': [int(E[:, 1].min()), int(E[:, 1].max()), float(E[:, 1].mean())],
            'n_sets_with_empty_E': int(((E[:, 0] + E[:, 1]) == 0).sum()),
            'margin_min': min(stats['margin']) if stats['margin'] else None,
            'den_max': max(stats['den']) if stats['den'] else None,
            'time_s': round(time.time() - t0, 1)}
    print(json.dumps(summ, indent=1))
    json.dump(summ, open(out.replace('.json', '_summary.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
