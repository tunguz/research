#!/usr/bin/env python3
"""Independent floating-point re-evaluation of the 29 M1 certificates (numpy only; shares no code with
attack/exact/certify/check_certificates.py).

For random Hermitian positive-definite X (with Im X01 = Im X12 = 0 for phase-fixed certificates):
  1. rebuild every vertex vector numerically from its construction rule (REF / PROPX / CROSS), dividing
     by the product of the 'removed' positive atoms, exactly as the certificate claims, and compare with
     the certificate's own expression polynomials evaluated at X;
  2. recompute every residual V(a)^* M_{m-1} V(b) / g numerically and compare with the certificate's
     residual polynomial evaluated at X;
  3. evaluate both sides of the Positivstellensatz identity at X (LHS from the numerically rebuilt
     residuals, RHS from the atoms computed with numpy) and compare; check RHS > 0.
Also tests the checker's primitive polynomial matrices (MB, adj, det, X^2, adj^2, atoms, powers) against
numpy at random points, by importing the checker read-only.
Writes numeric_recheck.json.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
EX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
CK_DIR = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'attack', 'exact', 'certify'))


def herm_from(x):
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = x
    return np.array([[d0, a01 + 1j * b01, a02 + 1j * b02],
                     [a01 - 1j * b01, d1, a12 + 1j * b12],
                     [a02 - 1j * b02, a12 - 1j * b12, d2]], dtype=complex)


def random_pd(rng, phase_fix, cond_max=50.0):
    while True:
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        H = A @ A.conj().T + 0.3 * np.eye(3)
        if phase_fix:
            # conjugate by a diagonal unitary so that H01 and H12 are real (the certificate's normalisation)
            ph1 = np.exp(-1j * np.angle(H[0, 1]))
            D = np.diag([1.0, ph1, 1.0])
            H = D.conj().T @ H @ D            # H01 -> H01 * ph1 = |H01|
            ph2 = np.exp(-1j * np.angle(H[1, 2]))
            D2 = np.diag([1.0, 1.0, ph2])
            H = D2.conj().T @ H @ D2          # H12 -> |H12|, H01 unchanged
            assert abs(H[0, 1].imag) < 1e-9 and abs(H[1, 2].imag) < 1e-9
        ev = np.linalg.eigvalsh(H)
        if ev[-1] / ev[0] < cond_max:
            x = [H[0, 0].real, H[1, 1].real, H[2, 2].real, H[0, 1].real, H[0, 1].imag,
                 H[0, 2].real, H[0, 2].imag, H[1, 2].real, H[1, 2].imag]
            if phase_fix:
                x[4] = 0.0
                x[8] = 0.0
            return np.array(x), herm_from(x)


def adj(Xm):
    return np.linalg.det(Xm).real * np.linalg.inv(Xm)


def mpow(Xm, n, mode):
    if mode == 'A':
        n = -n
    if n == 0:
        return np.eye(3, dtype=complex)
    base = Xm if n > 0 else adj(Xm)
    return np.linalg.matrix_power(base, abs(n))


def atoms(Xm):
    X2 = Xm @ Xm
    Ad = adj(Xm)
    A2 = Ad @ Ad

    def mn(M, i, j):
        return (M[i, i] * M[j, j] - M[i, j] * M[j, i]).real
    a = {'d0': Xm[0, 0].real, 'd1': Xm[1, 1].real, 'd2': Xm[2, 2].real,
         'm01': mn(Xm, 0, 1), 'm02': mn(Xm, 0, 2), 'm12': mn(Xm, 1, 2), 'det': np.linalg.det(Xm).real,
         'q0': X2[0, 0].real, 'q1': X2[1, 1].real, 'q2': X2[2, 2].real,
         'n01': mn(X2, 0, 1), 'n02': mn(X2, 0, 2), 'n12': mn(X2, 1, 2),
         'p0': A2[0, 0].real, 'p1': A2[1, 1].real, 'p2': A2[2, 2].real}
    return a


def atom_val(nm, x, A):
    if nm.startswith('sq'):
        return x[int(nm[2:])] ** 2
    return A[nm]


def poly_val(lst, x):
    s = 0j
    for item in lst:
        if len(item) == 3:
            m, a, b = item
        else:
            m, a = item
            b = '0'
        from fractions import Fraction
        c = float(Fraction(a)) + 1j * float(Fraction(b))
        s += c * np.prod([x[k] ** e for k, e in enumerate(m)])
    return s


def vt(v):
    return (int(v[0]), int(v[1]))


def check_cert(cert, rng, npts=6):
    mode = cert.get('mode', 'B')
    pf = bool(cert.get('phase_fix'))
    facts = {f['id']: f for f in cert['facts']}
    worst = {'expr_rel': 0.0, 'res_rel': 0.0, 'id_rel': 0.0, 'min_rhs': np.inf}
    for _ in range(npts):
        x, Xm = random_pd(rng, pf)
        A = atoms(Xm)
        V = {}
        for s in cert['expressions']:
            v = vt(s['v'])
            if s['rule'] == 'REF':
                assert v[0] == cert['reference']
                e = np.zeros(3, dtype=complex)
                e[v[1]] = 1.0
                V[v] = e
                continue
            g = np.prod([A[nm] for nm in s['removed']]) if s['removed'] else 1.0
            if s['rule'] == 'PROPX':
                raw = mpow(Xm, s['k'], mode) @ V[vt(s['w'])]
            else:
                vecs = [mpow(Xm, m - 1, mode) @ V[vt(w)] for w, m in zip(s['w'], s['m'])]
                raw = np.conj(np.cross(vecs[0], vecs[1]))
            num = raw / g
            given = np.array([poly_val(c, x) for c in s['expr']])
            sc = max(np.abs(num).max(), np.abs(given).max(), 1e-300)
            worst['expr_rel'] = max(worst['expr_rel'], np.abs(num - given).max() / sc)
            V[v] = num                      # continue with the independently rebuilt vector
        res = []
        for r in cert['residuals']:
            a, b, m = vt(r['a']), vt(r['b']), r['m']
            g = np.prod([A[nm] for nm in r['removed']]) if r['removed'] else 1.0
            val = np.vdot(V[a], mpow(Xm, m - 1, mode) @ V[b]) / g
            pv = poly_val(r['poly'], x)
            sc = max(abs(val), abs(pv), 1e-300)
            worst['res_rel'] = max(worst['res_rel'], abs(val - pv) / sc)
            res.append(val)
        ps = cert['positivstellensatz']
        lhs = 0.0
        for mlt in ps['multipliers']:
            lam = poly_val([[mu, c, '0'] for mu, c in mlt['poly']], x).real
            comp = res[mlt['residual']].real if mlt['part'] == 're' else res[mlt['residual']].imag
            lhs += lam * comp
        rhs = 0.0
        scale = 0.0
        from fractions import Fraction
        for t in ps['terms']:
            c = float(Fraction(t['coef']))
            tv = c * np.prod([atom_val(nm, x, A) for nm in t['atoms']]) if t['atoms'] else c
            rhs += tv
            scale += abs(tv)
        worst['id_rel'] = max(worst['id_rel'], abs(lhs - rhs) / max(scale, 1e-300))
        worst['min_rhs'] = min(worst['min_rhs'], rhs)
    return worst


def primitives_test(rng):
    sys.path.insert(0, CK_DIR)
    import check_certificates as CK
    out = {}
    worst = 0.0

    def ev(p, x):
        return sum((float(a) + 1j * float(b)) * np.prod([x[k] ** e for k, e in enumerate(m)])
                   for m, (a, b) in p.items())
    for _ in range(5):
        x, Xm = random_pd(rng, False)
        num = {'MB': Xm, 'ADJ': adj(Xm), 'MB2': Xm @ Xm, 'ADJ2': adj(Xm) @ adj(Xm)}
        for nm, M in (('MB', CK.MB), ('ADJ', CK.ADJ), ('MB2', CK.MB2), ('ADJ2', CK.ADJ2)):
            P = np.array([[ev(M[r][c], x) for c in range(3)] for r in range(3)])
            worst = max(worst, np.abs(P - num[nm]).max() / np.abs(num[nm]).max())
        worst = max(worst, abs(ev(CK.DET, x) - np.linalg.det(Xm)) / abs(np.linalg.det(Xm)))
        A = atoms(Xm)
        for k, p in CK.STRICT.items():
            worst = max(worst, abs(ev(p, x) - A[k]) / max(abs(A[k]), 1e-12))
            assert A[k] > 0
        for n in range(-4, 5):
            for mode in ('A', 'B'):
                v = [CK.P_const(1), CK.P_const(2, 1), CK.P_const(-1, 3)]
                pv = CK.apply_power(n, v, mode)
                got = np.array([ev(c, x) for c in pv])
                want = mpow(Xm, n, mode) @ np.array([1, 2 + 1j, -1 + 3j])
                worst = max(worst, np.abs(got - want).max() / np.abs(want).max())
                # positive proportionality with the true K^n coordinates (N = X in mode B, X^-1 in mode A)
                N = Xm if mode == 'B' else np.linalg.inv(Xm)
                true = np.linalg.matrix_power(N, n) if n >= 0 else np.linalg.matrix_power(np.linalg.inv(N), -n)
                tv = true @ np.array([1, 2 + 1j, -1 + 3j])
                ratio = want / tv
                assert np.allclose(ratio, ratio[0]) and abs(ratio[0].imag) < 1e-9 * abs(ratio[0]) and ratio[0].real > 0
        xv = [CK.P_const(1, 2), CK.P_const(0, 1), CK.P_const(3)]
        yv = [CK.P_const(2), CK.P_const(1, 1), CK.P_const(-1, 0)]
        cr = np.array([ev(c, x) for c in CK.cross(xv, yv)])
        worst = max(worst, np.abs(cr - np.cross([1 + 2j, 1j, 3], [2, 1 + 1j, -1])).max())
        hv = ev(CK.herm(xv, yv), x)
        worst = max(worst, abs(hv - np.vdot([1 + 2j, 1j, 3], [2, 1 + 1j, -1])))
    out['primitives_max_rel_err'] = float(worst)
    return out


def main():
    rng = np.random.default_rng(20261207)
    res = {'primitives': primitives_test(rng), 'certificates': {}}
    for i in range(29):
        cert = json.load(open(os.path.join(EX, 'certificates', f'M1_core{i:04d}.json')))
        w = check_cert(cert, rng)
        res['certificates'][i] = {k: float(v) for k, v in w.items()}
        print(i, cert.get('mode'), 'pf' if cert.get('phase_fix') else '  ', {k: f'{v:.2e}' for k, v in w.items()}, flush=True)
    W = res['certificates'].values()
    res['max'] = {k: max(w[k] for w in W) for k in ('expr_rel', 'res_rel', 'id_rel')}
    res['min_rhs'] = min(w['min_rhs'] for w in W)
    print('primitives', res['primitives'])
    print('max', res['max'], 'min_rhs', res['min_rhs'])
    json.dump(res, open(os.path.join(HERE, 'numeric_recheck.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
