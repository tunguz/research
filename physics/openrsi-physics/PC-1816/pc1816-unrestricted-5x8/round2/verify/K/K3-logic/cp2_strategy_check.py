#!/usr/bin/env python3
"""Scope probe for claim K3(b): configurations built from rotated symmetric E' copies that defeat EVERY
top-block common-ray variant (asym with P = Alice, asym with P = Bob, threshold 1/2 for all inputs), and a
common ray e in CP^2 (nonzero third component) that nevertheless yields a perfect deterministic strategy
inside the quantum support.  NUMERICAL (floating point), but the final certificate is simple:
explicit e, explicit selected outcomes, all Alice-Bob Born probabilities of the selected pairs > 0.

Model (A1 / track K conventions): state psi = sum_i s_i |ii> / ||s||, D = diag(s); a frame is a list of rows
v with sum v v^dag = D; Alice effect alpha alpha^dag with alpha = conj(D^-1/2 v), Bob effect beta beta^dag
with beta = D^-1/2 v; then p(a,b|x,y) = |<alpha (x) beta | psi>|^2 = |v_b^dag v_a|^2 / ||s||^2.
Writes cp2_strategy.json.
"""
import json
import os

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))


def cray(n):
    th = np.arccos(np.clip(n[2], -1, 1))
    ph = np.arctan2(n[1], n[0])
    return np.array([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2)])


def sym_frame(alpha_dir, x):
    u = np.array([np.cos(alpha_dir), np.sin(alpha_dir), 0.0])
    rows = []
    for h in (u, -u):
        w = cray(h)
        for sg in (1, -1):
            rows.append(np.concatenate([w, [sg * np.sqrt(x / 2)]]) / np.sqrt(2))
    V = np.array(rows)
    assert np.allclose(V.T @ V.conj(), np.diag([1, 1, x]), atol=1e-12)
    return V


def ray(p):
    psi, phi, t, chi = p
    c = np.array([np.cos(psi / 2), np.exp(1j * phi) * np.sin(psi / 2)])
    return np.concatenate([np.cos(t) * c, [np.sin(t) * np.exp(1j * chi)]])


def rvals(V, e):
    return np.abs(V.conj() @ e) ** 2 / np.sum(np.abs(V) ** 2, axis=1)


def a_auto(e, x):
    return float(np.sum(np.array([1, 1, x]) * np.abs(e) ** 2) / (2 + x))


def margins(Fs, e, thr):
    return min(rvals(V, e).max() - thr for V in Fs)


def best(f, starts):
    b, arg = -np.inf, None
    for p0 in starts:
        o = minimize(lambda p: -f(p), p0, method='Nelder-Mead', options=dict(xatol=1e-11, fatol=1e-14, maxiter=8000))
        if -o.fun > b:
            b, arg = -o.fun, o.x.copy()
    return b, arg


def run_case(nX, nY, x, bob_offset, rng):
    A = [sym_frame(j * np.pi / nX, x) for j in range(nX)]
    B = [sym_frame(j * np.pi / nY + bob_offset, x) for j in range(nY)]
    T = 2 + x
    thr_asym = 1 - 1 / T            # top-block asym threshold at s1=s2=1
    top_starts = [np.array([np.arccos(rng.uniform(-1, 1)), rng.uniform(0, 2 * np.pi), 0, 0]) for _ in range(60)]
    top_starts += [np.array([np.pi / 2, ph, 0, 0]) for ph in np.linspace(0, np.pi, 181)]
    res = dict(nX=nX, nY=nY, x=x, bob_offset=bob_offset)
    # ---- top-block variants (t = 0): maximise min margin over n; equator scan is dense (worst points are there)
    ftop = lambda Fs, thr: (lambda p: margins(Fs, ray([p[0], p[1], 0, 0]), thr))
    for name, Fs, thr in (('asym_P_Alice', A, thr_asym), ('asym_P_Bob', B, thr_asym), ('half_all', A + B, 0.5)):
        f = ftop(Fs, thr)
        scan = max(f([np.pi / 2, ph]) for ph in np.linspace(0, 2 * np.pi, 20001))
        b, _ = best(lambda p: f(p[:2]), [s[:2] for s in top_starts])
        res['topblock_' + name] = dict(max_min_margin=max(b, scan), defeated=bool(max(b, scan) <= 1e-12))
    # ---- CP^2 rays
    cp_starts = [np.array([np.arccos(rng.uniform(-1, 1)), rng.uniform(0, 2 * np.pi), rng.uniform(0, np.pi / 2),
                           rng.uniform(0, 2 * np.pi)]) for _ in range(80)]
    out = {}
    for name in ('asym_P_Alice', 'half_all'):
        if name == 'asym_P_Alice':
            f = lambda p: margins(A, ray(p), 1 - a_auto(ray(p), x))
        else:
            f = lambda p: margins(A + B, ray(p), 0.5)
        b, arg = best(f, cp_starts)
        e = ray(arg)
        e = e / np.linalg.norm(e)
        rec = dict(min_margin=b, e_real=list(map(float, e.real)), e_imag=list(map(float, e.imag)),
                   third_component_weight=float(abs(e[2]) ** 2))
        if b > 1e-9:
            # deterministic selection
            if name == 'asym_P_Alice':
                cA = 1 - a_auto(e, x)
                selA = [int(np.argmax(rvals(V, e))) for V in A]
                selB = [int(np.argmax(rvals(V, e))) for V in B]
                assert all(rvals(V, e)[i] > cA for V, i in zip(A, selA))
                assert all(rvals(V, e)[i] >= a_auto(e, x) - 1e-12 for V, i in zip(B, selB))
            else:
                selA = [int(np.argmax(rvals(V, e))) for V in A]
                selB = [int(np.argmax(rvals(V, e))) for V in B]
                assert all(rvals(V, e)[i] > 0.5 for V, i in zip(A + B, selA + selB))
            s = np.array([1.0, 1.0, x])
            psi = np.zeros(9, dtype=complex)
            for i in range(3):
                psi[4 * i] = s[i]
            psi /= np.linalg.norm(psi)
            Dmh = 1 / np.sqrt(s)
            pmin = np.inf
            pmat = []
            for xa, V in enumerate(A):
                va = V[selA[xa]]
                alpha = np.conj(Dmh * va)
                EA = np.outer(alpha, alpha.conj())
                row = []
                for yb, W in enumerate(B):
                    vb = W[selB[yb]]
                    beta = Dmh * vb
                    EB = np.outer(beta, beta.conj())
                    p = float(np.real(psi.conj() @ np.kron(EA, EB) @ psi))
                    p2 = abs(np.vdot(vb, va)) ** 2 / np.sum(s ** 2)
                    assert abs(p - p2) < 1e-12
                    row.append(p)
                    pmin = min(pmin, p)
                pmat.append(row)
            # POVM completeness checks
            for V in A:
                M = sum(np.outer(np.conj(Dmh * v), np.conj(Dmh * v).conj()) for v in V)
                assert np.allclose(M, np.eye(3), atol=1e-12)
            for W in B:
                M = sum(np.outer(Dmh * v, (Dmh * v).conj()) for v in W)
                assert np.allclose(M, np.eye(3), atol=1e-12)
            rec.update(selA=selA, selB=selB, min_born_selected_pairs=pmin, perfect_classical_in_support=bool(pmin > 1e-9))
        out[name] = rec
    res['cp2'] = out
    return res


def main():
    rng = np.random.default_rng(777)
    cases = [(3, 3, 0.6, np.pi / 6), (3, 3, 0.75, np.pi / 6), (5, 8, 0.40, np.pi / 16), (5, 8, 0.50, np.pi / 16),
             (4, 11, 0.45, np.pi / 22), (6, 7, 0.46, np.pi / 14)]
    allres = []
    for c in cases:
        r = run_case(*c, rng)
        print(json.dumps(r, default=float), flush=True)
        allres.append(r)
        json.dump(allres, open(os.path.join(HERE, 'cp2_strategy.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
