#!/usr/bin/env python3
"""K4-stress step 3: the proof's classical selection just OUTSIDE each new condition, for all six
rules (the track's part C covered symH/T1, asymH/T2, asymF/T4, pdF/T5 only; here also symF/T3 and
pdH/T6), with frames that maximise the single-input bad set AT THE TESTED SPECTRUM (the track
re-filtered frames optimised at (1, 0.97, 0.06)), random U(2) rotations at s1 = s2, tight
two-outcome frames at s1 = s2, extremal E/E', and random POVMs.

Independent implementation: own grid, own overlaps |e^dag v|^2/|v|^2 from vectors, own thresholds
(indep.theta_coef), own Born probabilities from explicit POVM elements and the state.
Positive controls (selection MUST fail): Cabello's five Alice bases at the maximally entangled state
for the asymF/pdF selection with Alice as the high party; k rotated tight zone frames covering S^2.
Writes results/multi_stress.json.  NUMERICAL.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import core as C
import indep as I

ALL_INPUTS = ('symH', 'symF')          # union over all m inputs at theta = 1/2


def fib(N, hemi, rot=0.0):
    k = np.arange(N)
    z = (k + 0.5) / N if hemi else -1 + (2 * k + 1) / N
    ph = rot + np.pi * (3 - np.sqrt(5)) * k
    r = np.sqrt(np.clip(1 - z * z, 0, None))
    return np.stack([r * np.cos(ph), r * np.sin(ph), z], axis=1)


def rays(G):
    t = np.arccos(np.clip(G[:, 2], -1, 1))
    f = np.arctan2(G[:, 1], G[:, 0])
    return np.stack([np.cos(t / 2), np.exp(1j * f) * np.sin(t / 2), np.zeros(len(G))], axis=1)


def rmat(V, Er):
    """r[n, i] = |e_n^dag v_i|^2 / |v_i|^2, directly from vectors."""
    num = np.abs(Er.conj() @ V.T) ** 2
    return num / np.sum(np.abs(V) ** 2, axis=1)[None, :]


def spectrum_outside(rule, k, m, slack, mode, rng):
    """s1 = 1; violates the rule's condition by the factor (1 + slack)."""
    if rule == 'symH':                                      # T1: s1 < m s3
        s3 = 1 / (m * (1 + slack)); s2 = 1.0 if mode == 0 else rng.uniform(s3, 1)
    elif rule == 'symF':                                    # T3: 2 s1 < m (Delta + s3)
        tot = 2 / (m * (1 + slack)); Dl = 0.0 if mode == 0 else rng.uniform(0, 0.9 * tot)
        s3, s2 = tot - Dl, 1 - Dl
    elif rule == 'asymH':                                   # T2: s1 < 2k s3
        s3 = 1 / (2 * k * (1 + slack)); s2 = 1.0 if mode == 0 else rng.uniform(s3, 1)
    elif rule == 'asymF':                                   # T4: s1 < k (Delta + s3)
        tot = 1 / (k * (1 + slack)); Dl = 0.0 if mode == 0 else rng.uniform(0, 0.9 * tot)
        s3, s2 = tot - Dl, 1 - Dl
    elif rule in ('pdF', 'pdH'):                            # T5 / T6 by bisection on s3
        Dl = 0.0 if mode == 0 else rng.uniform(0, 0.12)
        lo, hi = 1e-9, 1.0
        for _ in range(200):
            s3 = (lo + hi) / 2
            T = 2 - Dl + s3
            lhs = (k * (Dl + s3) * T if rule == 'pdF' else 2 * k * s3 * T) * (1 + slack)
            if lhs < 2 + s3:
                lo = s3
            else:
                hi = s3
        s3, s2 = lo, 1 - Dl
    if s3 > s2 or s3 <= 0:
        return None
    return np.array([1.0, s2, s3])


def condition_violated(rule, s, k, m):
    s1, s2, s3, S, Dl, T = I.sp(s)
    return {'symH': not (s1 < m * s3), 'symF': not (2 * s1 < m * (Dl + s3)), 'asymH': not (s1 < 2 * k * s3),
            'asymF': not (s1 < k * (Dl + s3)), 'pdF': not (s1 * (2 * s1 + s3) < k * (Dl + s3) * T),
            'pdH': not (s1 * (2 * s1 + s3) < 2 * k * s3 * T)}[rule]


def rotate(V, s, rng):
    ph = np.exp(1j * rng.uniform(0, 2 * np.pi, 3))
    V = V * ph[None, :]
    if abs(s[0] - s[1]) < 1e-15:
        U = C.random_isometry(2, 2, rng)
        V = np.concatenate([V[:, :2] @ U.T, V[:, 2:]], axis=1)
    assert I.resolves(V, s, 1e-9)
    return V


def optimised(rule, s, rng, cache):
    key = (rule, tuple(np.round(s, 12)))
    if key not in cache:
        bd = I.bound(rule, s)
        best, bx = -1, None
        for K, kind in ((2, 'E'), (3, 'Ep'), (3, 'r')):
            x0 = rng.normal(size=5 * K) if kind == 'r' else \
                np.concatenate([np.eye(K, 2).ravel(), np.zeros(2 * K), np.eye(K)[0 if kind == 'E' else 1]]) + 0.05 * rng.normal(size=5 * K)
            Nz = int(min(20000, max(1500, 80 / bd)))
            f = lambda x: -I.measure_mid(I.frame_from_params(x, K, s), rule, s, Nz)
            o = minimize(f, x0, method='Nelder-Mead', options=dict(maxfev=300, adaptive=True))
            if -o.fun > best:
                best, bx = -o.fun, (o.x, K)
        V = I.frame_from_params(bx[0], bx[1], s)
        cache[key] = (V, I.measure_quad(V, rule, s, 1e-11, 1e-9)[0] / bd)
    return cache[key]


def two_outcome(s, rng):
    h = rng.normal(size=3); h /= np.linalg.norm(h)
    q1 = rng.uniform(0, s[2])
    return C.frame_from_data([(s[0], h, q1), (s[0], -h, s[2] - q1)], s)


def select(frames, parties, rule, s, nX, Ngrid, rng):
    """the proof's selection; returns record."""
    s1, s2, s3, S, Dl, T = I.sp(s)
    hemi = I.hemi(rule)
    th0, th1 = I.theta_coef(rule, s)
    G = fib(Ngrid, hemi, rot=rng.uniform(0, 2 * np.pi))
    Er = rays(G)
    th = th0 - th1 * G[:, 2]
    mins = np.full(len(G), np.inf)
    for V, (party, high) in zip(frames, parties):
        if high:
            mins = np.minimum(mins, rmat(V, Er).max(axis=1) - th)
    ngood = int(np.sum(mins > 1e-12))           # robust margin: floating ties (r = theta exactly) are not 'good'
    if ngood == 0:
        return dict(success=False, n_good=0, max_margin_high=float(np.max(mins)))
    g = int(np.argmax(mins))
    n, e = G[g], Er[g]
    sel, auto = [], []
    a_n = (S + Dl * n[2]) / (2 * T)
    auto_thr = {'symH': None, 'symF': None, 'asymH': S / (2 * T), 'asymF': s2 / T, 'pdF': a_n, 'pdH': a_n}[rule]
    for V, (party, high) in zip(frames, parties):
        r = rmat(V, e[None, :])[0]
        i = int(np.argmax(r))
        sel.append(V[i])
        if not high:
            auto.append(r[i] - auto_thr)
    psi = np.zeros(9, dtype=complex)
    for i in range(3):
        psi[4 * i] = s[i]
    psi /= np.linalg.norm(psi)
    Dmh = 1 / np.sqrt(s)
    pmin, cmin = np.inf, np.inf
    for x in range(nX):
        alpha = np.conj(Dmh * sel[x])                       # Alice effect alpha alpha^dag
        EA = np.outer(alpha, alpha.conj())
        for y in range(nX, len(frames)):
            beta = Dmh * sel[y]                             # Bob effect beta beta^dag
            EB = np.outer(beta, beta.conj())
            p = float(np.real(psi.conj() @ np.kron(EA, EB) @ psi))
            pmin = min(pmin, p)
            cmin = min(cmin, abs(np.vdot(sel[y], sel[x])) / np.linalg.norm(sel[x]) / np.linalg.norm(sel[y]))
    return dict(success=bool(pmin > 1e-14 and (not auto or min(auto) >= -1e-12)), n_good=ngood,
                min_margin_high=float(mins[g]), min_auto_margin=(float(min(auto)) if auto else None),
                min_born=pmin, min_cross=cmin)


def main():
    rng = np.random.default_rng(77)
    t0 = time.time()
    cache = {}
    recs = []
    rules = ('symH', 'symF', 'asymH', 'asymF', 'pdF', 'pdH')
    ncase = int(sys.argv[1]) if len(sys.argv) > 1 else 96
    for case in range(ncase):
        rule = rules[case % 6]
        nX, nY = int(rng.integers(2, 8)), int(rng.integers(2, 12))
        m, k = nX + nY, min(nX, nY)
        slack = [1e-4, 1e-3, 1e-2, 0.1][(case // 6) % 4]
        mode = (case // 24) % 2
        s = spectrum_outside(rule, k, m, slack, mode, rng)
        if s is None:
            continue
        assert condition_violated(rule, s, k, m), (rule, s, k, m)
        frames, parties, kinds = [], [], []
        Vopt, opt_ratio = optimised(rule, s, rng, cache)
        for x in range(m):
            party = 'A' if x < nX else 'B'
            high = rule in ALL_INPUTS or ((party == 'B') == (nY <= nX))
            kind = int(rng.integers(5))
            if kind == 0:
                V = C.filtered_frame(C.random_povm(int(rng.integers(2, 8)), rng), s, party)[1]
            elif kind == 1:
                V = I.frame_E(s) if rule in ('symH', 'asymH', 'pdH') else I.frame_Ep(s)
            elif kind == 2 and s[0] == s[1]:
                V = two_outcome(s, rng)
            else:
                V = Vopt
            frames.append(rotate(V, s, rng))
            parties.append((party, high))
            kinds.append(kind)
        res = select(frames, parties, rule, s, nX, 400000 if not I.hemi(rule) else 200000, rng)
        res.update(rule=rule, s=list(s), nX=nX, nY=nY, m=m, k=k, slack=slack, mode=mode,
                   opt_frame_ratio=opt_ratio, kinds=kinds,
                   union_bound=(m if rule in ALL_INPUTS else k) * I.bound(rule, s))
        recs.append(res)
        print('CASE', case, rule, 'm=%d k=%d slack=%g' % (m, k, slack), 'union=%.6f' % res['union_bound'],
              'success=%s ngood=%d minborn=%.3g optratio=%.4f' % (res['success'], res['n_good'], res.get('min_born', 0), opt_ratio),
              't=%.0f' % (time.time() - t0), flush=True)
        json.dump(dict(records=recs), open(os.path.join(HERE, 'results', 'multi_stress.json'), 'w'), indent=1, default=float)
    # ---------------- positive controls: the selection must FAIL
    controls = []
    w = np.exp(2j * np.pi / 3)
    F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]
    flip = lambda v, j: np.where(np.arange(3) == j, -v, v)
    alice = [list(np.eye(3)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    s = np.array([1.0, 1.0, 1.0])
    for rule in ('asymF', 'pdF'):
        frames = []
        for basis in alice:
            Vb = np.array([np.sqrt(s) * np.conj(b / np.linalg.norm(b)) for b in basis])   # u = D^1/2 conj(alpha)
            assert I.resolves(Vb, s)
            frames.append(Vb)
        frames.append(I.frame_Ep(s))      # one arbitrary Bob input (low side)
        res = select(frames, [('A', True)] * 5 + [('B', False)], rule, s, 5, 400000, rng)
        res.update(control='Cabello Alice bases, max entangled, Alice high', rule=rule, must_fail=True)
        controls.append(res)
        print('CONTROL', res, flush=True)
    for kk in (3, 5):
        ratio = np.sin(np.pi / (2 * kk)) * 1.01           # zone covering (track sharpness claim)
        s = np.array([1.0, 1.0, ratio])
        frames = []
        for j in range(kk):
            a = j * np.pi / kk
            u = np.array([np.cos(a), np.sin(a), 0.0])
            frames.append(C.frame_from_data([(1.0, u, ratio / 2), (1.0, -u, ratio / 2)], s))
        frames.append(I.frame_Ep(s))
        res = select(frames, [('A', True)] * kk + [('B', False)], 'asymF', s, kk, 400000, rng)
        res.update(control='%d rotated tight zones, s3/s1 = 1.01 sin(pi/2k)' % kk, rule='asymF', must_fail=True)
        controls.append(res)
        print('CONTROL', res, flush=True)
    R = recs
    summ = {r: dict(cases=sum(1 for d in R if d['rule'] == r),
                    all_succeeded=all(d['success'] for d in R if d['rule'] == r),
                    min_born=min((d['min_born'] for d in R if d['rule'] == r and d['success']), default=None),
                    min_ngood=min((d['n_good'] for d in R if d['rule'] == r), default=None),
                    max_union_bound=max((d['union_bound'] for d in R if d['rule'] == r), default=None),
                    min_slack=min((d['slack'] for d in R if d['rule'] == r), default=None),
                    max_opt_frame_ratio=max((d['opt_frame_ratio'] for d in R if d['rule'] == r), default=None))
            for r in rules}
    out = dict(records=recs, controls=controls, summary=summ, seconds=time.time() - t0,
               controls_all_failed_as_required=all(not c['success'] for c in controls))
    print('SUMMARY', json.dumps(summ, default=float), flush=True)
    print('controls failed as required:', out['controls_all_failed_as_required'], flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'multi_stress.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
