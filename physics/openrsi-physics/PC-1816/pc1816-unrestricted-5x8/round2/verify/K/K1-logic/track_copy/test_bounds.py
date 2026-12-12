#!/usr/bin/env python3
"""Track K numerical companion (NUMERICAL; the proofs are in results.json and symbolic_checks.py).

A. random frames: bad-set measure / proven bound for the six threshold rules of core.py
B. adversarial maximisation of the bad-set measure over the complete structured family
   (K x 2 isometry + q = s3 softmax, doubled), smoothed objective, re-evaluated on fine grids;
   extremal frames E (symH) and E' (asymF, s1 = s2) attain ratio 1
C. multi-input classical constructions at spectra just OUTSIDE each new condition:
   the proof's selection (common qubit ray; the side with fewer inputs at the high threshold,
   the other side at its automatic threshold) must succeed; Born probabilities checked
D. limits of the method at s1 = s2: meridian-zone coverings by rotated extremal frames
   (symH needs s3/s1 >= 2 sin(pi/2m); asymF needs s3/s1 >= sin(pi/2k)); grid + explicit points
Writes results/bounds.json (checkpointed after each part).  Usage: test_bounds.py [quick]
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

import core as C

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'bounds.json')
QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'


def save(d):
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(d, open(OUT, 'w'), indent=1, default=float)


def grids(NH, NF, rotate=0.0):
    return {True: C.sphere_grid(NH, True, rotate), False: C.sphere_grid(NF, False, rotate)}


def extremal_E(s):
    return np.array([[np.sqrt(s[0] / 2), 0, np.sqrt(s[2] / 2)], [np.sqrt(s[0] / 2), 0, -np.sqrt(s[2] / 2)],
                     [0, np.sqrt(s[1]), 0]], dtype=complex)


def extremal_Ep(s):
    return np.array([[np.sqrt(s[0]), 0, 0], [0, np.sqrt(s[1] / 2), np.sqrt(s[2] / 2)],
                     [0, np.sqrt(s[1] / 2), -np.sqrt(s[2] / 2)]], dtype=complex)


# ------------------------------------------------------------------ A
def part_A(rng, G):
    out = {r: dict(max_ratio=0.0, n=0) for r in C.RULES}
    near = {}
    n = 150 if QUICK else 600
    for it in range(n):
        u = rng.random()
        s3 = 10 ** rng.uniform(-2.5, -0.6)
        if u < 0.25:
            s2 = 1.0
        elif u < 0.5:
            s2 = 1.0 - rng.uniform(0, 1) * s3          # inside condition (i)
        else:
            s2 = rng.uniform(max(s3, 0.3), 1.0)
        s = np.array([1.0, s2, s3])
        K = int(rng.integers(2, 7))
        V = C.structured_frame(rng.normal(size=5 * K), K, s) if rng.random() < 0.7 else \
            C.filtered_frame(C.random_povm(int(rng.integers(2, 8)), rng), s, 'B')[1]
        assert C.resolves(V, s)
        for r in C.RULES:
            b = C.bad_measure(V, G[C.is_hemi(r)], r, s)
            rat = b / C.bound(r, s)
            out[r]['max_ratio'] = max(out[r]['max_ratio'], rat)
            out[r]['n'] += 1
            if rat > 0.97:
                near.setdefault(r, []).append((rat, V, s))
    for r in C.RULES:
        ex = [C.exact_measure(V, r, s, 4000) / C.bound(r, s) for _, V, s in near.get(r, [])]
        out[r]['n_grid_ratio_above_0.97'] = len(ex)
        out[r]['max_exact_ratio_of_those'] = max(ex) if ex else None
        out[r]['max_ratio_grid'] = out[r].pop('max_ratio')
    return out


# ------------------------------------------------------------------ B
def smooth_bad(V, grid, rule, s, tau):
    m = C.margin(V, grid, rule, s)
    return float(np.mean(1 / (1 + np.exp(np.clip(m / tau, -50, 50)))))


def seeded_x(K, kind, rng):
    """start near E (q on the +z outcome) or E' (q on the -z outcome)."""
    Z = np.zeros((K, 2))
    Z[0, 0] = Z[1, 1] = 1.0
    t = np.full(K, -5.0)
    t[0 if kind == 'E' else 1] = 5.0
    return np.concatenate([Z.ravel(), np.zeros(2 * K), t]) + 0.3 * rng.normal(size=5 * K)


def part_B(rng, Gc, Gf):
    spectra = [[1.0, 1.0, 0.05], [1.0, 0.96, 0.05], [1.0, 0.895, 0.105], [1.0, 0.7, 0.05]]
    Ks = (2, 3) if QUICK else (2, 3, 5)
    restarts = 1 if QUICK else 2
    out = []
    for s_raw in spectra:
        s = np.array(s_raw)
        for rule in C.RULES:
            hemi = C.is_hemi(rule)
            bd = C.bound(rule, s)
            ext = {'E': C.bad_measure(extremal_E(s), Gf[hemi], rule, s) / bd,
                   'Ep': C.bad_measure(extremal_Ep(s), Gf[hemi], rule, s) / bd}
            best, best_desc = max(ext.values()), 'extremal ' + max(ext, key=ext.get)
            best_opt = 0.0
            cands = []
            for K in Ks:
                for rs in range(restarts + 1):
                    if rs < restarts:
                        x0 = rng.normal(size=5 * K)
                        tag = 'random'
                    else:
                        tag = 'seeded-' + ('E' if rule in ('symH', 'symF') else 'Ep')
                        x0 = seeded_x(K, tag[-1] if tag.endswith('E') else 'p', rng)
                    for tau in (2e-2, 5e-3, 1e-3):
                        o = minimize(lambda x: -smooth_bad(C.structured_frame(x, K, s), Gc[hemi], rule, s, tau),
                                     x0, method='Powell', options=dict(maxiter=2500, xtol=1e-6, ftol=1e-9))
                        x0 = o.x
                    V = C.structured_frame(x0, K, s)
                    rat = C.bad_measure(V, Gf[hemi], rule, s) / bd
                    cands.append((rat, V, 'optimised K=%d %s' % (K, tag)))
                    best_opt = max(best_opt, rat)
                    if rat > best:
                        best, best_desc = rat, 'optimised K=%d %s' % (K, tag)
            cands.sort(key=lambda z: -z[0])
            exact = [(C.exact_measure(V, rule, s, 6000) / bd, desc) for _, V, desc in cands[:3]]
            exact += [(C.exact_measure(extremal_E(s), rule, s, 6000) / bd, 'extremal E'),
                      (C.exact_measure(extremal_Ep(s), rule, s, 6000) / bd, 'extremal Ep')]
            bex = max(exact, key=lambda z: z[0])
            rec = dict(s=list(s), rule=rule, bound=bd, extremal_ratio=ext, best_ratio_grid=best, best_from=best_desc,
                       best_optimised_ratio_grid=best_opt, best_exact_ratio=bex[0], best_exact_from=bex[1],
                       runs=len(Ks) * (restarts + 1))
            print('B', json.dumps(rec, default=float), flush=True)
            out.append(rec)
    return out


# ------------------------------------------------------------------ C
def rot_frame(V, s, rng):
    ph = np.exp(1j * rng.uniform(0, 2 * np.pi, size=3))
    V = V * ph[None, :]
    if abs(s[0] - s[1]) < 1e-15:
        U2 = C.random_isometry(2, 2, rng)
        V = np.concatenate([V[:, :2] @ U2.T, V[:, 2:]], axis=1)
    assert C.resolves(V, s)
    return V


def adv_frame(rule, s, K, rng, Gc):
    hemi = C.is_hemi(rule)
    x0 = rng.normal(size=5 * K)
    for tau in (2e-2, 5e-3):
        o = minimize(lambda x: -smooth_bad(C.structured_frame(x, K, s), Gc[hemi], rule, s, tau),
                     x0, method='Powell', options=dict(maxiter=1500))
        x0 = o.x
    return C.structured_frame(x0, K, s)


def spectrum_outside(rule, k, m, slack, s2_mode, rng):
    """s1 = 1, a spectrum violating the rule's game condition by factor (1+slack)."""
    if rule == 'symH':                 # game needs s1 < m s3
        s3 = 1 / (m * (1 + slack))
        s2 = 1.0 if s2_mode == 0 else rng.uniform(s3, 1.0)
    elif rule == 'asymH':              # game needs s1 < 2k s3
        s3 = 1 / (2 * k * (1 + slack))
        s2 = 1.0 if s2_mode == 0 else rng.uniform(s3, 1.0)
    elif rule == 'asymF':              # game needs s1 < k (s1 - s2 + s3)
        tot = 1 / (k * (1 + slack))    # Delta + s3
        Dl = 0.0 if s2_mode == 0 else rng.uniform(0, tot * 0.9)
        s3, s2 = tot - Dl, 1.0 - Dl
    elif rule == 'pdF':                # game needs k(s1-s2+s3) > s1 (2 s1 + s3)/T
        Dl = 0.0 if s2_mode == 0 else rng.uniform(0, 0.12)
        lo, hi = 1e-6, 1.0             # bisection on s3 for k(Dl+s3) = (2+s3)/(2-Dl+s3)/(1+slack)
        for _ in range(100):
            mid = (lo + hi) / 2
            if k * (Dl + mid) * (1 + slack) < (2 + mid) / (2 - Dl + mid):
                lo = mid
            else:
                hi = mid
        s3, s2 = lo, 1.0 - Dl
        if s3 > s2:
            return None
    return np.array([1.0, s2, s3])


def part_C(rng, G, Gc, adv_cache):
    recs = []
    ncase = 40 if QUICK else 160
    for case in range(ncase):
        rule = ('symH', 'asymH', 'asymF', 'pdF')[case % 4]
        nX, nY = int(rng.integers(2, 8)), int(rng.integers(2, 12))
        m, k = nX + nY, min(nX, nY)
        slack = [1e-3, 1e-2, 0.1, 1.0][(case // 4) % 4]
        s = spectrum_outside(rule, k, m, slack, (case // 16) % 2, rng)
        if s is None:
            continue
        hemi = C.is_hemi(rule)
        grid = G[hemi]
        frames, parties = [], []
        for x in range(m):
            party = 'A' if x < nX else 'B'
            high = (rule == 'symH') or ((party == 'B') == (nY <= nX))   # k side gets the high threshold
            kind = rng.integers(4)
            if kind == 0:
                V = C.filtered_frame(C.random_povm(int(rng.integers(2, 8)), rng), s, party)[1]
            elif kind == 1:
                V = extremal_E(s) if rule == 'symH' else extremal_Ep(s)
            else:
                key = (rule, int(rng.integers(2, 5)))
                if key not in adv_cache:
                    adv_cache[key] = adv_frame(rule, np.array([1.0, 0.97, 0.06]), key[1], rng, Gc)
                V0 = adv_cache[key]
                # re-target the cached frame to this spectrum by re-filtering its POVM
                Ps = C.povm_from_frame(V0, np.array([1.0, 0.97, 0.06]), party)
                V = C.filtered_frame(Ps, s, party)[1]
            V = rot_frame(V, s, rng)
            frames.append(V)
            parties.append((party, high))
        s1, s2, s3, S, Dl, T = C.spec(s)
        nzv = grid[:, 2]
        ok_all = np.ones(len(grid), dtype=bool)
        for V, (party, high) in zip(frames, parties):
            if high:
                ok_all &= C.margin(V, grid, rule, s) > 0
        if not ok_all.any():
            recs.append(dict(rule=rule, m=m, k=k, s=list(s), slack=slack, success=False))
            print('C FAILED', recs[-1], flush=True)
            continue
        g = int(np.argmax(ok_all))
        n = grid[g]
        e = np.concatenate([C.qubit_ray(n), [0]])
        sel, autos = [], []
        for V, (party, high) in zip(frames, parties):
            r = np.abs(V @ e.conj()) ** 2 / np.sum(np.abs(V) ** 2, axis=1)
            i = int(np.argmax(r))
            sel.append(i)
            if not high:
                a_auto = (S + Dl * n[2]) / (2 * T)
                autos.append(r[i] - a_auto)
        # cross-party inner products and Born probabilities of the deterministic strategy
        pmin, imin = np.inf, np.inf
        for x in range(nX):
            ua = frames[x][sel[x]] / np.linalg.norm(frames[x][sel[x]])
            EA = C.povm_from_frame(frames[x][sel[x]][None, :], s, 'A')[0]
            for y in range(nX, m):
                ub = frames[y][sel[y]] / np.linalg.norm(frames[y][sel[y]])
                EB = C.povm_from_frame(frames[y][sel[y]][None, :], s, 'B')[0]
                imin = min(imin, abs(np.vdot(ub, ua)))
                pmin = min(pmin, C.born(s / np.linalg.norm(s), EA, EB))
        assert imin > 0 and pmin > 0
        assert (not autos) or min(autos) >= -1e-12
        recs.append(dict(rule=rule, m=m, k=k, s=list(s), slack=slack, success=True,
                         min_cross_inner=imin, min_born=pmin,
                         min_auto_margin=(min(autos) if autos else None)))
    summ = {}
    for rule in ('symH', 'asymH', 'asymF', 'pdF'):
        R = [d for d in recs if d['rule'] == rule]
        summ[rule] = dict(cases=len(R), all_succeeded=all(d['success'] for d in R),
                          min_born=min(d['min_born'] for d in R if d['success']),
                          min_cross_inner=min(d['min_cross_inner'] for d in R if d['success']),
                          min_slack=min(d['slack'] for d in R))
    return summ, recs


# ------------------------------------------------------------------ D
def meridian(rule, mm, ratio, G):
    """mm rotated symmetric extremal frames at s = (1, 1, ratio); returns (covered_on_grid, explicit_uncovered)."""
    s = np.array([1.0, 1.0, ratio])
    hemi = C.is_hemi(rule)
    grid = G[hemi]
    good_any = np.zeros(len(grid), dtype=bool)
    frames = []
    for j in range(mm):
        a = j * np.pi / mm
        u = np.array([np.cos(a), np.sin(a), 0.0])          # zone normal (horizontal)
        V = C.frame_from_data([(1.0, u, ratio / 2), (1.0, -u, ratio / 2)], s)
        frames.append(V)
    all_good = np.ones(len(grid), dtype=bool)
    for V in frames:
        all_good &= C.margin(V, grid, rule, s) > 0
    # explicit candidate point: equator, azimuth halfway between zone centre lines
    phs = np.pi / 2 + np.pi / (2 * mm)
    npt = np.array([[np.cos(phs), np.sin(phs), 0.0]])
    pt_good = all(C.margin(V, npt, rule, s)[0] > 0 for V in frames)
    return bool(not all_good.any()), bool(pt_good), int(all_good.sum())


def part_D(G):
    out = []
    for mm in (4, 8, 13, 15):
        thr = 2 * np.sin(np.pi / (2 * mm))                 # symH covering threshold for s3/s1
        for f in (1.001, 0.95):
            cov, pt, ngood = meridian('symH', mm, thr * f, G)
            out.append(dict(rule='symH', inputs=mm, s3_over_s1=thr * f, threshold=thr,
                            proven_exclusion_below=1 / mm, covered_on_grid=cov, explicit_point_good=pt,
                            n_good_grid_points=ngood))
    for kk in (3, 4, 5, 6):
        thr = np.sin(np.pi / (2 * kk))                       # asymF covering threshold
        for f in (1.001, 0.95):
            cov, pt, ngood = meridian('asymF', kk, thr * f, G)
            out.append(dict(rule='asymF', inputs=kk, s3_over_s1=thr * f, threshold=thr,
                            proven_exclusion_below=1 / kk, covered_on_grid=cov, explicit_point_good=pt,
                            n_good_grid_points=ngood))
    for d in out:
        print('D', d, flush=True)
    return out


def main():
    t0 = time.time()
    rng = np.random.default_rng(20261207)
    out = dict(quick=QUICK)
    G = grids(100000, 200000)
    Gf = grids(200000, 400000)
    Gc = grids(5000, 8000, rotate=0.3)
    out['A_random'] = part_A(rng, G)
    print('A', out['A_random'], flush=True)
    save(out)
    out['D_meridian_coverings'] = part_D(Gf)
    save(out)
    adv_cache = {}
    out['C_multi_input'], recs = part_C(rng, G, Gc, adv_cache)
    print('C', out['C_multi_input'], flush=True)
    out['C_records'] = recs
    save(out)
    out['B_adversarial'] = part_B(rng, Gc, Gf)
    out['B_max_exact_ratio_per_rule'] = {r: max(d['best_exact_ratio'] for d in out['B_adversarial'] if d['rule'] == r)
                                         for r in C.RULES}
    out['B_max_grid_ratio_per_rule'] = {r: max(d['best_ratio_grid'] for d in out['B_adversarial'] if d['rule'] == r)
                                        for r in C.RULES}
    print('B max exact', out['B_max_exact_ratio_per_rule'], flush=True)
    out['seconds'] = time.time() - t0
    save(out)


if __name__ == '__main__':
    main()
