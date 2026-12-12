#!/usr/bin/env python3
"""Stress tests for condition (i):  s1 < s2 + s3  (README 'Triangle inequality').

A. Random instances at states with s1 > s2 + s3 (incl. s1 = (1+1e-6)(s2+s3)):
   random POVMs (rank 1/2, 2..8 outcomes, zero effects) for |X| Alice and |Y| Bob
   inputs; run the construction (strict-majority vector w.r.t. e1 at each input);
   verify (1) selected overlaps >= s1/trD > 1/2, (2) min normalized cross inner
   product >= 2 s1/trD - 1 > 0, (3) the coarse classical strategy has positive
   Born-rule probability on every question pair (direct <psi|A(x)B|psi>).
B. Tie case s1 = s2 + s3: adversarial tied frames (all vectors with exactly half
   their squared norm on e1), ordered so that the naive choice picks antipodal
   transverse vectors.  Naive selection -> orthogonal pairs; README's functional
   tie-break -> all pairs non-orthogonal.  Mixed strict/tied instances too.
C. Adversarial optimisation: Nelder-Mead over pairs of rank-one frames to make the
   construction's selected Alice/Bob vectors as close to orthogonal as possible;
   compare with the proven floor 2 s1/trD - 1.
Writes results/triangle.json.
"""
import json
import os
import time
import numpy as np
from scipy.optimize import minimize
import frames as F

HERE = os.path.dirname(os.path.abspath(__file__))


def povm_from_frame(V, s, party):
    """Rank-one POVM whose filtered frame is V (needs s3 > 0)."""
    Dmh = 1 / np.sqrt(s)
    eff = []
    for u in V:
        a = Dmh * u
        alpha = a.conj() if party == 'A' else a
        eff.append(np.outer(alpha, alpha.conj()))
    return eff


def born_check(s, A, B, labA, labB, selA, selB):
    """min over (x,y) of p(a(x), b(y)|x,y) for the coarse classical strategy."""
    best = np.inf
    for x, P in enumerate(A):
        a = labA[x][selA[x]]
        for y, Q in enumerate(B):
            b = labB[y][selB[y]]
            best = min(best, F.quantum_prob(s, P[a], Q[b]))
    return best


def part_A(rng, n_inst=600):
    worst = dict(min_sel_overlap_minus_half=np.inf, min_cross_over_floor=np.inf,
                 min_born=np.inf, n=0)
    for it in range(n_inst):
        s2, s3 = sorted(rng.random(2), reverse=True)
        delta = [1e-6, 1e-3, 1e-1, 1.0, float(rng.random() * 3)][it % 5]
        s = np.array([(1 + delta) * (s2 + s3), s2, s3])
        s = s / np.linalg.norm(s)
        trD = s.sum()
        nX, nY = int(rng.integers(1, 7)), int(rng.integers(1, 12))
        A = [F.random_povm(int(rng.integers(2, 9)), rng, 2, 0.1) for _ in range(nX)]
        B = [F.random_povm(int(rng.integers(2, 9)), rng, 2, 0.1) for _ in range(nY)]
        FA = [F.filtered_frame(P, s, 'A') for P in A]
        FB = [F.filtered_frame(P, s, 'B') for P in B]
        frames = [V for _, V in FA] + [V for _, V in FB]
        sel, kinds = F.select_triangle(frames)
        assert all(k == 'strict' for k in kinds)
        e1 = np.array([1, 0, 0], dtype=complex)
        cs = [F.overlaps_axis(V, e1)[k] for V, k in zip(frames, sel)]
        assert min(cs) >= s[0] / trD - 1e-12
        selA, selB = sel[:nX], sel[nX:]
        cross = F.cross_inner_min([V for _, V in FA], [V for _, V in FB], selA, selB)
        floor = 2 * s[0] / trD - 1
        assert cross >= floor - 1e-12 and cross > 0
        pb = born_check(s, A, B, [l for l, _ in FA], [l for l, _ in FB], selA, selB)
        assert pb > 0
        worst['min_sel_overlap_minus_half'] = min(worst['min_sel_overlap_minus_half'], min(cs) - 0.5)
        worst['min_cross_over_floor'] = min(worst['min_cross_over_floor'], cross / floor)
        worst['min_born'] = min(worst['min_born'], pb)
        worst['n'] += 1
    return worst


def tied_frame(s, K, rng, flip_first=False):
    """Frame resolving D with every vector having |v1|^2 = |v|^2/2 (requires s1 = s2+s3).

    y_i = diag(sqrt s2, sqrt s3) omega_i with {omega_i} a frame resolving I_2;
    vectors (1/sqrt2)(|y_i|, +-y_i) -> sum v v^dag = D and transverse mean zero.
    flip_first puts the '-' copy first (adversarial ordering for the naive rule).
    """
    Om = F.random_isometry(K, 2, rng)          # rows: omega_i^dag ; sum omega omega^dag = I
    Y = (np.array([np.sqrt(s[1]), np.sqrt(s[2])])[None, :] * Om.conj())
    rows = []
    for y in Y:
        ny = np.linalg.norm(y)
        plus = np.concatenate([[ny], y]) / np.sqrt(2)
        minus = np.concatenate([[ny], -y]) / np.sqrt(2)
        rows += [minus, plus] if flip_first else [plus, minus]
    V = np.array(rows, dtype=complex)
    assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-12)
    return V


def part_B(rng):
    res = {}
    # B1: smallest exact example, D = diag(2,1,1)
    s = np.array([2.0, 1.0, 1.0])
    V1 = np.array([[1, 1, 0], [1, -1, 0], [1, 0, 1], [1, 0, -1]], dtype=complex) / np.sqrt(2)
    V2 = V1[[1, 0, 2, 3]]
    assert np.allclose(V1.T @ V1.conj(), np.diag(s))
    naive = F.naive_tied_selection([V1, V2])
    res['exact_example_naive_inner'] = float(abs(np.vdot(V1[naive[0]], V2[naive[1]])))
    sel, kinds = F.select_triangle([V1, V2])
    res['exact_example_tiebreak_inner_min'] = float(F.all_inner_min([V1, V2], sel))
    # B2: many random tied frames, adversarial ordering, s1 = s2 + s3 exactly (in floating point)
    worst_tb, naive_fail, trials = np.inf, 0, 0
    for it in range(300):
        s2, s3 = sorted(rng.random(2), reverse=True)
        if it % 10 == 0:
            s3 = 0.0                      # Schmidt rank 2: s1 = s2 (two-qubit maximally entangled)
        if it % 10 == 1:
            s3 = s2                       # s = (2,1,1) shape
        s = np.array([s2 + s3, s2, s3])
        m = int(rng.integers(2, 25))
        frames = [tied_frame(s, int(rng.integers(2, 6)), rng, flip_first=bool(x % 2)) for x in range(m)]
        # make some frames share transverse sets with others (worst case for naive rule)
        for x in range(1, m, 3):
            frames[x] = frames[x - 1][np.r_[1, 0, 2:frames[x - 1].shape[0]]]
        frames = [V[np.linalg.norm(V, axis=1) > 1e-14] for V in frames]
        nv = F.naive_tied_selection(frames)
        if F.all_inner_min(frames, nv) < 1e-12:
            naive_fail += 1
        sel, kinds = F.select_triangle(frames, rng=rng)
        assert all(k == 'tied' for k in kinds)
        v = F.all_inner_min(frames, sel)
        assert v > 1e-12, v
        worst_tb = min(worst_tb, v)
        trials += 1
    res['tied_trials'] = trials
    res['tied_naive_failures'] = naive_fail
    res['tied_tiebreak_min_inner'] = worst_tb
    # B3: mixed instances: tied frames + random (generically strict) frames at s1 = s2 + s3
    worst_mix = np.inf
    for it in range(200):
        s2, s3 = sorted(rng.random(2), reverse=True)
        s = np.array([s2 + s3, s2, s3])
        frames = [tied_frame(s, int(rng.integers(2, 5)), rng, bool(x % 2)) for x in range(6)]
        for _ in range(6):
            frames.append(F.filtered_frame(F.random_povm(int(rng.integers(3, 7)), rng, 1), s, 'B')[1])
        sel, kinds = F.select_triangle(frames, rng=rng)
        v = F.all_inner_min(frames, sel)
        assert v > 1e-12
        worst_mix = min(worst_mix, v)
    res['mixed_min_inner'] = worst_mix
    return res


def frame_from_params(x, K, s):
    Z = (x[:3 * K] + 1j * x[3 * K:]).reshape(K, 3)
    Q, R = np.linalg.qr(Z)
    return np.sqrt(s)[None, :] * Q.conj()    # rows D^1/2 conj(q_k): resolves D


def balanced_frame(s, K, rng, flip_first=False):
    """Every vector has normalized overlap exactly c* = s1/trD with e1 (needs s1 >= s2+s3)."""
    rho2 = (s[1] + s[2]) / s[0]
    Om = F.random_isometry(K, 2, rng)
    Y = np.array([np.sqrt(s[1]), np.sqrt(s[2])])[None, :] * Om.conj()
    rows = []
    for y in Y:
        a = np.linalg.norm(y) / np.sqrt(rho2)
        plus = np.concatenate([[a], y]) / np.sqrt(2)
        minus = np.concatenate([[a], -y]) / np.sqrt(2)
        rows += [minus, plus] if flip_first else [plus, minus]
    V = np.array(rows, dtype=complex)
    assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-12)
    return V


def part_C(rng, restarts=6, Ks=(3, 4)):
    """Adversary minimises the normalized |<u_A,u_B>| of the construction's selections."""
    out = []
    e1 = np.array([1, 0, 0], dtype=complex)
    for s_raw in ([1.2, 0.6, 0.4], [3.0, 1.0, 1.0], [1.0 + 1e-3, 0.5, 0.5], [2.0, 0.9, 0.1]):
        s = np.array(s_raw)
        trD = s.sum()
        floor = 2 * s[0] / trD - 1
        # analytic balanced pair attains the floor exactly
        VA = balanced_frame(s, 2, np.random.default_rng(5))
        VB = VA[np.r_[1, 0, 2:VA.shape[0]]]
        ka = int(np.argmax(np.round(F.overlaps_axis(VA, e1), 12)))
        kb = int(np.argmax(np.round(F.overlaps_axis(VB, e1), 12)))
        attained = abs(np.vdot(VB[kb] / np.linalg.norm(VB[kb]), VA[ka] / np.linalg.norm(VA[ka])))
        best = np.inf
        for K in Ks:
            def obj(x):
                VA = frame_from_params(x[:6 * K], K, s)
                VB = frame_from_params(x[6 * K:], K, s)
                ka = int(np.argmax(F.overlaps_axis(VA, e1)))
                kb = int(np.argmax(F.overlaps_axis(VB, e1)))
                ua, ub = VA[ka] / np.linalg.norm(VA[ka]), VB[kb] / np.linalg.norm(VB[kb])
                return abs(np.vdot(ub, ua))
            for r in range(restarts):
                x0 = rng.normal(size=12 * K)
                o = minimize(obj, x0, method='Nelder-Mead',
                             options=dict(maxiter=4000, maxfev=8000, xatol=1e-10, fatol=1e-12))
                best = min(best, o.fun)
        assert best >= floor - 1e-9
        rec = dict(s=list(s), floor_2c_minus_1=floor, balanced_pair_attains=attained,
                   adversary_best=best, adversary_over_floor=best / floor, runs=len(Ks) * restarts)
        print('C', rec, flush=True)
        out.append(rec)
    return out


def main():
    t0 = time.time()
    rng = np.random.default_rng(7)
    out = {}
    path = os.path.join(HERE, 'results', 'triangle.json')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    out['part_A_random_violating'] = part_A(rng)
    print('A', out['part_A_random_violating'], flush=True)
    json.dump(out, open(path, 'w'), indent=1, default=float)
    out['part_B_tie'] = part_B(rng)
    print('B', out['part_B_tie'], flush=True)
    json.dump(out, open(path, 'w'), indent=1, default=float)
    out['part_C_adversarial'] = part_C(rng)
    out['seconds'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
