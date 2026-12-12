#!/usr/bin/env python3
"""K4 extra checks (NUMERICAL).
(R) Replay of the track's part-A INPUT frames: the track's generator (core.structured_frame / random_povm /
    filtered_frame, same seed 20261207, same call order as test_bounds.part_A) is imported only to
    regenerate the 600 frames; every frame is then evaluated for all six rules with this folder's own
    latitude integrator (nG = 64; scipy.quad on the breakpoint partition for ratios > 0.97).
(T) Tight selection test: at s1 = s2 the extremal frames attain the bounds; P's inputs are rotated
    extremal frames arranged as meridian zones (axes equally spaced on the equator) at spectra just
    outside T3/T4/T5 (slack 1e-3, 1e-2), plus E copies for T1; the selection must still find a
    common good ray (dense random sampling, 1.2e6 points).  Writes replay_tight.json."""
import os, sys, json, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from scipy.integrate import quad
import k4lib as L

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/state/constant'


def quad_ratio(V, rule, s):
    K, a = L.caps(V, rule, s)
    hemi = L.is_hemi(rule)
    zlo = 0.0 if hemi else -1.0
    bps = L.breakpoints(K, a, zlo)
    f = lambda z: float(L._bad_len(np.array([z]), K, a)[0])
    A = sum(quad(f, za, zb, limit=400, epsabs=1e-14, epsrel=1e-13)[0]
            for za, zb in zip(bps[:-1], bps[1:]) if zb - za > 1e-15)
    return A / (2 * np.pi if hemi else 4 * np.pi) / L.bound(rule, s)


def replay():
    sys.path.insert(0, TRACK)
    import core as TC          # track generator, used ONLY to regenerate the input frames
    rng = np.random.default_rng(20261207)
    stats = {r: dict(max_ratio=0.0, n=0) for r in L.RULES}
    near = []
    for it in range(600):
        u = rng.random()
        s3 = 10 ** rng.uniform(-2.5, -0.6)
        if u < 0.25:
            s2 = 1.0
        elif u < 0.5:
            s2 = 1.0 - rng.uniform(0, 1) * s3
        else:
            s2 = rng.uniform(max(s3, 0.3), 1.0)
        s = np.array([1.0, s2, s3])
        K = int(rng.integers(2, 7))
        V = TC.structured_frame(rng.normal(size=5 * K), K, s) if rng.random() < 0.7 else \
            TC.filtered_frame(TC.random_povm(int(rng.integers(2, 8)), rng), s, 'B')[1]
        assert L.resolves(V, s)
        for r in L.RULES:
            rat = L.ratio(V, r, s, 64)
            stats[r]['n'] += 1
            stats[r]['max_ratio'] = max(stats[r]['max_ratio'], rat)
            if rat > 0.97:
                near.append(dict(it=it, rule=r, s=list(s), rows=len(V), ratio_nG64=rat, ratio_quad=quad_ratio(V, r, s)))
    for r in L.RULES:
        q = [d['ratio_quad'] for d in near if d['rule'] == r]
        stats[r]['n_above_0.97'] = len(q)
        stats[r]['max_quad_of_those'] = max(q) if q else None
    # the s3 = 0.2181928628007632 frame of recheck_A
    special = [d for d in near if abs(d['s'][2] - 0.2181928628007632) < 1e-12]
    return dict(stats=stats, near=near, recheckA_s3_0218=special)


def U_axis(u):
    th = np.arccos(np.clip(u[2], -1, 1)); ph = np.arctan2(u[1], u[0])
    return np.array([[np.cos(th / 2), -np.exp(-1j * ph) * np.sin(th / 2)],
                     [np.exp(1j * ph) * np.sin(th / 2), np.cos(th / 2)]])


def rot_top(V, U):
    return np.concatenate([V[:, :2] @ U.T, V[:, 2:]], axis=1)


def tight(rng):
    recs = []
    for rule in ('asymF', 'pdF', 'symF', 'symH'):
        for kk in (2, 3, 4, 5, 6, 7, 8):
            for slack in (1e-3, 1e-2):
                for arrangement in ('meridian', 'random'):
                    nQ = int(rng.integers(2, 6))
                    sym = rule in ('symF', 'symH')
                    if rule == 'symH':
                        s3 = 1 / ((kk + nQ) * (1 + slack))           # T1 fails with m = kk + nQ
                    elif rule == 'symF':
                        s3 = 2 / ((kk + nQ) * (1 + slack))           # T3 fails (Delta = 0)
                    else:
                        s3 = 1 / (kk * (1 + slack))                  # T4 = T5 fails at s1 = s2
                    s = np.array([1.0, 1.0, s3])
                    frames, high, party = [], [], []
                    for j in range(kk):
                        if arrangement == 'meridian':
                            u = np.array([np.cos(j * np.pi / kk), np.sin(j * np.pi / kk), 0.0])
                        else:
                            u = rng.normal(size=3); u /= np.linalg.norm(u)
                        if rule in ('asymF', 'pdF'):
                            V = rot_top(L.frame_Ep(s), U_axis(u))
                        elif rule == 'symF':
                            V = np.array([[1, 0, np.sqrt(s3 / 2)], [1, 0, -np.sqrt(s3 / 2)],
                                          [0, 1, np.sqrt(s3 / 2)], [0, 1, -np.sqrt(s3 / 2)]], dtype=complex) / np.sqrt(2)
                            V = rot_top(V, U_axis(u))                # symmetric zone {|n.u| <= s3/2}
                        else:
                            V = L.frame_E(s)
                            if arrangement == 'random':
                                V = rot_top(V, U_axis(u))
                        assert L.resolves(V, s, 1e-12), rule
                        frames.append(V); high.append(True); party.append('A')
                    for j in range(nQ):
                        frames.append(L.genuine_frame(int(rng.integers(3, 8)), s, rng)); high.append(sym); party.append('B')
                    hemi = L.is_hemi(rule)
                    th0, th1 = L.theta_coeffs(rule, s)
                    single = [L.ratio(V, rule, s, 64) for V, h in zip(frames, high) if h][:kk]
                    best_m, best_n, good = -np.inf, None, 0
                    for chunk in range(6):
                        n = L.uniform_points(200000, hemi, rng)
                        thr = th0 - th1 * n[:, 2]
                        marg = np.full(len(n), np.inf)
                        for V, h in zip(frames, high):
                            if h:
                                marg = np.minimum(marg, L.r_direct(V, n).max(axis=1) - thr)
                        good += int(np.sum(marg > 0))
                        g = int(np.argmax(marg))
                        if marg[g] > best_m:
                            best_m, best_n = float(marg[g]), n[g]
                    ok = best_m > 0
                    min_step2 = None
                    if ok:
                        nn = best_n[None, :]
                        rsel = [float(L.r_direct(V, nn)[0].max()) for V in frames]
                        a_n = float(L.auto_threshold(s, best_n[2]))
                        for V, h, r in zip(frames, high, rsel):
                            if not h:
                                assert r >= a_n - 1e-12
                        st = [np.sqrt(ra * rb) - np.sqrt((1 - ra) * (1 - rb))
                              for ra, pa in zip(rsel, party) if pa == 'A'
                              for rb, pb in zip(rsel, party) if pb == 'B']
                        min_step2 = float(min(st))
                        ok = min_step2 > 0
                    recs.append(dict(rule=rule, k=kk, nQ=nQ, arrangement=arrangement, slack=slack, s=list(s),
                                     single_input_ratios_min=min(single), single_input_ratios_max=max(single),
                                     union_bound=float(sum(single) * L.bound(rule, s)) if not sym else None,
                                     good_frac=good / 1.2e6, best_margin=best_m, min_step2_bound=min_step2,
                                     success=bool(ok)))
                    print('T', recs[-1], flush=True)
    return recs


def main():
    t0 = time.time()
    out = dict(label='numerical')
    out['replay'] = replay()
    print('replay stats', json.dumps(out['replay']['stats'], default=float), flush=True)
    print('replay s3=0.218 frame', out['replay']['recheckA_s3_0218'], flush=True)
    json.dump(out, open(os.path.join(HERE, 'replay_tight.json'), 'w'), indent=1, default=float)
    recs = tight(np.random.default_rng(2718281))
    out['tight'] = recs
    out['tight_summary'] = dict(cases=len(recs), all_succeeded=all(d['success'] for d in recs),
                                min_good_frac=min(d['good_frac'] for d in recs),
                                min_step2_bound=min(d['min_step2_bound'] for d in recs if d['success']))
    out['seconds'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'replay_tight.json'), 'w'), indent=1, default=float)
    print('tight summary', out['tight_summary'], flush=True)


if __name__ == '__main__':
    main()
