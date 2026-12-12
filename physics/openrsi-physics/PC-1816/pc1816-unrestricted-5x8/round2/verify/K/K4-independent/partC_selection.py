#!/usr/bin/env python3
"""K4 part C (independent): the proofs' classical selection at spectra just OUTSIDE each condition
T1..T6 (all six rules; the track tested T1, T2, T4, T5).  Own code and seed.

For each case: |X| in 2..7, |Y| in 2..11; k = min(|X|,|Y|), P = the party with k inputs (both parties
for symH/symF, threshold 1/2).  Spectrum violates the rule's condition by factor (1+slack),
slack in {1e-3, 1e-2, 1e-1, 1}.  Frames: genuine random POVMs (Alice also projective), and with
probability ~0.35 per input an adversarial frame (E / E' / zone frames / doubled worst frames from part B,
randomly moved by symmetries of D).  A common ray n is found by uniform random sampling of the domain
(max over points of min over P-inputs of max_i r_i(n) - theta(n)); then P picks argmax r (> theta),
the other party picks argmax r (>= a(n) automatically), and every Alice-Bob pair is checked:
Step-2 bound r_A + r_B > 1, |<x|y>| > 0, and Born probability > 0 for the normalised state.
Writes partC.json.  (NUMERICAL)"""
import os, json, time, sys, glob
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import k4lib as L

HERE = os.path.dirname(os.path.abspath(__file__))
NCASE = int(sys.argv[1]) if len(sys.argv) > 1 else 240


def solve_increasing(g, lo, hi):
    for _ in range(200):
        mid = (lo + hi) / 2
        if g(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def spectrum_outside(rule, k, m, slack, delta_mode, rng):
    f = 1 + slack
    if rule == 'symH':          # T1 fails: s1 >= m s3
        s3 = 1 / (m * f); Dl = 0.0 if delta_mode == 0 else rng.uniform(0, 1 - s3)
    elif rule == 'asymH':       # T2 fails: s1 >= 2k s3
        s3 = 1 / (2 * k * f); Dl = 0.0 if delta_mode == 0 else rng.uniform(0, 1 - s3)
    elif rule == 'symF':        # T3 fails: 2 s1 >= m (Delta + s3)
        tot = 2 / (m * f); Dl = 0.0 if delta_mode == 0 else rng.uniform(0, 0.9 * tot); s3 = tot - Dl
    elif rule == 'asymF':       # T4 fails: s1 >= k (Delta + s3)
        tot = 1 / (k * f); Dl = 0.0 if delta_mode == 0 else rng.uniform(0, 0.9 * tot); s3 = tot - Dl
    elif rule == 'pdF':         # T5 fails: s1 (2 s1 + s3) >= k (Delta + s3) T
        Dl = 0.0 if delta_mode == 0 else rng.uniform(0, 0.9 / k)
        g = lambda x: k * (Dl + x) * (2 - Dl + x) * f - (2 + x)
        if g(0) >= 0:
            return None
        s3 = solve_increasing(g, 0.0, 1.0)
    elif rule == 'pdH':         # T6 fails: s1 (2 s1 + s3) >= 2k s3 T
        Dl = 0.0 if delta_mode == 0 else rng.uniform(0, 0.6)
        g = lambda x: 2 * k * x * (2 - Dl + x) * f - (2 + x)
        s3 = solve_increasing(g, 0.0, 1.0)
    s = np.array([1.0, 1.0 - Dl, s3])
    if not (s[0] >= s[1] >= s[2] > 0):
        return None
    # assert the condition is violated by the intended factor
    k_bound = (m if rule in ('symH', 'symF') else k) * L.bound(rule, s)
    assert abs(k_bound * f - 1) < 1e-9, (rule, k_bound, f)
    return s


def load_adversarial():
    """worst relaxed frames from part B (if available), as (rule, s, Vrel)."""
    out = []
    for p in glob.glob(os.path.join(HERE, 'partB_*.json')):
        try:
            d = json.load(open(p))
        except Exception:
            continue
        for r in d.get('runs', []):
            if r['ratio_nG96'] > 0.5:
                out.append((r['rule'], np.array(r['s']), r['K'], np.array(r['x'])))
    return out


def adversarial_frame(rule, s, rng, adv):
    u = rng.random()
    if u < 0.3:
        V = L.frame_E(s)
    elif u < 0.55:
        V = L.frame_Ep(s)
    elif u < 0.8 or not adv:
        V = L.doubled(L.relaxed_frame(2, s, rng))          # zone-type frame (exact zone when s1 = s2)
    else:
        rr, s0, K, x = adv[int(rng.integers(len(adv)))]
        V = L.doubled(L.relaxed_from_params(x, K, s))      # same structure, re-targeted to this spectrum
    return L.symmetry_rotate(V, s, rng)


def main():
    rng = np.random.default_rng(31415926)
    adv = load_adversarial()
    t0 = time.time()
    recs = []
    rules = ('symH', 'symF', 'asymH', 'asymF', 'pdF', 'pdH')
    for case in range(NCASE):
        rule = rules[case % 6]
        slack = (1e-3, 1e-2, 1e-1, 1.0)[(case // 6) % 4]
        nX, nY = int(rng.integers(2, 8)), int(rng.integers(2, 12))
        m, k = nX + nY, min(nX, nY)
        s = spectrum_outside(rule, k, m, slack, (case // 24) % 2, rng)
        if s is None:
            recs.append(dict(rule=rule, skipped=True)); continue
        sym = rule in ('symH', 'symF')
        P = 'A' if nX <= nY else 'B'
        frames, party, high = [], [], []
        n_adv = 0
        for x in range(m):
            pa = 'A' if x < nX else 'B'
            if rng.random() < 0.35:
                V = adversarial_frame(rule, s, rng, adv); n_adv += 1
            else:
                N = 3 if (pa == 'A' and rng.random() < 0.5) else int(rng.integers(3, 9))
                V = L.genuine_frame(N, s, rng)
            assert L.resolves(V, s, 1e-9)
            frames.append(V); party.append(pa); high.append(sym or pa == P)
        hemi = L.is_hemi(rule)
        th0, th1 = L.theta_coeffs(rule, s)
        n = L.uniform_points(300000, hemi, rng)
        thr = th0 - th1 * n[:, 2]
        marg = np.full(len(n), np.inf)
        for V, h in zip(frames, high):
            if h:
                marg = np.minimum(marg, L.r_direct(V, n).max(axis=1) - thr)
        good_frac = float(np.mean(marg > 0))
        g = int(np.argmax(marg))
        if marg[g] <= 0:
            recs.append(dict(rule=rule, m=m, k=k, s=list(s), slack=slack, success=False, good_frac=0.0))
            print('C FAILED', recs[-1], flush=True)
            continue
        nn = n[g:g + 1]
        e_thr = float(th0 - th1 * nn[0, 2])
        a_n = float(L.auto_threshold(s, nn[0, 2]))
        picks, rsel = [], []
        for V, h in zip(frames, high):
            r = L.r_direct(V, nn)[0]
            i = int(np.argmax(r))
            picks.append(i); rsel.append(float(r[i]))
            if h:
                assert r[i] > e_thr
            else:
                assert r[i] >= a_n - 1e-12
        # cross pairs
        psi_norm = np.linalg.norm(s)
        min_born, min_inner, min_step2, min_rsum = np.inf, np.inf, np.inf, np.inf
        for x in range(m):
            if party[x] != 'A':
                continue
            va = frames[x][picks[x]]
            alpha = np.conj(va / np.sqrt(s))                # Alice effect vector: v = D^1/2 conj(alpha)
            for y in range(m):
                if party[y] != 'B':
                    continue
                vb = frames[y][picks[y]]
                beta = vb / np.sqrt(s)                      # Bob effect vector: v = D^1/2 beta
                amp = np.sum(s * np.conj(alpha) * np.conj(beta)) / psi_norm
                born = float(abs(amp) ** 2)
                inner = abs(np.vdot(vb, va)) / (np.linalg.norm(va) * np.linalg.norm(vb))
                ra, rb = rsel[x], rsel[y]
                step2 = np.sqrt(ra * rb) - np.sqrt((1 - ra) * (1 - rb))   # Step-2 lower bound on |<x|y>|
                min_born = min(min_born, born); min_inner = min(min_inner, inner)
                min_step2 = min(min_step2, step2); min_rsum = min(min_rsum, ra + rb)
                assert inner >= step2 - 1e-12
        ok = bool(min_born > 0 and min_step2 > 0)
        recs.append(dict(rule=rule, m=m, k=k, nX=nX, nY=nY, s=list(s), slack=slack, success=ok,
                         n_adversarial_inputs=n_adv, good_frac=good_frac, best_margin=float(marg[g]),
                         min_born=min_born, min_cross_inner=min_inner, min_step2_bound=float(min_step2),
                         min_rA_plus_rB=float(min_rsum)))
        if not ok:
            print('C NOT OK', recs[-1], flush=True)
    summ = {}
    for rule in rules:
        R = [d for d in recs if d['rule'] == rule and not d.get('skipped')]
        summ[rule] = dict(cases=len(R), skipped=sum(1 for d in recs if d['rule'] == rule and d.get('skipped')),
                          all_succeeded=all(d['success'] for d in R),
                          min_born=min((d['min_born'] for d in R if d['success']), default=None),
                          min_step2_bound=min((d['min_step2_bound'] for d in R if d['success']), default=None),
                          min_good_frac=min((d['good_frac'] for d in R), default=None),
                          m_range=[min(d['m'] for d in R), max(d['m'] for d in R)] if R else None,
                          slacks=sorted(set(d['slack'] for d in R)))
    out = dict(label='numerical (independent selection test, seed 31415926)', cases=NCASE,
               n_adversarial_sources=len(adv), summary=summ, records=recs, seconds=time.time() - t0)
    json.dump(out, open(os.path.join(HERE, 'partC.json'), 'w'), indent=1, default=float)
    print('C summary', json.dumps(summ, default=float), flush=True)
    print('seconds', out['seconds'])


if __name__ == '__main__':
    main()
