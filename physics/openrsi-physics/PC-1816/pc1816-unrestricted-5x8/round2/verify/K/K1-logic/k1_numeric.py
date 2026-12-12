#!/usr/bin/env python3
"""K1 logic audit: independent numerical checks (NUMERICAL), written from scratch (no track imports).

N1  proof-step checks on random frames from random POVMs (random ranks, 2..8 outcomes, plus frames with
    outcomes having p_i = 0): on a 400k equal-area grid of S^2 for the pdF threshold theta(n) = 1 - a(n):
      (a) bad set from direct vector overlaps |e(n)^dag v|^2/|v|^2 equals the set {all d_i >= 0} (alpha/beta form)
      (b) budget  sum_{p_i>0} p_i d_i(n) <= 2 s3 - 2 Delta n_z  at every grid point
      (c) sum p_i kappa_i >= S - Delta (s3 - Delta)/T
      (d) bathtub  int_B d_i >= kappa_i A^2/(4 pi)  for every outcome (grid quadrature)
      (e) final    A/(4pi) <= (s1-s2+s3) T/(s1(2s1+s3))
N2  adversarial maximisation of the single-input bad-set measure (pdF) over rank-one POVMs with N outcomes
    (N x 3 isometry parametrisation, different from the track's), Nelder-Mead/Powell on a smoothed grid
    objective, final evaluation by an independent EXACT latitude-slice integration (arcs on circles z = const),
    at several spectra (inside and outside condition (i), Delta = 0 and Delta > 0, the 5x8 and 4x11 vertices).
N3  end-to-end: random games with |X|,|Y| inputs at spectra violating T5 for k = min(|X|,|Y|) by a small factor;
    selection by the proof's rule; Born probabilities of the deterministic strategy computed from the actual
    two-qutrit state and the coarse POVM effects; must all be > 0.
Writes results/k1_numeric.json (checkpointed).
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'k1_numeric_%s.json' % (sys.argv[1] if len(sys.argv) > 1 else 'all'))
MODE = sys.argv[1] if len(sys.argv) > 1 else 'all'
QUICK = MODE == 'quick'
RES = {}


def save():
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(RES, open(OUT, 'w'), indent=1, default=float)


def spec(s):
    s1, s2, s3 = [float(v) for v in s]
    return s1, s2, s3, s1 + s2, s1 - s2, s1 + s2 + s3


def bound_pdF(s):
    s1, s2, s3, S, Dl, T = spec(s)
    return (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3))


def fib_sphere(N, rot=0.0):
    k = np.arange(N)
    z = -1 + (2 * k + 1) / N
    ph = rot + np.pi * (3 - np.sqrt(5)) * k
    r = np.sqrt(np.clip(1 - z * z, 0, None))
    return np.stack([r * np.cos(ph), r * np.sin(ph), z], axis=1)


def ray_from_n(n):
    """qubit ray c(n) with c c^dag = (I + n.sigma)/2, vectorised over rows of n; returns (N,3) e(n) = (c, 0)."""
    th = np.arccos(np.clip(n[:, 2], -1, 1))
    ph = np.arctan2(n[:, 1], n[:, 0])
    e = np.zeros((len(n), 3), dtype=complex)
    e[:, 0] = np.cos(th / 2)
    e[:, 1] = np.exp(1j * ph) * np.sin(th / 2)
    return e


def random_unitary(d, rng):
    Z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))


def random_povm(rng, nout=None):
    """random POVM on C^3 with nout effects of random rank (<=3), built from a random isometry."""
    if nout is None:
        nout = int(rng.integers(2, 9))
    ranks = [int(rng.integers(1, 3)) for _ in range(nout)]
    tot = sum(ranks)
    if tot < 3:
        ranks[0] += 3 - tot
        tot = 3
    Z = rng.normal(size=(tot, 3)) + 1j * rng.normal(size=(tot, 3))
    W, _ = np.linalg.qr(Z)          # tot x 3 isometry
    eff, row = [], 0
    for r in ranks:
        E = np.zeros((3, 3), dtype=complex)
        for _ in range(r):
            a = W[row].conj()
            E += np.outer(a, a.conj())
            row += 1
        eff.append(E)
    assert np.allclose(sum(eff), np.eye(3), atol=1e-10)
    return eff


def basis_povm_with_e3(rng):
    """projective measurement containing e3 exactly (an outcome with p_i = 0) plus a random qubit basis."""
    U2 = random_unitary(2, rng)
    eff = [np.diag([0, 0, 1]).astype(complex)]
    for j in range(2):
        a = np.zeros(3, dtype=complex)
        a[:2] = U2[:, j]
        eff.append(np.outer(a, a.conj()))
    return eff


def refine(eff, s, party):
    """rank-one refinement: returns list of (label, filtered vector u) with u = D^1/2 conj(a) (A) or D^1/2 a (B)."""
    Dh = np.sqrt(np.asarray(s, dtype=float))
    out = []
    for lab, E in enumerate(eff):
        w, U = np.linalg.eigh((E + E.conj().T) / 2)
        for j in range(3):
            if w[j] > 1e-13:
                a = np.sqrt(w[j]) * U[:, j]
                u = Dh * (a.conj() if party == 'A' else a)
                if np.linalg.norm(u) > 1e-14:
                    out.append((lab, u))
    return out


def frame_data(V):
    w1, w2, g = V[:, 0], V[:, 1], V[:, 2]
    p = np.abs(w1) ** 2 + np.abs(w2) ** 2
    ph = np.stack([2 * np.real(np.conj(w1) * w2), 2 * np.imag(np.conj(w1) * w2), np.abs(w1) ** 2 - np.abs(w2) ** 2], axis=1)
    q = np.abs(g) ** 2
    return p, ph, q


def direct_r(V, n):
    """r_i(n) = |e(n)^dag v_i|^2/|v_i|^2 computed with explicit vectors (no Bloch formula)."""
    e = ray_from_n(n)
    ov = np.abs(e.conj() @ V.T) ** 2
    return ov / np.sum(np.abs(V) ** 2, axis=1)[None, :]


# ------------------------------------------------------------------ exact latitude-slice integration
def exact_bad_measure_pdF(V, s, Nz=40000):
    """normalized measure on S^2 of {n : max_i r_i(n) <= theta(n)}, theta = 1 - (S + Delta n_z)/(2T),
    by exact arc computation on each latitude circle and midpoint rule in z (Archimedes: dA = dz dphi)."""
    s1, s2, s3, S, Dl, T = spec(s)
    p, ph, q = frame_data(V)
    keep = p > 1e-300                     # p_i = 0 outcomes have r = 0: always bad, no constraint
    p, ph, q = p[keep], ph[keep], q[keep]
    z = -1 + (2 * np.arange(Nz) + 1) / Nz
    rho = np.sqrt(1 - z * z)
    th = 1 - (S + Dl * z) / (2 * T)
    # outcome i is GOOD at (z, phi) iff p + rho*Rxy cos(phi - phi_i) + z ph_z > 2 th (p+q)
    #   iff cos(phi - phi_i) > c_i(z) / (rho Rxy),  c_i = 2 th (p+q) - p - z ph_z
    Rxy = np.hypot(ph[:, 0], ph[:, 1])
    phi0 = np.arctan2(ph[:, 1], ph[:, 0])
    c = 2 * th[:, None] * (p + q)[None, :] - p[None, :] - z[:, None] * ph[None, :, 2]
    amp = rho[:, None] * Rxy[None, :]
    full_good = c < -amp                  # good on the whole circle
    none_good = c >= amp
    partial = ~(full_good | none_good)
    with np.errstate(invalid='ignore', divide='ignore'):
        dlt = np.arccos(np.clip(np.where(partial, c / np.where(amp > 0, amp, 1), 0), -1, 1))
    # good arc = (phi0 - dlt, phi0 + dlt), length 2 dlt, for partial outcomes
    starts = np.mod(phi0[None, :] - dlt, 2 * np.pi)
    ends = np.mod(phi0[None, :] + dlt, 2 * np.pi)
    sign_s = np.where(partial, 1, 0)
    wrap = partial & (starts > ends)
    init = wrap.sum(axis=1)
    pos = np.concatenate([starts, ends], axis=1)
    sg = np.concatenate([sign_s, -sign_s], axis=1)
    order = np.argsort(pos, axis=1)
    pos = np.take_along_axis(pos, order, axis=1)
    sg = np.take_along_axis(sg, order, axis=1)
    cnt = init[:, None] + np.cumsum(sg, axis=1)
    seg = np.diff(np.concatenate([np.zeros((Nz, 1)), pos, np.full((Nz, 1), 2 * np.pi)], axis=1), axis=1)
    cov_flags = np.concatenate([init[:, None] > 0, cnt > 0], axis=1)
    good_len = np.sum(seg * cov_flags, axis=1)
    good_len = np.where(full_good.any(axis=1), 2 * np.pi, np.minimum(good_len, 2 * np.pi))
    bad_len = 2 * np.pi - good_len
    return float(np.sum(bad_len) * (2.0 / Nz) / (4 * np.pi))


# ------------------------------------------------------------------ N1
def part_N1(rng, G):
    nfr = 40 if QUICK else 160
    recs = []
    worst = dict(setmismatch=0, budget=-np.inf, kappa=np.inf, bathtub=np.inf, final=0.0, final_exact=0.0)
    nz = G[:, 2]
    dA = 4 * np.pi / len(G)
    for it in range(nfr):
        u = rng.random()
        s3 = 10 ** rng.uniform(-2, -0.4)
        if u < 0.3:
            s2 = 1.0
        elif u < 0.6:
            s2 = 1.0 - rng.uniform(0, 1) * s3
        else:
            s2 = rng.uniform(s3, 1.0)
        s = np.array([1.0, s2, s3])
        s1, s2, s3, S, Dl, T = spec(s)
        party = 'A' if rng.random() < 0.5 else 'B'
        eff = basis_povm_with_e3(rng) if rng.random() < 0.15 else random_povm(rng)
        # random diagonal phases (any frame is allowed; this just diversifies)
        V = np.array([u_ for _, u_ in refine(eff, s, party)])
        assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-10)
        r = direct_r(V, G)
        a_n = (S + Dl * nz) / (2 * T)
        theta = 1 - a_n
        bad_direct = r.max(axis=1) <= theta
        p, ph, q = frame_data(V)
        kp = p > 1e-14
        pp, hh, qq = p[kp], ph[kp] / p[kp][:, None], q[kp]
        t = qq / pp
        alpha = (1 + t) * (2 - S / T) - 1
        beta = Dl * (1 + t) / T
        vec = hh + beta[:, None] * np.array([0, 0, 1.0])[None, :]
        kappa = np.linalg.norm(vec, axis=1)
        d = alpha[None, :] - G @ vec.T                     # (N, K)
        bad_d = np.all(d >= 0, axis=1)
        # (a) set equality (allow boundary ties within 1e-12)
        mism = np.sum(bad_d != bad_direct)
        margin_pts = np.min(np.abs(r.max(axis=1) - theta)[bad_d != bad_direct]) if mism else None
        if mism and margin_pts > 1e-9:
            worst['setmismatch'] += int(mism)
        # (b) budget at every grid point
        bud = np.sum(pp[None, :] * d, axis=1) - (2 * s3 - 2 * Dl * nz)
        worst['budget'] = max(worst['budget'], float(bud.max()))
        # (c) kappa sum
        kap_slack = float(np.sum(pp * kappa) - (S - Dl * (s3 - Dl) / T))
        worst['kappa'] = min(worst['kappa'], kap_slack)
        # (d) bathtub per outcome (grid quadrature; relative slack)
        A = bad_direct.sum() * dA
        if A > 0:
            for i in range(len(pp)):
                lhs = float(np.sum(d[bad_direct, i]) * dA)
                rhs = kappa[i] * A * A / (4 * np.pi)
                worst['bathtub'] = min(worst['bathtub'], (lhs - rhs) / max(rhs, 1e-300) if rhs > 1e-10 else 1.0)
        # (e) final
        meas = A / (4 * np.pi)
        b = bound_pdF(s)
        worst['final'] = max(worst['final'], meas / b)
        if meas / b > 0.9:
            ex = exact_bad_measure_pdF(V, s) / b
            worst['final_exact'] = max(worst['final_exact'], ex)
        recs.append(dict(s=list(s), party=party, nvec=len(V), meas=meas, bound=b, ratio=meas / b, kappa_slack=kap_slack))
    return dict(frames=nfr, grid=len(G), worst=worst,
                note='budget<=0 required; kappa>=0 required; bathtub relative slack >= -grid error; final ratio <= 1'), recs


# ------------------------------------------------------------------ N2
def frame_from_x(x, N, s):
    Z = (x[:3 * N] + 1j * x[3 * N:6 * N]).reshape(N, 3)
    W, R = np.linalg.qr(Z)
    Dh = np.sqrt(np.asarray(s, dtype=float))
    return W.conj() * Dh[None, :]   # rows v_i = D^1/2 a_i with a_i = conj(W_i): sum a a^dag = I


def smooth_bad(V, G, s, tau):
    s1, s2, s3, S, Dl, T = spec(s)
    r = direct_r(V, G)
    th = 1 - (S + Dl * G[:, 2]) / (2 * T)
    m = r.max(axis=1) - th
    return float(np.mean(1 / (1 + np.exp(np.clip(m / tau, -50, 50)))))


def seed_band(N, s, rng, variant):
    """seed near E' (variant 0: (sqrt s1,0,0),(0,sqrt(s2/2),+-sqrt(s3/2))) or E (variant 1) in isometry form."""
    if variant == 0:
        A = np.array([[1, 0, 0], [0, 1 / np.sqrt(2), 1 / np.sqrt(2)], [0, 1 / np.sqrt(2), -1 / np.sqrt(2)]], dtype=complex)
    else:
        A = np.array([[1 / np.sqrt(2), 0, 1 / np.sqrt(2)], [1 / np.sqrt(2), 0, -1 / np.sqrt(2)], [0, 1, 0]], dtype=complex)
    W = np.zeros((N, 3), dtype=complex)
    W[:3] = A.conj()
    W += 0.15 * (rng.normal(size=(N, 3)) + 1j * rng.normal(size=(N, 3)))
    return np.concatenate([W.real.ravel(), W.imag.ravel()])


def part_N2(rng):
    spectra = [[1.0, 1.0, 0.05], [1.0, 1.0, 0.2], [1.0, 0.97, 0.06], [1.0, 17 / 19, 2 / 19], [1.0, 13 / 15, 2 / 15],
               [1.0, 0.7, 0.05], [1.0, 0.5, 0.3], [1.0, 0.95, 0.01], [1.0, 0.99, 0.3]]
    if QUICK:
        spectra = spectra[:4]
    Gc = fib_sphere(6000, rot=0.37)
    out = []
    for sr in spectra:
        s = np.array(sr)
        b = bound_pdF(s)
        best = (0.0, None, '')
        starts = []
        for N in ((3, 4) if QUICK else (3, 4, 6)):
            for rs in range(1 if QUICK else 2):
                starts.append((N, rng.normal(size=6 * N), 'random'))
            starts.append((N, seed_band(N, s, rng, 0), "seed E'"))
            starts.append((N, seed_band(N, s, rng, 1), 'seed E'))
        for N, x0, tag in starts:
            x = x0
            for tau in (2e-2, 5e-3, 1.5e-3):
                o = minimize(lambda xx: -smooth_bad(frame_from_x(xx, N, s), Gc, s, tau), x, method='Powell',
                             options=dict(maxfev=600 if QUICK else 2500, xtol=1e-5, ftol=1e-8))
                x = o.x
            V = frame_from_x(x, N, s)
            assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-9)
            ex = exact_bad_measure_pdF(V, s, 40000) / b
            if ex > best[0]:
                best = (ex, V, 'N=%d %s' % (N, tag))
        # reference frames
        Ep = np.array([[np.sqrt(s[0]), 0, 0], [0, np.sqrt(s[1] / 2), np.sqrt(s[2] / 2)], [0, np.sqrt(s[1] / 2), -np.sqrt(s[2] / 2)]], dtype=complex)
        exEp = exact_bad_measure_pdF(Ep, s, 40000) / b
        # refine best with a much finer exact integration
        ex_fine = exact_bad_measure_pdF(best[1], s, 400000) / b
        rec = dict(s=sr, bound=b, best_exact_ratio=best[0], best_exact_ratio_fine=ex_fine, best_from=best[2],
                   Eprime_exact_ratio=exEp, starts=len(starts))
        print('N2', json.dumps(rec, default=float), flush=True)
        out.append(rec)
        RES['N2_adversarial'] = out
        save()
    return out


# ------------------------------------------------------------------ N3
def spectrum_violating_T5(k, slack, Dl):
    """s1 = 1, s2 = 1 - Dl; s3 by bisection so that k(Dl+s3)T (1+slack) = (2+s3)  (T5 fails by factor 1+slack)."""
    lo, hi = 1e-9, 1.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if k * (Dl + mid) * (2 - Dl + mid) * (1 + slack) < (2 + mid):
            lo = mid
        else:
            hi = mid
    return np.array([1.0, 1.0 - Dl, lo])


def adversarial_povm(s, rng, kind):
    """POVMs whose filtered frames are band-type (E'), E-type, or two-outcome antipodal in the top block,
    each followed by a random unitary that commutes with D (phases; U(2) block if s1 = s2) applied to a."""
    if kind == 0:   # E'-type: a vectors e1, (e2 +- e3)/sqrt2
        A = [np.array([1, 0, 0]), np.array([0, 1, 1]) / np.sqrt(2), np.array([0, 1, -1]) / np.sqrt(2)]
    elif kind == 1:  # E-type
        A = [np.array([1, 0, 1]) / np.sqrt(2), np.array([1, 0, -1]) / np.sqrt(2), np.array([0, 1, 0])]
    else:            # two antipodal top-block directions, e3 split between them
        U2 = random_unitary(2, rng)
        tq = rng.uniform(0.1, 0.9)
        A = []
        for j in range(2):
            for sgn in (1, -1):
                a = np.zeros(3, dtype=complex)
                a[:2] = U2[:, j] / np.sqrt(2)
                a[2] = sgn * np.sqrt((tq if j == 0 else 1 - tq) / 2)
                A.append(a)
    A = [np.asarray(a, dtype=complex) for a in A]
    ph = np.exp(1j * rng.uniform(0, 2 * np.pi, 3))
    M = np.diag(ph)
    if abs(s[0] - s[1]) < 1e-15:
        M[:2, :2] = random_unitary(2, rng) @ M[:2, :2]
    A = [M @ a for a in A]
    eff = [np.outer(a, a.conj()) for a in A]
    assert np.allclose(sum(eff), np.eye(3), atol=1e-10), sum(eff)
    return eff


def part_N3(rng, G):
    ncase = 30 if QUICK else 120
    recs = []
    nz = G[:, 2]
    fails = 0
    for case in range(ncase):
        nX, nY = int(rng.integers(2, 9)), int(rng.integers(2, 12))
        k = min(nX, nY)
        slack = [1e-3, 1e-2, 0.1][case % 3]
        Dl = 0.0 if case % 2 == 0 else rng.uniform(0, 0.12)
        s = spectrum_violating_T5(k, slack, Dl)
        if s[2] > s[1]:
            continue
        s1, s2, s3, S, Dl, T = spec(s)
        povms = []
        for x in range(nX + nY):
            u = rng.random()
            povms.append(random_povm(rng) if u < 0.4 else adversarial_povm(s, rng, int(rng.integers(3))))
        parties = ['A'] * nX + ['B'] * nY
        Pside = 'A' if nX <= nY else 'B'
        frames = [refine(E, s, pa) for E, pa in zip(povms, parties)]
        a_n = (S + Dl * nz) / (2 * T)
        good = np.ones(len(G), dtype=bool)
        for fr, pa in zip(frames, parties):
            if pa == Pside:
                V = np.array([u_ for _, u_ in fr])
                good &= direct_r(V, G).max(axis=1) > 1 - a_n
        if not good.any():
            fails += 1
            recs.append(dict(case=case, nX=nX, nY=nY, s=list(s), slack=slack, success=False))
            print('N3 no good point', recs[-1], flush=True)
            continue
        gi = int(np.flatnonzero(good)[len(np.flatnonzero(good)) // 2])
        n = G[gi:gi + 1]
        choice = []
        for fr in frames:
            V = np.array([u_ for _, u_ in fr])
            r = direct_r(V, n)[0]
            i = int(np.argmax(r))
            choice.append(fr[i][0])
        psi = np.zeros(9, dtype=complex)
        for i in range(3):
            psi[4 * i] = s[i]
        psi /= np.linalg.norm(psi)
        pmin = np.inf
        for x in range(nX):
            for y in range(nX, nX + nY):
                P = np.real(psi.conj() @ np.kron(povms[x][choice[x]], povms[y][choice[y]]) @ psi)
                pmin = min(pmin, P)
        ok = pmin > 1e-12
        if not ok:
            fails += 1
        recs.append(dict(case=case, nX=nX, nY=nY, k=k, s=list(s), slack=slack, success=bool(ok), min_born=float(pmin),
                         n_good=int(good.sum())))
    summ = dict(cases=len(recs), failures=fails, min_born=min(r['min_born'] for r in recs if r.get('success')),
                min_slack=min(r['slack'] for r in recs))
    return summ, recs


def main():
    t0 = time.time()
    rng = np.random.default_rng(424242 if MODE != 'n2' else 777)
    G = fib_sphere(100000 if QUICK else 400000, rot=0.123)
    if MODE in ('quick', 'n1n3', 'all'):
        rngc = np.random.default_rng(5)
        chk = []
        for sr in ([1.0, 0.9, 0.2], [1.0, 1.0, 0.1]):
            s = np.array(sr)
            V = np.array([u_ for _, u_ in refine(random_povm(rngc, 4), s, 'B')])
            Gm = fib_sphere(400000 if QUICK else 2000000, rot=0.77)
            S_, Dl_, T_ = s[0] + s[1], s[0] - s[1], s.sum()
            mc = float(np.mean(direct_r(V, Gm).max(axis=1) <= 1 - (S_ + Dl_ * Gm[:, 2]) / (2 * T_)))
            chk.append(dict(s=sr, exact=exact_bad_measure_pdF(V, s, 100000), grid=mc, ngrid=len(Gm)))
            Ep = np.array([[np.sqrt(s[0]), 0, 0], [0, np.sqrt(s[1] / 2), np.sqrt(s[2] / 2)], [0, np.sqrt(s[1] / 2), -np.sqrt(s[2] / 2)]], dtype=complex)
            chk.append(dict(s=sr, frame="E'", exact=exact_bad_measure_pdF(Ep, s, 100000), bound=bound_pdF(s)))
        RES['integrator_check'] = chk
        print('integrator check', chk, flush=True)
        save()
        RES['N1_proof_steps'], RES['N1_records'] = part_N1(rng, G)
        print('N1', RES['N1_proof_steps'], flush=True)
        save()
        RES['N3_end_to_end'], RES['N3_records'] = part_N3(rng, G)
        print('N3', RES['N3_end_to_end'], flush=True)
        save()
    if MODE in ('quick', 'n2', 'all'):
        part_N2(rng)
        RES['N2_max_best_exact_ratio'] = max(r['best_exact_ratio_fine'] for r in RES['N2_adversarial'])
        print('N2 max', RES['N2_max_best_exact_ratio'], flush=True)
    RES['seconds'] = time.time() - t0
    RES['mode'] = MODE
    print('done', RES['seconds'], flush=True)
    save()


if __name__ == '__main__':
    main()
