#!/usr/bin/env python3
"""K2 adversarial verification: deterministic checks (NUMERICAL unless stated).

 1. overlap identity r_i(n) = p_i(1+n.h_i)/(2(p_i+q_i)) vs direct qubit-ray overlap (random frames)
 2. frame E: resolves D; bad set on H at threshold 1/2 is {0 <= n_z <= s3/s1}; L(phi) constant
 3. identity sum_{p_i>0} p_i d_i(n) = s3' - Delta n_z (random frames, random n) and the full chain of
    Step 4a on bad sets: int_B d_i >= A^2/4pi (each i), int_B n_z >= A^2/4pi, S A^2/4pi <= s3 A - Delta int n_z
 4. random frames (rank-one POVM family, Alice and Bob conventions, and the relaxed data family):
    mu_H(B) / (s3/s1) <= 1
 5. end-to-end: physical POVMs + state |psi> = sum s_i |ii>, Born probabilities of the selection
    made at a common ray outside all bad sets, at spectra with m s3 < s1 (T1 says: no game there)
Writes results_checks.json.
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import k2_core as K  # noqa: E402

OUT = os.path.join(HERE, 'results_checks.json')


def rand_spectrum(rng):
    s3 = 10 ** rng.uniform(-2.3, -0.2)
    u = rng.random()
    if u < 0.3:
        s2 = 1.0
    elif u < 0.6:
        s2 = 1.0 - rng.uniform(0, 1) * s3
    else:
        s2 = rng.uniform(s3, 1.0)
    s3 = min(s3, s2)
    return np.array([1.0, s2, s3])


def main():
    t0 = time.time()
    rng = np.random.default_rng(777)
    out = {}

    # 1 ------------------------------------------------------------
    err = 0.0
    for _ in range(300):
        s = rand_spectrum(rng)
        Kk = int(rng.integers(3, 8))
        V = K.rank1_povm_frame(rng.normal(size=6 * Kk), Kk, s, party=('A' if rng.random() < .5 else 'B'))
        assert np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-12)
        n = rng.normal(size=3)
        n /= np.linalg.norm(n)
        p, h, q, q0 = K.frame_data(V)
        rB = p * (1 + h @ n) / (2 * (p + q))
        rD = K.r_overlap(V, n)[np.abs(V[:, 0]) ** 2 + np.abs(V[:, 1]) ** 2 > 1e-300]
        err = max(err, float(np.max(np.abs(rB - rD))))
    out['1_overlap_identity_max_err'] = err
    print('1 overlap identity max err', err, flush=True)

    # 2 ------------------------------------------------------------
    recE = []
    for s in ([1, 1, .05], [1, .96, .05], [1, .895, .105], [1, .7, .05], [1, .5, .3], [1, 1, 1], [1, .3, .01],
              [1, 0.9999, 1e-3]):
        s = np.array(s, float)
        V = K.E_frame(s)
        res_err = float(np.max(np.abs(V.T @ V.conj() - np.diag(s))))
        p, h, q, q0 = K.frame_data(V)
        t = q / p
        phis = (np.arange(997) + 0.5) * 2 * np.pi / 997
        br, bad, _, _ = K.meridian_pieces(p, h, t, phis)
        L = np.sum((br[:, 1:] - br[:, :-1]) * bad, axis=1)
        # direct pointwise check of the zone on random points of H
        pts = rng.normal(size=(20000, 3))
        pts /= np.linalg.norm(pts, axis=1)[:, None]
        pts[:, 2] = np.abs(pts[:, 2])
        badpt = np.array([np.all(K.r_overlap(V, n) <= 0.5 + 1e-13) for n in pts])
        zone = (pts[:, 2] <= s[2] / s[0])
        # points within 1e-9 of the zone boundary are excluded from the comparison
        far = np.abs(pts[:, 2] - s[2] / s[0]) > 1e-9
        recE.append(dict(s=list(s), resolve_err=res_err, L_min=float(L.min()), L_max=float(L.max()),
                         s3_over_s1=s[2] / s[0], measure=K.bad_measure_H(p, h, t, 4000),
                         pointwise_mismatch=int(np.sum(badpt[far] != zone[far]))))
        print('2 E', recE[-1], flush=True)
    out['2_E_frame'] = recE

    # 3 ------------------------------------------------------------
    id_err, chain = 0.0, []
    worst = dict(bathtub_d=np.inf, bathtub_nz=np.inf, chain=np.inf)
    for it in range(250):
        s = rand_spectrum(rng)
        s1, s2, s3 = s
        S, Dl = s1 + s2, s1 - s2
        Kk = int(rng.integers(2, 7))
        if rng.random() < 0.5:
            V = K.rank1_povm_frame(rng.normal(size=6 * max(Kk, 3)), max(Kk, 3), s)
        else:
            V = K.relaxed_data(rng.normal(size=5 * Kk), Kk, s)
        p, h, q, q0 = K.frame_data(V)
        t = q / p
        for _ in range(5):
            n = rng.normal(size=3)
            n /= np.linalg.norm(n)
            d = t - h @ n
            id_err = max(id_err, abs(float(np.sum(p * d)) - (float(np.sum(q)) - Dl * n[2])))
        A, Id, Inz = K.integrals_on_B(p, h, t, 3000)
        if A <= 1e-9:
            continue
        lb = A ** 2 / (4 * np.pi)
        worst['bathtub_d'] = min(worst['bathtub_d'], float(np.min(Id) / lb))
        worst['bathtub_nz'] = min(worst['bathtub_nz'], float(Inz / lb))
        lhs = S * lb
        rhs = s3 * A - Dl * Inz
        worst['chain'] = min(worst['chain'], float(rhs / lhs))
        chain.append(dict(s=list(s), A=A, muH=A / (2 * np.pi), ratio=A / (2 * np.pi) / (s3 / s1),
                          min_Id_over_lb=float(np.min(Id) / lb), Inz_over_lb=float(Inz / lb),
                          rhs_over_lhs=float(rhs / lhs)))
    out['3_identity_max_err'] = id_err
    out['3_chain_worst_ratios'] = worst
    out['3_chain_n'] = len(chain)
    out['3_chain_max_mu_ratio'] = max(c['ratio'] for c in chain) if chain else None
    print('3 identity err', id_err, 'worst ratios (should be >= 1)', worst, 'n', len(chain),
          'max mu ratio', out['3_chain_max_mu_ratio'], flush=True)

    # 4 ------------------------------------------------------------
    fam = {'povmB': [], 'povmA': [], 'relaxed': []}
    for it in range(1500):
        s = rand_spectrum(rng)
        Kk = int(rng.integers(2, 9))
        which = ('povmB', 'povmA', 'relaxed')[it % 3]
        if which == 'relaxed':
            V = K.relaxed_data(3 * rng.normal(size=5 * Kk), Kk, s)
        else:
            Kp = max(Kk, 3)
            V = K.rank1_povm_frame(rng.normal(size=6 * Kp), Kp, s, party=which[-1])
        p, h, q, q0 = K.frame_data(V)
        mu = K.bad_measure_H(p, h, q / p, 1500)
        fam[which].append(mu / (s[2] / s[0]))
    out['4_random_max_ratio'] = {k: float(max(v)) for k, v in fam.items()}
    out['4_random_n'] = {k: len(v) for k, v in fam.items()}
    print('4 random max ratio', out['4_random_max_ratio'], flush=True)

    # 5 ------------------------------------------------------------
    recs = []
    for case in range(60):
        nX, nY = int(rng.integers(2, 7)), int(rng.integers(2, 10))
        m = nX + nY
        slack = [1e-3, 1e-2, 0.1][case % 3]
        s3 = 1.0 / (m * (1 + slack))
        s2 = 1.0 if case % 2 == 0 else rng.uniform(s3, 1.0)
        s = np.array([1.0, s2, s3])
        psi = np.zeros(9, complex)
        sn = s / np.linalg.norm(s)
        for i in range(3):
            psi[4 * i] = sn[i]
        povms, frames = [], []
        for x in range(m):
            party = 'A' if x < nX else 'B'
            kind = rng.integers(3)
            if kind == 0:     # E-type projective measurement (extremal), with random phases
                ph = np.exp(1j * rng.uniform(0, 2 * np.pi, 3))
                Vf = K.E_frame(s) * ph[None, :]
            else:
                Kp = int(rng.integers(3, 7))
                Vf = K.rank1_povm_frame(rng.normal(size=6 * Kp), Kp, s, party=party)
            # POVM elements (rank one) from the filtered vectors
            Dmh = 1 / np.sqrt(s)
            effs = []
            for u in Vf:
                a = Dmh * u
                alpha = a.conj() if party == 'A' else a
                effs.append(np.outer(alpha, alpha.conj()))
            assert np.allclose(sum(effs), np.eye(3), atol=1e-10)
            povms.append(effs)
            frames.append(Vf)
        # common ray outside every bad set: random search on H
        found = None
        for _ in range(20000):
            n = rng.normal(size=3)
            n /= np.linalg.norm(n)
            n[2] = abs(n[2])
            sel = []
            okn = True
            for Vf in frames:
                r = K.r_overlap(Vf, n)
                if r.max() <= 0.5:
                    okn = False
                    break
                sel.append(int(np.argmax(r)))
            if okn:
                found = (n, sel)
                break
        if found is None:
            recs.append(dict(m=m, s=list(s), success=False))
            print('5 FAILED', recs[-1], flush=True)
            continue
        n, sel = found
        pmin = np.inf
        for x in range(nX):
            for y in range(nX, m):
                pr = float(np.real(psi.conj() @ np.kron(povms[x][sel[x]], povms[y][sel[y]]) @ psi))
                pmin = min(pmin, pr)
        recs.append(dict(m=m, nX=nX, nY=nY, s=list(s), slack=slack, success=True, min_born=pmin))
    out['5_end_to_end'] = dict(cases=len(recs), all_success=all(r['success'] for r in recs),
                               min_born=min(r['min_born'] for r in recs if r['success']))
    print('5 end-to-end', out['5_end_to_end'], flush=True)
    out['seconds'] = time.time() - t0
    json.dump(out, open(OUT, 'w'), indent=1, default=float)
    print('done', out['seconds'])


if __name__ == '__main__':
    main()
