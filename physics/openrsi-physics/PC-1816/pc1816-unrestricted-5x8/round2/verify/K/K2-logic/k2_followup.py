#!/usr/bin/env python3
"""K2 follow-up (NUMERICAL): for the best frame of every adversarial spectrum, (a) re-evaluate the bad-set
ratio at 100000 azimuths, (b) evaluate every link of the Step-4a chain
    S A^2/4pi <= sum_i p_i int_B d_i = s3' A - Delta int_B n_z <= s3 A - Delta A^2/4pi
(ratios of each bathtub to its lower bound, which must be >= 1 and tend to 1 at extremisers), and
(c) report whether the extremiser is E-like (all h_i = +-z, bad set = zone {0 <= n_z <= s3/s1}).
Also (d): A1's relaxed set R = {n in H : sum_i (p_i n.h_i)^+ <= s3} for the extremal frame E equals B
(so at E all of A1's chain is tight except the integrated relaxation inequality).
Writes results_followup.json.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import k2_core as K  # noqa: E402


def main():
    out = dict(spectra=[])
    for part in (0, 1):
        fn = os.path.join(HERE, 'adv_part%d.json' % part)
        if not os.path.exists(fn):
            continue
        d = json.load(open(fn))
        for rec in d['spectra']:
            s = np.array(rec['s'])
            s1, s2, s3 = s
            S, Dl = s1 + s2, s1 - s2
            b = rec['best']
            p = np.array(b['data']['p'])
            h = np.array(b['data']['h'])
            t = np.array(b['data']['t'])
            mu = K.bad_measure_H(p, h, t, 100000, 0.37)
            A, Id, Inz = K.integrals_on_B(p, h, t, 20000)
            lb = A ** 2 / (4 * np.pi)
            s3p = float(np.sum(p * t))
            big = p > 1e-6 * S
            ez = bool(np.all(np.abs(np.abs(h[big, 2]) - 1) < 1e-4))
            out['spectra'].append(dict(
                s=list(s), best_family=b['fam'], best_K=b['K'], best_start=b['start'],
                ratio_100000=mu / (s3 / s1), ratio_40000=b['ratio_40000'],
                bathtub_d_ratios=[float(x / lb) for x in Id[big]], bathtub_nz_ratio=float(Inz / lb),
                identity_rhs_minus_sum=float((s3p * A - Dl * Inz) - np.sum(p * Id)),
                chain_rhs_over_lhs=float((s3 * A - Dl * Inz) / (S * lb)),
                E_like_all_h_pm_z=ez, s3prime_over_s3=s3p / s3))
            print(out['spectra'][-1], flush=True)
    # (d) relaxed set for E on a fine (z, phi) grid
    recs = []
    for s in ([1, .96, .05], [1, .7, .05], [1, 1, .1]):
        s = np.array(s, float)
        V = K.E_frame(s)
        p, h, q, q0 = K.frame_data(V)
        Nz, Nph = 4000, 64
        z = (np.arange(Nz) + 0.5) / Nz
        ph = (np.arange(Nph) + 0.5) * 2 * np.pi / Nph
        Z, PH = np.meshgrid(z, ph, indexing='ij')
        rho = np.sqrt(1 - Z ** 2)
        n = np.stack([rho * np.cos(PH), rho * np.sin(PH), Z], axis=-1).reshape(-1, 3)
        nh = n @ h.T
        R = np.sum(np.clip(p[None, :] * nh, 0, None), axis=1) <= np.sum(q) + 1e-15
        B = np.all(nh <= (q / p)[None, :] + 1e-15, axis=1)
        recs.append(dict(s=list(s), muH_R=float(R.mean()), muH_B=float(B.mean()), s3_over_s1=s[2] / s[0],
                         sets_identical_on_grid=bool(np.all(R == B))))
        print(recs[-1], flush=True)
    out['relaxed_set_of_E'] = recs
    json.dump(out, open(os.path.join(HERE, 'results_followup.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
