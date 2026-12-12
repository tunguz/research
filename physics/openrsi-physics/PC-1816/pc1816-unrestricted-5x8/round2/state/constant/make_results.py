#!/usr/bin/env python3
"""Assemble results.json for track K from the proof text, symbolic checks and numerics.

Also computes (exact rationals + a numerical scan) the corner of the new admissible region
for each open shape: minimal s3/s1 and minimal g3 = s3^2/(s1^2+s2^2+s3^2) (Tr G = 1) under
  (i)  s1 < s2 + s3
  (K)  s1 (2 s1 + s3) < k (s1 - s2 + s3)(s1 + s2 + s3),  k = min(|X|,|Y|)
compared with the round-one region (i) + s1 <= 2 m s3 and with (i) + s1 < m s3.
"""
import json
import os
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def region_corner(k, m):
    y0 = Fr(2, 4 * k - 1)                      # vertex Delta = s3 = y0 (s1 = 1)
    x0 = 1 - y0
    g3_vertex = y0 ** 2 / (1 + x0 ** 2 + y0 ** 2)
    # numerical scan of min g3 over the open region (s1 = 1): for fixed y the largest admissible x
    best = (np.inf, None)
    for y in np.linspace(float(y0) * (1 + 1e-9), 1.0, 200001):
        xs = (1 + y) ** 2 - (2 + y) / k        # (K): k((1+y)^2 - x^2) > 2 + y
        if xs <= 0:
            continue
        x = min(1.0, np.sqrt(xs), 1.0)
        if x <= 1 - y or x < y:                # need (i) x > 1 - y and x >= y
            continue
        g3 = y ** 2 / (1 + x ** 2 + y ** 2)
        if g3 < best[0]:
            best = (g3, (x, y))
    old = Fr(1, 2 * m)
    c1 = Fr(1, m)
    return dict(k=k, m=m,
                s3_over_s1_min_round1=str(old), s3_over_s1_min_constant1=str(c1),
                s3_over_s1_min_new=str(y0), s3_over_s1_min_new_float=float(y0),
                vertex_s2_over_s1=str(x0),
                g3_min_round1=str(old ** 2 / (2 + old ** 2)), g3_min_round1_float=float(old ** 2 / (2 + old ** 2)),
                g3_min_constant1_float=float(c1 ** 2 / (2 + c1 ** 2)),
                g3_min_new_vertex=str(g3_vertex), g3_min_new_vertex_float=float(g3_vertex),
                g3_min_new_scan=best[0], g3_scan_argmin_s2_s3=best[1],
                g3_over_g1_min_new=str(y0 ** 2), g3_over_g1_min_round1=str(old ** 2))


PROOF = [
    "Setting (A1, verified): pure state, Schmidt amplitudes s1>=s2>=s3>=0, D=diag(s), S=s1+s2, Delta=s1-s2, "
    "T=s1+s2+s3. Each input of either party gives (rank-one refinement, u=D^1/2 conj(alpha) for Alice, D^1/2 beta "
    "for Bob) a frame {v_i} with sum v_i v_i^dag = D, and p(a,b|x,y) >= |v_b^dag v_a|^2. Picking one refined outcome "
    "per input with every Alice-Bob pair of picks non-orthogonal gives a perfect deterministic strategy.",
    "Step 1 (common ray): for n in S^2 let e(n)=(c(n),0), c(n) the qubit ray with Bloch vector n. For v=(w,gamma): "
    "|e^dag v|^2=(p+n.(p h))/2 with p=|w|^2, h the Bloch vector of w, q=|gamma|^2; r(n)=|e^dag v|^2/|v|^2. Since "
    "sum_i |e^dag v_i|^2 = e^dag D e = (S+Delta n_z)/2 and sum |v_i|^2 = T, every frame has an outcome with "
    "r >= a(n) := (S+Delta n_z)/(2T).",
    "Step 2 (two-vector lemma): unit x,y with |x.e|^2 >= c and |y.e|^2 > 1-c satisfy |x^dag y| >= |x.e||e.y| - "
    "sqrt(1-|x.e|^2) sqrt(1-|e.y|^2) > 0.",
    "Step 3 (bathtub lemma): if B in S^2 has area A and f(n)=alpha-kappa n.k >= 0 on B (|k|=1, kappa>=0), then "
    "int_B f dA >= kappa A^2/(4 pi). Proof: Archimedes gives area{alpha-sigma <= kappa n.k <= alpha} <= 2 pi sigma/kappa, "
    "so by the layer-cake formula int_B f = int_0^oo area{n in B: f>sigma} dsigma >= int_0^oo (A-2 pi sigma/kappa)^+ "
    "dsigma. Special cases: int_B n_z dA >= A^2/(4pi) for B in H={n_z>=0}, and >= A^2/(4pi)-A for any B. Equality "
    "forces B to equal a.e. the band {alpha-kappa A/(2pi) < kappa n.k <= alpha} (the zone {0<=n_z<=A/2pi}, the south cap).",
    "Step 4 (per-outcome slack, the new ingredient): outcomes with p_i>0 have sum p_i = S, sum p_i h_i = Delta z, "
    "sum q_i <= s3 (outcomes with p_i=0 have r=0). For a threshold theta(n) affine in n_z, r_i <= theta iff "
    "n.h_i <= tau_i(n) := 2 theta(n)(1+t_i)-1, t_i=q_i/p_i. On the bad set B={n: r_i(n)<=theta(n) for all i} the slacks "
    "d_i=tau_i-n.h_i are >= 0 and satisfy the exact identity sum_i p_i d_i(n) = 2 theta(n)(S+sum q_i) - S - Delta n_z "
    "<= 2 theta(n) T - S - Delta n_z. (A1 instead bounded sum (p_i n.h_i)^+ <= s3, which loses the factor 2.)",
    "Step 4a theta=1/2: sum p_i d_i <= s3 - Delta n_z; Step 3 on each d_i: S A^2/(4pi) <= s3 A - Delta int_B n_z. "
    "On H: (S+Delta) A/(4pi) <= s3, i.e. mu_H(B)=A/(2pi) <= s3/s1 (sharp: frame E). On S^2: mu_S(B)=A/(4pi) <= "
    "(s3+Delta)/(2 s1).",
    "Step 4b theta=1-S/(2T) on H: budget 2 s3 - Delta n_z, mu_H <= 2 s3/s1. Step 4c theta=1-s2/T on S^2: budget "
    "2 s3 + Delta - Delta n_z, mu_S <= (s1-s2+s3)/s1 (sharp at s1=s2: frame E').",
    "Step 4d theta(n)=1-a(n): budget exactly 2 s3 - 2 Delta n_z (uses T=S+s3). Now d_i = alpha_i - n.(h_i+beta_i z) "
    "with beta_i=Delta(1+t_i)/T>=0; kappa_i=|h_i+beta_i z| >= 1+beta_i h_iz, so sum p_i kappa_i >= S + (Delta/T) "
    "sum (p_i+q_i) h_iz >= S - Delta(s3-Delta)/T. Step 3: [S-Delta(s3-Delta)/T] A^2/(4pi) <= 2 s3 A - 2 Delta int_B n_z. "
    "On S^2: mu_S <= 2(s3+Delta)/Q, Q = S+2Delta-Delta(s3-Delta)/T = 2 s1(2 s1+s3)/T; on H: mu_H <= 4 s3/Q.",
    "Step 5 (union bound and selection): rule 4a for all m inputs: if m s3/s1 < 1 some n in H is good for every "
    "input (r>1/2), Step 2 with c=1/2. Rules 4b-4d for the k_P inputs of ONE party P, the other party at its automatic "
    "threshold a(n) (>= S/(2T) on H, >= s2/T on S^2, exactly a(n) for 4d): if k_P x bound < 1, some n is good for all "
    "of P's inputs, the other party picks argmax r >= a(n), Step 2 with c=a(n) gives non-orthogonality. The other "
    "party's number of inputs never enters.",
    "Step 6 (strictness): if k_P x bound = 1 and the bad sets cover, each attains its bound and they are pairwise "
    "disjoint a.e. By the equality case of Step 3: hemisphere rules -> every bad set is the same zone {0<=n_z<=b} "
    "(for Delta>0 from the n_z bathtub; for Delta=0 the d_i bathtubs force a zone {-tau_- <= n.h <= tau_+} inside H, "
    "i.e. h=z and tau_-=0, which for the asymmetric rule is impossible because tau_->0); sphere rules -> every bad "
    "set is the same south cap (Delta>0) or, for Delta=0, a zone containing a great circle in its closure (in its "
    "interior for the asymmetric rules, where tau_+-  >= s3/T > 0). Identical sets of positive measure overlap; zones "
    "with great circles in their interiors overlap pairwise; among three zones with great circles in their closures "
    "two overlap. Contradiction for k_P>=2 (asymmetric rules) and m>=3 (theta=1/2); every pseudo-telepathy game has "
    "|X|,|Y|>=2.",
    "Conclusions, for every pseudo-telepathy game (k = |X| or k = |Y|, so also k=min(|X|,|Y|); m=|X|+|Y|): "
    "(T1) s1 < m s3 [4a on H]; (T2) s1 < 2k s3 [4b]; (T3) 2 s1 < m(s1-s2+s3) [4a on S^2]; (T4) s1 < k(s1-s2+s3) [4c]; "
    "(T5) s1(2s1+s3) < k(s1-s2+s3)(s1+s2+s3) [4d on S^2]; (T6) s1(2s1+s3) < 2k s3 (s1+s2+s3) [4d on H]. "
    "T5 => T4 => T3 and T6 => T2 => T1 (2k<=m, T<=2s1+s3, Q>=S+Delta). With (i) s1-s2<s3: T5 gives s3/s1 > 2/(4k-1) "
    "(F(Delta)=k(Delta+y)-(2+y)/(2-Delta+y) increases in Delta on [0,y], so the minimum sits at Delta=s3).",
]


def main():
    sym = json.load(open(os.path.join(HERE, 'results', 'symbolic_checks.json')))
    num = json.load(open(os.path.join(HERE, 'results', 'bounds.json')))
    vpath = os.path.join(HERE, 'results', 'vertex_search.json')
    vtx = json.load(open(vpath)) if os.path.exists(vpath) else None
    rpath = os.path.join(HERE, 'results', 'recheck_A.json')
    rchk = json.load(open(rpath)) if os.path.exists(rpath) else None
    shapes = [('5x8', 5, 8), ('6x7', 6, 7), ('7x6', 7, 6), ('4x11', 4, 11), ('4x10', 4, 10), ('3x14', 3, 14),
              ('5x9 (Cabello, sanity)', 5, 9)]
    table = {}
    for name, X, Y in shapes:
        table[name] = region_corner(min(X, Y), X + Y)
    out = dict(
        track='K (round 2): sharper constant in condition (ii) and new spectral conditions',
        labels=dict(T1_T6='exact (proof; algebra checked by symbolic_checks.py)',
                    sharpness_E_Eprime='exact (explicit frames, symbolic_checks.py P7)',
                    meridian_coverings='exact elementary argument + numerical grid check (test_bounds.py part D)',
                    bounds_companion='numerical (test_bounds.py parts A-C)'),
        theorems={
            'T1': 's1 < m s3  (m=|X|+|Y|; constant 2 -> 1; per-input bound s3/s1 is attained)',
            'T2': 's1 < 2k s3  (k=|X| or |Y|)',
            'T3': '2 s1 < m (s1 - s2 + s3)',
            'T4': 's1 < k (s1 - s2 + s3)',
            'T5': 's1 (2 s1 + s3) < k (s1 - s2 + s3)(s1 + s2 + s3)   [strongest; with (i): s3/s1 > 2/(4k-1)]',
            'T6': 's1 (2 s1 + s3) < 2k s3 (s1 + s2 + s3)',
            'in_G_eigenvalues': 'substitute s_i = sqrt(g_i); e.g. 5x8: g3/g1 > 4/361 (round 1: 1/676)'},
        proof=PROOF,
        sharpness={
            'E': 'frame {(sqrt(s1/2),0,+-sqrt(s3/2)), (0,sqrt(s2),0)} (filtered frame of an orthonormal basis): bad set '
                 'in H at threshold 1/2 is exactly {0<=n_z<=s3/s1}, measure s3/s1 = bound of Step 4a (H). So the '
                 'symmetric-threshold uniform-hemisphere union bound of A1 cannot give a constant below 1.',
            'Eprime': "frame {(sqrt(s1),0,0), (0,sqrt(s2/2),+-sqrt(s3/2))} at s1=s2: bad set at threshold 1-s2/T has "
                      "full-sphere measure exactly s3/s1 = bound of Step 4c, so at s1=s2 the union bound of T4/T5 "
                      "cannot exclude more than s3/s1 <= 1/k.",
            'meridian_coverings': 'at s1=s2, k rotated copies of the symmetric E\' (q split equally) have bad sets '
                                  '{|n.u_j|<=s3/s1}, u_j=(cos(j pi/k), sin(j pi/k),0); they cover S^2 iff s3/s1 >= '
                                  'sin(pi/(2k)). For threshold 1/2, m copies of symmetric E cover H iff s3/s1 >= '
                                  '2 sin(pi/(2m)). So at s1=s2 a common-ray argument with these thresholds can never '
                                  'exclude s3/s1 >= sin(pi/(2k)) (asymmetric) or s3/s1 >= 2 sin(pi/(2m)) (threshold '
                                  '1/2); proven exclusion stops at 1/k and 2/m. Whether some covering reaches below '
                                  'sin(pi/(2k)) is open (zone shapes only were tested).'},
        region_corners=table,
        symbolic_checks={kk: v for kk, v in sym.items() if kk != 'P9_table'},
        numerics=dict(
            A_random=num.get('A_random'),
            B_max_exact_ratio_per_rule=num.get('B_max_exact_ratio_per_rule'),
            B_max_grid_ratio_per_rule=num.get('B_max_grid_ratio_per_rule'),
            C_multi_input=num.get('C_multi_input'),
            D_meridian_coverings=num.get('D_meridian_coverings'),
            B_adversarial_records=[{kk: d[kk] for kk in ('s', 'rule', 'bound', 'best_exact_ratio', 'best_exact_from')}
                                   for d in num.get('B_adversarial', [])],
            seconds=num.get('seconds')),
        vertex_search_numerical_conjecture=vtx,
        recheck_A_quadrature=(None if rchk is None else dict(n=rchk['n'], max_exact_4000=rchk['max_exact_4000'],
                                                            max_exact_64000=rchk['max_exact_64000'])),
        notes=[
            'recheck_A: the only frames printing above 1+1e-13 are two-outcome frames at s1=s2 (s3/s1=0.218); their bad '
            'set is analytically a zone of measure (2c-1)+c s3/s1 = s3/s1, i.e. exactly the bound, so the printed '
            '1.5e-6 (2.7e-7 at 64000 meridians) is integration error of the meridian quadrature near tangency.',
            'vertex_search was stopped by the wall-time safeguard during spectrum 3 of 4; spectra (1,17/19,2/19) and '
            '(1,13/15,2/15) completed (20 optimised frames each); the conjectural vertex was recomputed with '
            "'vertex_search.py conj-only'. Along s1-s2=s3 the band (E') value gives the closed form "
            's3/s1 = (2/3)(sqrt((k+1)^2+3)-(k+1)): k=4 0.1943, k=5 0.1633, k=6 0.1407 (CONJECTURE, not proven).',
            'test_bounds part B also found E\' optimal for rule pdF at (1,0.96,0.05) (0.591 of bound) and (1,0.895,0.105) '
            '(0.593); outside condition (i), at (1,0.7,0.05), a non-band frame is better (0.466 vs 0.25), so the band '
            'conjecture is restricted to the admissible region.'],
        open_issues=[
            'T5 is attained only at s1=s2; for s1-s2>0 the n_z bathtub (south cap) is never realised, leaving about 40% '
            'slack at the vertex. A sharp analysis would move the 5x8 vertex from 2/19 toward the conjectural 0.163.',
            'The union bound is lossy (extremal bad sets coincide). At s1=s2 the common-ray method limit lies in '
            '[1/k, sin(pi/2k)]; only zone-shaped coverings were tested.',
            'Not attempted: common rays outside the top block (CP^2), non-uniform test measures beyond caps and '
            'hemisphere/sphere mixtures, input-dependent thresholds, dimension d>3.',
            'Numerical caps: structured family with <= 5 (test_bounds) / <= 6 (vertex_search) base outcomes, '
            '4 + 2 spectra searched adversarially, Powell local search with 3-5 starts per K, exact meridian integration '
            'with error ~1e-6.',
            'Downstream not re-run: A2 region_real.py, A3/B1 5x8 loops and C-track state scans can be restricted to '
            '(i) + T5; A2 minimizers at s3 = s1/(2m) are now outside the region.',
            'All conditions are necessary only; no pseudo-telepathy game at a non-maximally entangled two-qutrit state '
            'is known.'],
        files=['core.py', 'symbolic_checks.py', 'test_bounds.py', 'vertex_search.py', 'recheck_A.py', 'make_results.py',
               'results/symbolic_checks.json', 'results/bounds.json', 'results/vertex_search.json',
               'results/recheck_A.json', 'results.json', 'logs/recheck_A.log',
               'logs/symbolic_checks.log', 'logs/bounds_full.log', 'logs/bounds_quick.log', 'logs/vertex_search.log',
               'logs/make_results.log'],
    )
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=float)
    for name, d in table.items():
        print(name, 'k=%d m=%d' % (d['k'], d['m']), 's3/s1 >', d['s3_over_s1_min_new'],
              '(round1 %s, const1 %s)' % (d['s3_over_s1_min_round1'], d['s3_over_s1_min_constant1']),
              ' g3 min: new %.5f (scan %.5f) round1 %.6f' % (d['g3_min_new_vertex_float'], d['g3_min_new_scan'],
                                                           d['g3_min_round1_float']))
    print('wrote results.json')


if __name__ == '__main__':
    main()
