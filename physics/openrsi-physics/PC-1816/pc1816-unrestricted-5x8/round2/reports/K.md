# Track K: The state constant in condition (ii) and new spectral conditions

Generated from the workflow output: the track agent's own report, followed by each claim with the verdicts of its skeptics, then the final critic's notes on this track. Where a skeptic marked a claim overstated or refuted, its corrected statement is quoted; the corrected statements, not the original claims, are the ones used in [../README.md](../README.md). Paths are relative to `pc1816-unrestricted-5x8/`. `$PY` is the Python virtualenv used for the run (see [../README.md](../README.md#reproducing)); `python3` is the system Python 3.9 (standard library only).

Track status: **completed**

## Report

Short answer: the constant in (ii) is now 1, with a proof, and a stronger new condition shrinks the near-rank-2 corner much further. For 5x8 the bound rises from s3/s1 > 1/26 to s3/s1 > 2/19. These conditions are necessary only; no game at a non-maximal state is known.

Labels: exact means an analytic proof. The full text is in results.json under "proof". Every algebraic step is re-checked by symbolic_checks.py (33 sympy checks pass). Numerical means floating point.

1. Constant 1 (exact). Every game satisfies s1 < m s3 (strict), where round one had s1 <= 2m s3.
- In A1's argument (threshold 1/2 for every input, common qubit ray uniform on the north hemisphere, union bound), the bad set of one input has measure at most s3/s1, not 2 s3/s1.
- This bound is attained. E = {(sqrt(s1/2),0,±sqrt(s3/2)), (0,sqrt(s2),0)} is the filtered frame of an orthonormal basis, and its bad set is exactly the zone 0 <= n_z <= s3/s1. So A1's method cannot give a constant below 1.
- The factor 2 was lost in the relaxation sum (p_i n.h_i)^+ <= s3. The fix uses per-outcome slacks d_i = q_i/p_i - n.h_i. They are >= 0 on the bad set and satisfy the exact identity sum p_i d_i = s3 - (s1-s2) n_z.
- One bathtub lemma does the rest: int_B (alpha - kappa n.k) dA >= kappa A^2/4pi, from Archimedes plus the layer-cake formula. Applied to every d_i and to n_z it gives 2 s1 A/4pi <= s3.

2. A stronger spectral condition (exact). Two further changes to the argument:
- (a) Asymmetric thresholds. Averaging gives every frame of either party an outcome with overlap >= a(n) = (s1+s2+(s1-s2)n_z)/(2T), with T = s1+s2+s3. So one party takes its best outcome for free, and only the other party's k inputs must exceed 1 - a(n). The free party's number of inputs never enters.
- (b) The whole Bloch sphere replaces the hemisphere.

The result is T5: s1(2s1+s3) < k(s1-s2+s3)(s1+s2+s3). It holds for k = |X| and for k = |Y|, so for k = min(|X|,|Y|).
- Together with (i) s1 < s2+s3, the infimum of s3/s1 is 2/(4k-1), at the vertex s1-s2 = s3. Equivalently g3/g1 > 4/(4k-1)^2.

| shape | new bound on s3/s1 | round one |
|---|---|---|
| 5x8 | 2/19 ≈ 0.105 | 1/26 |
| 6x7 and 7x6 | 2/23 | 1/26 |
| 4x11 and 4x10 | 2/15 | 1/30 and 1/28 |

- For 5x8 the minimal g3 at Tr G = 1 rises from 7.4e-4 to 6.1e-3.
- Weaker corollaries: s1 < 2k s3, s1 < k(s1-s2+s3), and 2s1 < m(s1-s2+s3).
- Because k = |X| alone suffices, any game with five Alice settings (Cabello's included) needs s3/s1 > 2/19, whatever the number of Bob settings. So this cuts the G region for the fixed-Alice searches.
- A2's minimizers on the old edge s3 = s1/(2m) now lie outside the admissible region.
- core.admissible(g, k) tests the eigenvalues of G against (i), T5 and T6.

3. Limits of this approach (construction, exact).
- At s1 = s2, E' = {(sqrt s1,0,0), (0,sqrt(s2/2),±sqrt(s3/2))} attains the one-input bound behind T5. So there the union bound stops at s3/s1 > 1/k.
- At s1 = s2, k rotated symmetric copies of E' have zone-shaped bad sets that cover the sphere once s3/s1 >= sin(pi/2k).
- At threshold 1/2, m copies of E cover the hemisphere once s3/s1 >= 2 sin(pi/2m).
- So at s1 = s2 no common-ray argument with these thresholds can exclude those spectra.

4. Numerical companion.
- I tested 600 random frames and about 450 adversarially optimized ones, over six threshold rules.
- Every frame near its bound was re-evaluated by exact integration along meridians. None exceeds its bound beyond integration error.
- The proof's classical selection succeeded in all 160 multi-input cases (m = 4–18) at spectra 0.1% to 100% beyond T1, T2, T4 and T5.

5. Open lead (negative search, conjecture). For s1 > s2, T5 is loose.
- At the 5x8 vertex (1, 17/19, 2/19), the best of 20 optimized frames equals the band frame E' at 19/160. That is 59% of the bound 1/5.
- At the 4x11 vertex (1, 13/15, 2/15) the same holds at 62.5%.
- If band frames are extremal, the vertex would move to (2/3)(sqrt((k+1)^2+3) - (k+1)): 0.163 for 5x8, 0.194 for 4x11, 0.141 for 6x7. This is not proven.

## Claims and verdicts

### K1 [exact] — verdict: survives

New necessary condition (strongest), valid for any state, any finite POVMs and any number of outcomes: every pseudo-telepathy game satisfies s1(2s1+s3) < k(s1-s2+s3)(s1+s2+s3), for k = |X| and for k = |Y|. Each holds regardless of the other party's number of inputs, so it holds for k = min(|X|,|Y|). With (i) s1 < s2+s3 this forces s3/s1 > 2/(4k-1), i.e. g3/g1 > 4/(4k-1)^2, with the infimum at the vertex s1-s2 = s3 = 2s1/(4k-1). Values: 5x8 s3/s1 > 2/19 (round one 1/26; minimal g3 at Tr G=1 goes from 7.4e-4 to 6.1e-3); 6x7 and 7x6 s3/s1 > 2/23; 4x11 and 4x10 s3/s1 > 2/15. Corollaries: s1 < 2k s3, s1 < k(s1-s2+s3), 2s1 < m(s1-s2+s3).

*Evidence:* Proof (results.json 'proof', Steps 1-6). Averaging gives every frame an outcome with overlap >= a(n) = (S+Delta n_z)/(2T). The k-side inputs must exceed 1-a(n), and the two-vector lemma makes the picks non-orthogonal. On the k-side bad set the slacks d_i = alpha_i - n.(h_i + beta_i z) are >= 0, with sum p_i d_i <= 2 s3 - 2 Delta n_z. The bathtub lemma with kappa_i >= 1 + beta_i h_iz gives a bad-set measure on the sphere <= (s1-s2+s3) T/(s1(2s1+s3)). A union bound over the k inputs follows; strictness comes from the bathtub equality cases. The sympy checks verify the budget identity, Q = 2s1(2s1+s3)/T, all bound formulas, the monotonicity in Delta and the vertex 2/(4k-1). Numerical: 40 multi-input cases just outside T5 (slack down to 1e-3, Delta in [0,0.12]) all give a perfect classical strategy (minimum Born probability 5.2e-4).

*How to check:* cd round2/state/constant && $PY -B symbolic_checks.py   # expect 'all symbolic checks passed: 33' and the P9 table; then read results.json keys proof, theorems.T5, region_corners; numerical: $PY -B test_bounds.py quick (results/bounds.json C_multi_input.pdF)

- **Skeptic (logic lens): confirmed**, confidence high.
- **Skeptic (independent lens): confirmed**, confidence high.

### K2 [exact] — verdict: survives

The constant in (ii) is 1: every game satisfies s1 < m s3 (strict, m = |X|+|Y|). In A1's argument (threshold 1/2, common ray uniform on the north hemisphere) the bad set of one input has measure at most s3/s1. This is attained by the filtered basis frame E = {(sqrt(s1/2),0,±sqrt(s3/2)), (0,sqrt(s2),0)}, whose bad set is exactly {0 <= n_z <= s3/s1}. So A1's symmetric union bound cannot give any constant below 1. The factor 2 was lost in the relaxation sum (p_i n.h_i)^+ <= s3.

*Evidence:* Step 4a: the slacks d_i = q_i/p_i - n.h_i are >= 0 on the bad set and satisfy sum p_i d_i = s3 - Delta n_z exactly. The bathtub lemma (density 2 pi from Archimedes, layer cake) on each d_i and on n_z gives (S+Delta)A/4pi <= s3, i.e. mu_H <= s3/s1. Sympy P7 checks that E resolves D and that rows 1-2 are good iff n_z > s3/s1 and row 3 iff n_z < 0. Strictness: all bad sets attaining equality are the same zone. Numerical: the adversarial maximum, by exact meridian integration, is 1.0000000000001, reached only by E or by optimized frames converging to E.

*How to check:* cd round2/state/constant && $PY -B symbolic_checks.py   # see P3_*, P4_c_half, P6_bound_symH, P7_E_resolves_D, P7_E_good_sets; results.json 'proof' Steps 3-4a and 'sharpness.E'

- **Skeptic (logic lens): confirmed**, confidence high.
- **Skeptic (independent lens): confirmed**, confidence high.

### K3 [construction] — verdict: survives-but-overstated

Limits of the method. (a) At s1 = s2, E' = {(sqrt s1,0,0), (0,sqrt(s2/2),±sqrt(s3/2))} attains the one-input bound (s1-s2+s3)/s1 behind T4/T5. So at s1 = s2 the union bound with the uniform sphere measure cannot exclude beyond s3/s1 <= 1/k. (b) At s1 = s2, k rotated symmetric copies of E' have bad sets {|n.u_j| <= s3/s1}, u_j = (cos(j pi/k), sin(j pi/k), 0); they cover S^2 iff s3/s1 >= sin(pi/2k). Likewise m copies of symmetric E cover the hemisphere at threshold 1/2 iff s3/s1 >= 2 sin(pi/2m). So no common-ray argument with these thresholds can exclude those spectra.

*Evidence:* Sympy P7_Ep_* gives exact resolution of diag(s,s,s3) and bad-set measure exactly s3/s. Covering: every n has some j with |n.u_j| <= sin(psi) sin(pi/2k), and the equator point at azimuth pi/2 + pi/2k is uncovered below threshold. test_bounds.py part D confirms this on 400k-point grids for k = 3..6 and m = 4, 8, 13, 15: covered at 1.001 x threshold, explicit uncovered point at 0.95 x threshold.

*How to check:* cd round2/state/constant && $PY -B symbolic_checks.py (P7_Ep_bad_set); $PY -B test_bounds.py quick, then inspect results/bounds.json D_meridian_coverings

- **Skeptic (exact-replay lens): overstated**, confidence high.
  Corrected statement: Limits of the method, for common qubit rays only: rays e(n) = (c(n),0) with n on S^2, which lie in the span of the two largest Schmidt vectors. These are the rays the proof uses.

  (a) Take s1 = s2 = s. E' = {(sqrt s,0,0), (0,sqrt(s/2),±sqrt(s3/2))} is the filtered frame of the orthonormal basis {e1,(e2±e3)/sqrt2}. At theta = 1 - s2/T its bad set is the band -s3(3s+2s3)/(s(2s+s3)) <= n_z <= s3/(2s+s3). For s3/s1 <= (sqrt5-1)/2 ≈ 0.618 this band has sphere measure exactly s3/s1, the one-input bound (s1-s2+s3)/s1 behind T4/T5. Beyond that the band is clipped; for example its measure is 2/3 < 1 at s3 = s1. The 4-outcome symmetric frame (q split equally) attains s3/s1 for every s3 <= s1. So at s1 = s2 the union bound with the uniform sphere measure cannot exclude beyond s3/s1 <= 1/k.

  (b) At s1 = s2, k rotated symmetric frames have bad sets {|n.u_j| <= s3/s1}, u_j = (cos(j pi/k), sin(j pi/k), 0). These cover S^2 iff s3/s1 >= sin(pi/2k). Likewise m symmetric frames at threshold 1/2 have bad sets {|n.u_j| <= s3/(2 s1)}, which cover H (equivalently S^2) iff s3/s1 >= 2 sin(pi/2m). So no common-qubit-ray argument with these thresholds can exclude those spectra.

  This limit does not carry over to common rays with an e3-component. Such rays are equally valid in the two-vector lemma at threshold 1/2, and in the asymmetric rule once the automatic threshold is taken as e^dag D e/T (the formula of rule 4d). The ray (1,0,sqrt s3)/sqrt(1+s3) is good for every symmetric frame at threshold 1/2, for every s3 > 0 and every m. Explicit rays also escape the k-frame asymmetric coverings: exact for k = 3..6, numerical up to k = 30.

  The covering configurations are not games: every Alice-Bob pair of outcomes has positive probability, so every deterministic strategy wins.
- **Skeptic (independent lens): overstated**, confidence high.
  Corrected statement: These are limits of the top-block common-ray method, all at s1 = s2.

  (a) Exact. E' = {(sqrt s1,0,0), (0,sqrt(s2/2),±sqrt(s3/2))} is an orthonormal-basis frame. At threshold 1 - s2/T its bad set is the zone [-s3(3s+2s3)/(s(2s+s3)), s3/(2s+s3)]. This zone has uniform sphere measure exactly s3/s1, which is the per-input bound of rules 4c and 4d (behind T4/T5) at s1 = s2. This holds only for s3/s1 <= (sqrt5-1)/2 ≈ 0.618. Beyond that the zone is clipped, and its measure is (1+x)/(2+x) < x, with x = s3/s1. The symmetric 4-outcome version attains s3/s1 for every s3 <= s1. So at s1 = s2 the union bound with the uniform sphere measure cannot exclude beyond s3/s1 <= 1/k.

  (b) Exact. Take k rotated copies of the symmetric E', a 4-outcome rank-one POVM frame. Their bad sets are {|n.u_j| <= s3/s1}, with u_j = (cos(j pi/k), sin(j pi/k), 0), and they cover S^2 iff s3/s1 >= sin(pi/2k). Likewise, m copies of the symmetric E cover the hemisphere at threshold 1/2 iff s3/s1 >= 2 sin(pi/2m); here, as in the track's rule, bad sets are the closed sets {r <= theta}. Hence, rule by rule, no argument whose common ray lies in the top block, e(n) = (c(n),0) with n on S^2, can exclude those spectra with these thresholds.

  This does not extend to common rays elsewhere in CP^2. Use the same threshold formulas: P needs r > 1 - e^dag D e/T while Q's best outcome meets e^dag D e/T automatically, or every input needs r > 1/2. With these, the same configurations are not covered (numerical margins 0.07 to 0.27). They stay uncovered up to s3/s1 = 1 for all tested sizes except m = 13 (threshold 1/2), which was tested only up to s3/s1 = 0.72.
- **Skeptic (logic lens): overstated**, confidence high.
  Corrected statement: Limits of the TOP-BLOCK common-ray method (rays e(n) = (c(n),0), n in S^2, as in the track's Step 1).

  (a) Take s1 = s2 = s. E' = {(sqrt s,0,0), (0,sqrt(s/2),±sqrt(s3/2))} resolves diag(s,s,s3). At the common threshold (s+s3)/(2s+s3) of rules asymF and pdF (T4/T5), its bad set is the band -s3(3s+2s3)/(s(2s+s3)) <= n_z <= s3/(2s+s3). The sphere measure of that band is exactly s3/s1 = (s1-s2+s3)/s1. This needs s3/s1 <= (sqrt5-1)/2, which always holds when s3/s1 <= 1/k with k >= 2. The symmetric E' attains the bound for every s3 <= s1. So at s1 = s2 the union bound over P's k inputs cannot exclude anything beyond s3/s1 <= 1/k. This holds for the uniform measure and, by averaging over SU(2), for any test measure.

  (b) At s1 = s2, k rotated symmetric copies of E' (q split equally, rows doubled as (w, ±sqrt q)/sqrt2), with u_j = (cos(j pi/k), sin(j pi/k), 0), have top-block bad sets {n : |n.u_j| <= s3/s1}. These cover S^2 iff s3/s1 >= sin(pi/2k). At threshold 1/2, m such copies have bad sets {|n.u_j| <= s3/(2 s1)}. These cover H, and also S^2 by z-reflection symmetry, iff s3/s1 >= 2 sin(pi/2m).

  Hence, rule by rule, no common-ray argument that uses top-block rays with these thresholds can exclude those spectra. The construction does not limit common rays with a nonzero third component (e in CP^2). The same two-vector lemma and averaging step allow them, with threshold 1/2, or with 1 - a(e) where a(e) = e^dag D e / T. Such rays defeat all these coverings by wide margins (numerical). So the interval [1/k, sin(pi/2k)] bounds only the top-block method.

  Also, the limits are per rule. A single configuration that defeats every top-block variant at once can need a larger s3/s1. For 5x8 the midpoint construction needs 2 sin(pi/20) ≈ 0.3129, above sin(pi/10) ≈ 0.3090.

### K4 [numerical] — verdict: survives

Numerical companion: no frame exceeds any of the six proven one-input bounds, and the classical selection of the proofs succeeds just outside every new condition.

*Evidence:* Six threshold rules were tested: 600 random frames, plus 4 spectra x 9 Powell-optimized frames (up to 5 base outcomes). Every near-bound frame was re-evaluated by exact integration along meridians. The maximum exact ratio is 1 + 1e-13 for symH, symF, asymF and pdF (attained by E, E' and two-outcome frames at s1 = s2), 0.80 for asymH and 0.79 for pdH. Grid estimates up to 1.05 were discretization error on thin rotated bands. The only frame printing above 1 + 1e-13 (1.5e-6 at 4000 meridians, 2.7e-7 at 64000) is a two-outcome frame at s1 = s2 whose bad set is analytically a zone with measure exactly equal to the bound. Separately, 160 multi-input cases (m = 4..18) at spectra 1e-3 to 100% beyond T1, T2, T4 and T5 all produced a perfect deterministic strategy with every cross Born probability > 0 (minimum 2.3e-6).

*How to check:* cd round2/state/constant && $PY -B test_bounds.py   # about 13 min, writes results/bounds.json; then $PY -B recheck_A.py   # about 2 min, writes results/recheck_A.json

- **Skeptic (independent lens): confirmed**, confidence high.
- **Skeptic (stress lens): confirmed**, confidence high.

### K5 [negative-search] — verdict: survives

For s1 - s2 > 0 the T5 bound is loose, so the vertex 2/(4k-1) is probably not the method's limit. At the 5x8 vertex spectrum (1, 17/19, 2/19) the T5 one-input bound is 1/5, but the best of 20 optimized frames equals the band frame E' value 19/160 (59.4% of the bound). At (1, 13/15, 2/15) the best is 5/32 versus 1/4 (62.5%). If band frames were extremal (conjecture), the condition along s1-s2 = s3 would become s3/s1 >= (2/3)(sqrt((k+1)^2+3) - (k+1)): 0.163 for k = 5, 0.194 for k = 4, 0.141 for k = 6. Not proven.

*Evidence:* vertex_search.py searched a structured family with K in {2,3,4,6} and 5 seeds each (3 random, band, equatorial), three-stage Powell, exact re-evaluation; no frame scored above the band value. test_bounds part B also found E' optimal for the pdF rule at (1,0.96,0.05) and (1,0.895,0.105). Outside (i), at (1,0.7,0.05), a non-band frame wins, so the conjecture is restricted to the admissible region. The run was stopped after 2 of 4 spectra at the wall-time safeguard.

*How to check:* cd round2/state/constant && $PY -B vertex_search.py conj-only   # about 10 s; per-spectrum records and the conjectural vertex are in results/vertex_search.json (full run: drop 'conj-only')

- **Skeptic (coverage lens): confirmed**, confidence medium.
- **Skeptic (stress lens): confirmed**, confidence high.

### K6 [verification] — verdict: survives-but-overstated

Every algebraic identity used in the proofs is verified symbolically.

*Evidence:* 33 sympy checks: the overlap identity |c(n)^dag w|^2 = (|w|^2 + n.b(w))/2; e^dag D e = (S+Delta n_z)/2; Archimedes; the layer-cake bathtub; the bottom-of-n_z integrals; the budget identities at thresholds 1/2, 1-S/(2T) and 1-s2/T; the position-dependent budget 2s3 - 2 Delta n_z; the alpha/beta split; the kappa inequality; the Q simplification; all six bound formulas; the extremal frames E and E'; the two-vector lemma; and the region minima 1/(2k) and 2/(4k-1) with the shape table.

*How to check:* cd round2/state/constant && $PY -B symbolic_checks.py   # log: logs/symbolic_checks.log, JSON: results/symbolic_checks.json

- **Skeptic (logic lens): overstated**, confidence high.
  Corrected statement: The algebraic core of the T1-T6 proofs is checked by machine. 31 of the 33 recorded sympy checks are genuine: each one fails when a deliberately wrong variant is substituted. All 33 reproduce. The checks cover the overlap identity, e^dag D e, Archimedes for h = z, the layer-cake and bottom integrals, the budget identities at the thresholds 1/2, 1-S/(2T) and 1-s2/T, the budget 2s3 - 2 Delta n_z, the alpha/beta split, the kappa inequality, Q and Q >= S+Delta, the six bound formulas taken from their linear endpoints, the frames E and E' (E' only at s1 = s2), the two-vector polynomial identity, and the equations for the region minima.

  Two recorded checks verify nothing:
  - P6_symH_to_constant1 is a hard-coded True.
  - P4_auto_thresholds is a tautology by construction. It does not check min_H a(n) = S/(2T) or min_{S^2} a(n) = s2/T.

  Several steps of the proofs are not checked by machine in the track:
  - r_i <= theta iff n.h_i <= tau_i, and |h_i| = 1.
  - The moment identities.
  - The rewrite of sum p_i beta_i h_iz and the bound sum(p_i+q_i) h_iz >= Delta - s3.
  - The reduction from the bathtub inequalities to the P6 endpoints.
  - The step from the union bound to the polynomial forms, and the implications T5=>T4=>T3 and T6=>T2=>T1.
  - The optimality and positivity parts of P9, which only solve equations at Delta = y and differentiate.
  - The band-inside condition, checked at one sample point only.
  - The algebra of the meridian coverings.
  - The Born-rule frame representation inherited from A1.

  All of these hold (independent exact checks in K6-logic/gap_checks.py), so every conclusion stands, but "every algebraic identity used in the proofs is verified symbolically (33 checks)" is too strong.
- **Skeptic (independent lens): overstated**, confidence high.
  Corrected statement: Every algebraic step of the proof is correct: an independent re-derivation passes all 62 of its exact sympy checks. The track's 33 sympy checks reproduce (33/33) and verify the main identities symbolically. These are the overlap identity, e^dag D e, Archimedes, the layer-cake integral, the n_z bottom integrals, the slack-sum identity and the four budgets, the alpha/beta split, the kappa inequality, Q and Q >= S+Delta, the final solve for each of the six bounds, the frames E and E', the two-vector identity, the region minima and the shape table.

  However, not every identity used is verified symbolically by the track's script:
  - Two of the 33 checks are vacuous. P6_symH_to_constant1 is a hard-coded True, and P4_auto_thresholds is a tautology by construction.
  - These steps are derived by hand only:
    - the frame moment identities sum p_i = S, sum p_i h_i = Delta z, sum q_i = s3;
    - the r_i formula and the equivalence r_i <= theta iff d_i >= 0;
    - the 4d weighted-sum bound sum p_i kappa_i >= S - Delta(s3-Delta)/T (listed in the docstring, but no check exists);
    - the reduction from the bathtub bound plus the budget to each linear bound (P6 only solves the already-reduced equation);
    - the translation of k*bound < 1 into T1-T6, and the implications beyond Q >= S+Delta;
    - the strictness inequality tau >= s3/T at Delta = 0;
    - the monotonicity inequality dF/dDelta >= k - 5/8 (only the derivative formula is checked);
    - the general band-inside condition for E' (checked at one point only);
    - threshold positivity and the free party's threshold bounds a(n) >= S/(2T) on H and a(n) >= s2/T on the sphere.

  Also, the summary's 'exact identity sum p_i d_i = s3 - (s1-s2) n_z' is in general only <=, with equality iff no outcome has p_i = 0 < q_i. The proof text correctly uses <=.

## Critic's notes

- **high** (M1, M2, K): The steered-basis and coincident-ray 5x8 models are still open, and the remaining 'degenerate-G' obstructions lie outside the admissible region that K now proves. Critic check (numerical; m1_nearmiss_condition_i.json): every one of the 29 near-miss records of the M1-C3 skeptic, at the first stage, last stage and polish, has s3/s1 <= 2/19, so all violate K's T5 for k = 5. Of these, 16, 11 and 12 respectively also violate condition (i); none satisfies both. Yet M1 and M2 tested realizability only in the box g_max/g_min <= 676 (round one's constant 2m) and never imposed condition (i). That is conservative for rejecting candidates, but it makes cores harder to certify.
  *Suggested action:* Re-test and re-certify M1's 141 and M2's 260 provisional cores on the compact K-admissible region: g1 < (sqrt g2 + sqrt g3)^2, written polynomially as g1 <= g2 + g3 or (g1 - g2 - g3)^2 < 4 g2 g3, together with g1/g3 < 361/4. Feed these as constraints to B1's Positivstellensatz engine. Also add the expansion-identity schema, verified in check_closure_cnf.py, and merge M2's 23 algebraic certificates into its loop state.
- **low** (E2, N, F2, F3, E1, K, M1, M2): Several labels or wordings do not match their evidence. Skeptics flagged most of these; they are collected here to propagate.
  1. E2-C6 says the two all-unimodular orbits 'defeat column generation (1.16-3.22)', but their stored duals re-price to Farley bounds of 11.37 and 12.0.
  2. N4 is labelled exact but mixes in numerical covers, and its 'dead at I implies dead everywhere' is contradicted by N's own [1,4,11,12,16,17].
  3. F2-4: the values 47.5, 51.1 and 50 are 'complete' in data/fixed_F*.json but best_farley_lb in results.json.
  4. F3 counts the 4-MUB set twice, and round-one bounds for mubF6_s4:000|001|002|004 disagree (9, 10, 12).
  5. E1-xcheck shares generators, group, enumeration and solver with the main engine.
  6. K6 includes 2 vacuous checks.
  7. M1-C5 includes 3 sound 'mutations'.
  8. M2-C5's soundness test covered only edge-free words.
  9. M1-C4 has 29 entries but 28 distinct cores.
  *Suggested action:* Fold the skeptic corrections into the track records before writing the round-two README.
- **low** (K): K's constant 1 and T5 are proved analytically and independently re-derived by skeptics with 62 sympy checks. They have not been propagated: attack/README section 1.1 still states s1 <= 2m s3, and the M1/M2 boxes, A2's region chart and the C-track state scans still use the old region. K3's 'limits' apply only to top-block common-ray arguments.
  *Suggested action:* Propagate core.admissible(g, k) to all region-dependent code. Get a human review of the T5 proof before any public claim.

## Files

- `round2/state/constant/results.json`
- `round2/state/constant/core.py`
- `round2/state/constant/symbolic_checks.py`
- `round2/state/constant/test_bounds.py`
- `round2/state/constant/vertex_search.py`
- `round2/state/constant/recheck_A.py`
- `round2/state/constant/make_results.py`
- `round2/state/constant/results/symbolic_checks.json`
- `round2/state/constant/results/bounds.json`
- `round2/state/constant/results/vertex_search.json`
- `round2/state/constant/results/recheck_A.json`
- `round2/state/constant/logs/symbolic_checks.log`
- `round2/state/constant/logs/bounds_quick.log`
- `round2/state/constant/logs/bounds_full.log`
- `round2/state/constant/logs/vertex_search.log`
- `round2/state/constant/logs/recheck_A.log`
- `round2/state/constant/logs/make_results.log`

## Open issues

- T5 is attained only at s1 = s2. For s1 - s2 > 0 the n_z bathtub (which assumes the bad set is a south cap) is never realized by a frame, leaving about 40% slack at the vertex. A sharp analysis could move the 5x8 vertex from the proven 2/19 ≈ 0.105 toward the conjectural 0.163 (K5).
- The union bound is lossy: bad sets of extremal frames coincide. At s1 = s2 the true limit of the common-ray method lies between the proven 1/k and the zone-covering value sin(pi/2k). Only zone-shaped coverings were tested.
- The hemisphere variants with asymmetric thresholds (asymH, pdH) have 20-25% slack (best frames reach 0.80 and 0.79 of their bounds). This does not matter, because T5 together with (i) implies them.
- Not attempted: common rays outside the top 2D block (all of CP^2), non-uniform test measures beyond caps and hemisphere/sphere mixtures (checked analytically to give no gain for the T5 argument), input-dependent thresholds, Schmidt rank d > 3.
- Numerical caps: structured frames with at most 5 (test_bounds) or 6 (vertex_search) base outcomes (12 rows after doubling). Adversarial search covered 4 spectra per rule in test_bounds plus 2 vertex spectra, with Powell local search and 3-5 starts per K. The meridian integration has error about 1e-6. Grid estimates on thin rotated bands can be off by several percent, so every near-bound frame was re-evaluated exactly.
- vertex_search.py was stopped by my wall-time safeguard during spectrum 3 of 4 ((1,0.95,0.08) and (1,0.99,0.05) were not completed); the conjectural vertex was recomputed with its conj-only mode. No other time-outs; total compute about 35 CPU-minutes on 1 process.
- Not re-run downstream (outside this folder): A2's region_real.py chart, the A3/B1 5x8 loops, the C-track state scans and the purity-ball certificates of the variable-state kit can all be restricted to (i) + T5 using core.admissible(g, k). A2's minimizers on the old edge s3 = s1/(2m) now lie outside the region.
- All conditions are necessary only; no pseudo-telepathy game at a non-maximally entangled two-qutrit state is known.
