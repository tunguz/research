# Track L: Literature and prior art

Generated from the workflow output: the track agent's own report, followed by each claim with the verdicts of its skeptics, then the final critic's notes on this track. Where a skeptic marked a claim overstated or refuted, its corrected statement is quoted; the corrected statements, not the original claims, are the ones used in [../README.md](../README.md). Paths are relative to `pc1816-unrestricted-5x8/`. `$PY` is the Python virtualenv used for the run (see [../README.md](../README.md#reproducing)); `python3` is the system Python 3.9 (standard library only).

Track status: **completed**

## Report

**Bottom line (literature).** No paper or preprint found, through 2026-12-07, gives a two-qutrit perfect-strategy game with product below 45. None rules out 5x8, 6x7, 7x6, 4x10 or 4x11 either, at any state or even at Phi_3 with projective measurements.

**Records.**
- The record is still Cabello's 5x9 (arXiv:2508.07335v3, PRL 135, 190203 (2025)). Its optimality is shown only within his 14-basis KS set.
- The next best two-qutrit game is Titov's 4x12 = 48: four MUBs at Phi_3, OpenRSI issue #252, checker-accepted 2026-12-07. His claim that 12 Bob settings are optimal for those Alice bases is labelled "requires proof review" in his own files. It agrees with the project's C3 result: W = {I/3} for four MUBs, and 12 Bob settings at G = I.
- Every smaller known pseudo-telepathy game uses local dimension 4 or more: the magic square (d=4); Lalonde's 4x3 game (arXiv:2608.05378, d=6); Chen's 4x3 game (arXiv:2609.24349, d=5); Mancinska's Flagged Magic Square (arXiv:2610.06512, d=5).

**General lower bounds (literature).**
- Each party needs at least 3 inputs in any dimension (Gisin-Methot-Scarani 2007, quant-ph/0610175).
- For two qutrits the smaller party needs at least 4:
  - Zambrini Cruzeiro-Cabello (arXiv:2611.36617, Thm 1 and App. C.3) prove it for any state, POVM and dimension, provided two of the three settings have at most 3 outcomes.
  - Titov's unreviewed proof.md extends this to arbitrary POVMs when the other party's local dimension is at most 3. I re-derived its qualitative chain and checked it numerically:
    - (a) If three pure states are antidistinguishable by some POVM, the matrix [[1,-r12,-r13],[-r12,1,-r23],[-r13,-r23,1]] is PSD. Its determinant is -d, where d = r12^2 + r23^2 + r13^2 + 2 r12 r23 r13 - 1.
    - (b) Averaging over Born-weighted words gives E[d] >= 3 tr rho^2 + 2 tr rho^3 - 1 >= 2/9 when rank rho <= 3. So some word cannot be excluded.
  - This closes every 3xB and Bx3 shape, including 3x14 = 42, and gives product >= 16. The project had not recorded this.
- The basis count gives only |X|+|Y| >= 8 (Trandafir-Cabello, PRA 111, 022408, Cor. 1, using v_3 >= 24), and only for projective strategies at Phi_d.
- That 14 complete bases is the minimum for a KS set in d=3 is a conjecture (Cabello). A proof for bipartite KS sets would exclude every shape with |X|+|Y| <= 13 (5x8, 6x7, 7x6), but only for projective strategies at Phi_3.

**Comparison with round-one results.**
- *State condition (i).* The project's s1 < s2 + s3 strictly contains, in d=3, the "no pseudo-telepathy" content of two earlier results:
  - Scarani 2008 (PRA 77, 042112): the family (|00>+|11>+gamma|22>) has nonzero local content for gamma > 2. This is exactly the boundary of (i) when s2 = s3.
  - Renner et al. 2026 (arXiv:2604.26605, Sec. VI, Results 3-4 and Thm 4): in amplitudes, s1 > 2 s2 for projective measurements and s1 > 8 s2 for POVMs.
  Those sources give quantitative local-content bounds, which (i) does not claim. Condition (ii) appears in none of the sources read.
- *The W criterion.* Renner et al. Thm 2 says full nonlocality holds exactly when, for some choice of Alice's measurements, the conditional states of every Alice word are antidistinguishable. That is exactly the project's W. Their App. F (Eqs. 57 and 61-64) puts every state with lambda_min >= (22 - sqrt259)/18 ≈ 0.32814 in W for Cabello-type bases. An exact check confirms this region lies inside the variable-state kit's cap Tr G^2 <= 661/1800: the region's maximum purity is 0.333495, against 0.367222.

**Techniques relevant to the open leads.**
- *Johnston-Russo-Sikora* (Quantum 9, 1622 (2025)): a word is excludable at G exactly when the n x n Gram matrix a_i^dag G a_j of its rays has a specific SDP-checkable decomposition ("(n-1)-incoherent"). The test is an SDP that is linear in G. Two thresholds follow:
  - pairwise overlaps all below sqrt((n-2)/(2n-2)) certify points inside W (0.645 for n=7);
  - overlaps all above (n-2)/(n-1) certify points outside W (5/6 for n=7).
  These are cheap, certified ways to probe W for the 7x6 Fourier lead.
- *Bandyopadhyay-Jain-Oppenheim-Perry* (PRA 89, 022336 (2014)): the SDP duality for conclusive state exclusion, the literature analogue of the project's separators. Caves-Fuchs-Schack (2002) give the three-state criterion.
- *Lalonde's inner product games:* fixed bases at a non-maximal state are such a game, and his rational tracial-NPA certificate rules out maximally entangled strategies. His enumeration at m=3 (unitaries with entries in {-1,0,1}, integer diagonal S) found no classically infeasible game. So no two-qutrit game is known that needs a non-maximal state; a 7x6 game at non-maximal G would also be new in that sense.

**Attribution caveat.** Kernaghan's arXiv:2603.16988 v10 (2026-11-23), App. A item C11, withdraws the bipartite-cost tables of v1-v9 as non-exhaustive. That includes the v1 §7.4.1 Table 11 cited in the research prompt. Item C10 withdraws the pattern |S_A|+|S_B| >= |B|. The project's own exact Eisenstein replays do not depend on Kernaghan.

**Labels.** Everything above is 'literature'. The two scripts in the folder are small sanity and consistency checks: one numerical, one exact sympy.

## Claims and verdicts

### L1 [literature] — verdict: survives-but-overstated

No construction in the literature (as of 2026-12-07) gives a two-qutrit perfect-strategy nonlocal game with question product below 45, and no paper or preprint excludes 5x8, 6x7, 7x6, 4x10 or 4x11, at any state or even at Phi_3. The record is Cabello's 5x9 (arXiv:2508.07335v3, PRL 135, 190203). The next best is Titov's 4x12 = 48 (OpenRSI physics-commons issue #252; checker 'improves_record false'). Smaller known games all use local dimension >= 4: magic square d=4; Lalonde arXiv:2608.05378 Thm 1.1 (4x3, d=6); Chen arXiv:2609.24349 (4x3, d=5); Mancinska arXiv:2610.06512 (d=5).

*Evidence:* Read arXiv:2508.07335v3 (record section, Table 1, Conclusions: 14-basis minimality only conjectured); arXiv:2311.17735v3 (Conj. 2, 7x9); arXiv:2410.17470v2 (Sec. IV: P-33 7x9, CK-31 8x9); arXiv:2407.21473; GitHub issue #252 and Titov's README/proof.md @71702b5bd55a; arXiv:2611.36617; Lalonde, Chen and Mancinska abstracts and Lalonde HTML. Also about 15 web searches (standard and extended) for 2024-2026 qutrit pseudo-telepathy minima, KS basis counts and question-product records. Negative-search character: limited to what the search engine returns.

*How to check:* Open https://arxiv.org/html/2508.07335v3 (section 'Qutrit-qutrit perfect strategy with minimal settings' and Conclusions), https://github.com/OpenRSI-Foundation/physics-commons/issues/252 (checker verdict: L1, score 48, improves_record false) and https://arxiv.org/html/2608.05378v1 (Thm 1.1: local dimension 6). Then read the summary in round2/literature/results.json, keys 'known_constructions_two_qutrit' and 'lower_bounds'.

- **Skeptic (sources lens): overstated**, confidence high.
  Corrected statement: No construction found in the literature (arXiv and the OpenRSI physics-commons tracker, searched through 2026-12-07) gives a two-qutrit perfect-strategy nonlocal game with question product below 45. No paper or preprint excludes 5x8, 6x7, 7x6, 4x10 or 4x11 by a result valid for all states, nor even at Phi_3 with projective measurements.

  Three kinds of partial result exist, and none is general:
  - State-specific no-go results (Scarani 2008; Renner et al. arXiv:2604.26605, Results 3-4) rule out every game, of any shape, but only at strongly unbalanced Schmidt spectra.
  - Exclusions within specific KS sets: Cabello's 14-basis set, and Kernaghan's nine sets in results/bpqs_exact_v10.jsonl.
  - Exclusions for specific Alice bases: Titov's claim that 12 Bob settings are optimal holds only for four MUBs at Phi_3, and it is unreviewed.

  The record is Cabello's 5x9 at Phi_3 (arXiv:2508.07335v3; PRL 135, 190203 (2025), DOI 10.1103/fx9d-488z). Its minimality is shown only within his 14-basis KS set.

  The next best known is Titov's 4x12 = 48 (OpenRSI physics-commons issue #252). The checker returned valid, milestone L1, score 48, improves_record false, and the issue was accepted on 2026-12-07. It is not peer-reviewed, and Bob uses twelve four-outcome POVMs.

  Known games with smaller products all use local dimension >= 4:
  - magic square: 3x3, d=4;
  - Lalonde arXiv:2608.05378 Thm 1.1: 4x3 inputs, 6 outputs, d=6;
  - Chen arXiv:2609.24349: 4x3 inputs, 5 outputs, d=5;
  - Mancinska arXiv:2610.06512 (Flagged Magic Square): 5x5, d=5.

### L2 [literature] — verdict: survives

For two qutrits, any game where one party has at most 3 inputs has a perfect classical strategy, so every 3xB and Bx3 shape (including 3x14 = 42) is closed and the product is >= 16. Two sources cover this. Zambrini Cruzeiro-Cabello, arXiv:2611.36617v1 Thm 1 and App. C.3: any state, POVMs and dimension, provided two of the three settings have <= 3 outcomes. Titov's proof.md Secs. 1-3 (unreviewed): arbitrary POVMs when the other party's local dimension is <= 3. Track L re-derived the qualitative chain of Titov's argument: antidistinguishability of three pure states forces C0 = [[1,-r12,-r13],[-r12,1,-r23],[-r13,-r23,1]] to be PSD, with det C0 = -d; Born-weighted word averaging gives E[d] >= 3 tr rho^2 + 2 tr rho^3 - 1 >= 2/9 for rank rho <= 3.

*Evidence:* arXiv:2611.36617 HTML (Theorem 1, Lemma 1, Apps. B.2, C.3, D) via WebFetch. Titov's proof.md via WebFetch. Gisin-Methot-Scarani quant-ph/0610175 for the two-input case. Local sanity script: symbolic identity det C0 = -d; 2000 random antidistinguishable triples from random 3-outcome POVMs on C^3 all have C0 PSD (worst min eigenvalue 2.0e-4) and d <= -4.3e-4; 300 random three-ensemble draws satisfy E[sum r^2] = 3 tr rho^2 and E[r12 r23 r13] >= tr rho^3, with E[d] - 2/9 >= 0.084. Log: check_three_setting_argument.log.

*How to check:* OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 $PY -B round2/literature/check_three_setting_argument.py  (expect 'ALL CHECKS PASSED'). Then read https://arxiv.org/html/2611.36617v1 (Theorem 1, App. C.3) and https://github.com/DTitovAI/physics-commons-research/blob/71702b5bd55a/pc-1816/proof.md (Secs. 1-3).

- **Skeptic (sources lens): confirmed**, confidence high.

### L3 [literature] — verdict: survives-but-overstated

Renner, Lobo, Konderak, Augusiak, Acin (arXiv:2604.26605v1) Thm 2 (Sec. III; converse App. B) says full nonlocality holds exactly when the conditional states of every Alice word are antidistinguishable. This is exactly the project's W criterion. Their App. F (Eqs. 57, 61-64; JRS Frobenius criterion) puts every state with lambda_min >= (22 - sqrt259)/18 ≈ 0.328140 in W for the five Cabello-type bases; it does not state a Bob setting count. This region lies inside the variable-state kit's cap W(Cabello) ⊆ {Tr G^2 <= 661/1800}: maximum purity in the region is 0.333495 < 0.367222, and the extreme spectrum satisfies 3x <= 4z. Their Thm 3 works in d=3 only at G = I/3 for four MUBs, consistent with the project's W = {I/3}.

*Evidence:* WebFetch of arXiv:2604.26605v1 HTML at offsets 0, 60000 and 100000 (Thm 1 = Johnston-Russo-Sikora Cor. 5.3, Thm 2, Thm 3/Eqs. 26-29, App. F Eq. 62, App. G Thm 4/Eq. 65). Exact sympy consistency script against pc1816-variable-state/PROOF.md Sec. 2 (output in consistency_renner_appF_vs_kit.log).

*How to check:* $PY -B round2/literature/consistency_renner_appF_vs_kit.py  (expect 'CONSISTENT'). Then read https://arxiv.org/html/2604.26605v1 Sec. III (Theorem 2) and Appendix F (Eqs. 57, 62).

- **Skeptic (sources lens): overstated**, confidence high.
  Corrected statement: Renner, Lobo, Konderak, Augusiak and Acín (arXiv:2604.26605v1, 29 Apr 2026, the only version) prove Theorem 2 in Sec. III, with the 'only if' direction in App. B. It says a bipartite state is fully nonlocal if and only if there exist measurements for Alice such that, for every Alice word, the set of Bob's post-measurement states is antidistinguishable. Both directions of the proof work with Alice's measurements held fixed. So for fixed Alice measurements and a pure state, the condition is exactly the project's criterion G in W. Bob may need up to (m_A)^n settings.

  App. F takes the state sum_i sqrt(lambda_i)|ii>, with Alice's five bases of Eq. (57) written in its Schmidt basis. Those bases are Cabello's five Alice bases (Ref. [16] = PRL 135, 190203), with the sign typo in Cabello's v3 basis x=3 corrected. Using Theorem 1, which is Johnston-Russo-Sikora Cor. 5.3 (||Gram||_F^2 <= 25/2 for n = 5), App. F shows that every such state with (22 - sqrt259)/18 ≈ 0.328140 <= lambda_min <= 1/3 is fully nonlocal. Here lambda are Schmidt weights, i.e. eigenvalues of G. In project terms this puts G = diag(lambda), diagonal in Alice's computational basis (basis 1), in W. It does not cover other orientations of G with the same spectrum. App. F gives no Bob setting count.

  At other orientations the Frobenius criterion fails: numerically up to 12.578 > 12.5, at 19,879 of 20,120 sampled orientations of the extreme spectrum. A numerical single-word SDP check still finds every word excludable there, with margin >= 0.162. So the orientation-free statement appears true, but this is only a numerical result, not a literature one.

  The region {lambda_min >= 0.328140}, in any orientation, lies inside the variable-state kit's necessary cap W(Cabello) ⊆ {Tr G^2 <= 661/1800}. Its maximum purity is (533 - 32 sqrt259)/54 ≈ 0.333495 < 0.367222, and every diagonal entry of such a G satisfies 3 max <= 4 min. Theorem 3 (Sec. V, Eq. 26) with n = 4 MUBs in d = 3 holds if and only if lambda_max = lambda_min = 1/3. That certifies I/3 only and is consistent with, but does not prove, the project's W = {I/3} for four MUBs.

### L4 [literature] — verdict: survives-but-overstated

The project's state condition (i), s1 < s2 + s3 for arbitrary finite POVMs, strictly contains in d=3 the 'no pseudo-telepathy' content of two earlier results. Scarani, PRA 77, 042112 (2008), arXiv:0712.2307: (|00>+|11>+gamma|22>) has nonzero local content for gamma > 2 with von Neumann measurements, which is exactly (i) with s2 = s3. Renner et al. 2026 Sec. VI: Result 3 (projective) lambda0 > 4 lambda1, i.e. s1 > 2 s2; Result 4 (POVM) lambda0 > 64 lambda1, i.e. s1 > 8 s2, with lambda1 the second-largest Schmidt weight (Thm 4, Eq. 65). Those results are quantitative local-content bounds, which (i) does not claim. Condition (ii), s1 <= 2 m s3, depends on input numbers and appears in none of the sources read (Renner's Thm 4 depends on outcome numbers).

*Evidence:* arXiv:0712.2307 abstract (gamma > 2). arXiv:2604.26605v1 Sec. VI and App. G as summarised by WebFetch; lambda1 identified as the second-largest weight from the Thm 4 statement. Containment by algebra: s1 > 8 s2 or s1 > 2 s2 implies s1 > s2 + s3 because s3 <= s2.

*How to check:* Read https://arxiv.org/abs/0712.2307 (qutrit family, gamma > 2) and https://arxiv.org/html/2604.26605v1 Sec. VI (Results 3-4, Eqs. 34-37) and App. G (Thm 4, Eq. 65). Compare with attack/README.md Sec. 1.1.

- **Skeptic (sources lens): overstated**, confidence high.
  Corrected statement: In d=3, the project's condition (i), s1 < s2 + s3 (arbitrary finite POVMs), strictly contains the 'no pseudo-telepathy' content of two earlier results, and those two results are nested.

  1. Scarani, PRA 77, 042112 (2008), arXiv:0712.2307, Sec. IV, Eqs. (13)-(15). The state is (|00>+|11>+gamma|22>)/sqrt(2+gamma^2), with von Neumann measurements (all orthonormal bases). The local part is deterministic: each party outputs the basis vector with the largest overlap with |2>. A Matlab minimization (precision about 1e-5) gives p_L^max(gamma) > 0 'for gamma ≳ 2' (Eq. 14). The abstract says 'non-zero local content is found for gamma>2'. The paper gives no analytic proof.

  2. Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1 (2026), Sec. VI. Weights lambda0 >= lambda1 >= ... with |psi> = sum sqrt(lambda_i)|ii>; Thm 4 is Eq. (33), restated as Eq. (65) in App. G.
     - Result 3 (projective): lambda0 > (d-1)^2 lambda1 gives LC >= [(sqrt(lambda0) - (d-1) sqrt(lambda1))/d]^2 (Eq. 34).
     - Result 4 (POVMs): lambda0 > (d^2-1)^2 lambda1 gives LC >= [(sqrt(lambda0) - (d^2-1) sqrt(lambda1))/d^2]^2 (Eq. 36).
     - In d=3 these read s1 > 2 s2 and s1 > 8 s2.
     - On the line s2 = s3, Result 3 is exactly Scarani's region (lambda0 > 2/3 iff gamma > 2). Renner et al. say it gives 'an analytic proof for the result by Scarani where it was shown numerically'.

  Containment. Since s3 <= s2, both regions lie inside {s1 > s2 + s3}. The containment is strict, for example s proportional to (15,10,4). On the line s2 = s3 it is strict too: (i) also excludes the endpoint gamma = 2, and for POVMs it excludes 2 <= gamma <= 8. Scarani's numerically located threshold gamma = 2 coincides with the boundary of (i) at s2 = s3. Analytically, his construction's threshold is exactly 2.

  Both sources give quantitative local-content bounds, which (i) does not claim: closed forms in Renner, a numerical curve in Scarani.

  Condition (ii), s1 <= 2 m s3, depends on input numbers and appears in neither source. Renner's Thm 4 depends on outcome numbers. Renner's only conditions involving lambda_min (Thm 3; App. F) are sufficient conditions for full nonlocality, which is the opposite direction.

### L5 [literature] — verdict: refuted

Games that need a non-maximal state for perfect play are known only in local dimension 5-6: Lalonde arXiv:2608.05378 (d=6, rational level-4 tracial-NPA infeasibility certificate, Sec. 4.2), Chen arXiv:2609.24349 (d=5), Mancinska arXiv:2610.06512 (d=5). Lalonde's Sec. 4.1 enumerated inner product games at m = 3, 4, 5 (unitaries with entries in {-1,0,1} before normalization, non-scalar integer diagonal S) and found no classically infeasible game. So no two-qutrit game is known that requires a non-maximal state; a 7x6 game at non-maximal G (open lead 1) would be new in this sense too. Lalonde's 'inner product game' (win iff <a|U_x^dag S V_y|b> != 0) is exactly the project's fixed-bases, fixed-state setting with S = diag(s).

*Evidence:* WebFetch of arXiv:2608.05378v1 HTML (Thm 1.1, Sec. 3 definition and Prop. 3.1, Sec. 4.1 search procedure, Sec. 4.2 certificate, Sec. 5 open problems); abstracts of arXiv:2609.24349 and arXiv:2610.06512.

*How to check:* Read https://arxiv.org/html/2608.05378v1 Secs. 3, 4.1 and 4.2; https://arxiv.org/abs/2609.24349; https://arxiv.org/abs/2610.06512.

- **Skeptic (sources lens): refuted**, confidence high.
  Corrected statement: As of 2026-12-07, games with a perfect quantum strategy but none using a maximally entangled state of any finite dimension are known only with local dimension 4 to 6, all in unrefereed 2026 preprints:
  - Lalonde, arXiv:2608.05378v1: G_{4,3,6,6}, d=6. Sec. 4.2 rules out maximally entangled strategies with a rational infeasibility certificate for a slightly strengthened level 4 of the tracial NPA hierarchy, formalized in Lean.
  - Chen, arXiv:2609.24349v1: G_{4,3,5,5}, d=5, robust self-test.
  - Mancinska, arXiv:2610.06512v1: the Flagged Magic Square (d=5). Her Sec. 1.1 also gives a flagged CK-31 game of local dimension 4, with Schmidt coefficients proportional to (2,5,5,5). Her Open question 3 says Schmidt rank four is possible and rank three is open, and her flagging construction cannot reach local dimension three.

  So no two-qutrit game is known that requires a non-maximal state.

  Lalonde's Sec. 4.1 search adds little evidence about qutrits. It was heuristic: all real unitaries with {-1,0,1} columns were enumerated, then non-scalar integer diagonal S were searched with no stated range, and the attempt was 'unsuccessfully attempted for m in {3,4,5}'. The m=3 family has only 4 bases and contains no pseudo-telepathy game even at S = I.

  Lalonde's inner product game (win iff <a|U_x^dag S V_y|b> != 0; S any nonzero PSD matrix, diagonal WLOG) is exactly the support game of both parties measuring fixed orthonormal bases on the state proportional to sum_i s_i|ii>. That is the project's fixed-bases setting with S = diag(s), provided Bob also measures in bases rather than general POVMs.

  A 7x6 game at non-maximal G would be new in this sense only with a proof that no maximally entangled strategy of any dimension wins it perfectly. Such a proof would also answer Mancinska's Open question 3.
  Reasoning: **Concrete error: a local-dimension-4 example is missed.** The claim says such games are known "only in local dimension 5-6" and lists the Mancinska paper as d=5. The track read only that paper's abstract. Its HTML says more:
  - Sec. 1.1 flags "the rigid game associated with the Kochen-Specker set CK-31 [TC25]" (vectors v0=(2,-1,0)/sqrt5, v1=(0,2,1)/sqrt5, w0=(1,0,2)/sqrt5, w1=(1,0,-2)/sqrt5, c=2/5).
  - It states: "The flagged game therefore self-tests a non-maximally entangled state of local dimension four", with coefficients proportional to (2,5,5,5).
  - Open question 3 says "Schmidt rank four is possible" and leaves rank three open.
  - The paper also says its construction cannot give local dimension three, because no pseudo-telepathy exists in local dimension two (BMT05).

  This statement appeared in two separate reads of the HTML and independently in a search-engine summary. My exact check confirms the quoted vectors give <v_x|w_y> = (2/5)(-1)^{xy} and coefficients proportional to (2,5,5,5) in local dimension 4. Caveats: the example is a worked example in the Introduction, derived from Thms 16-17 (App. C) plus the CK-31 rigidity result of Trandafir-Cabello, PRA 111, 052204. I did not verify that proof. It is a preprint claim, like the other two.

  **The bottom line survives.** "No two-qutrit game is known that requires a non-maximal state" holds, and Mancinska's Open question 3 supports it more directly than the track's argument does. Chen makes no minimality claim. About 5 web searches found no rank-3 example through 2026-12-07, and arXiv:2611.36617 mentions none.

  **Details that check out:**
  - All three papers exist, with the stated authors and v1 dates (5 Aug, 21 Sep and 5 Oct 2026).
  - Lalonde Thm 1.1: 4x3 inputs, 6 outputs, local dimension 6, state (1,1,2,2,2,2)/sqrt18.
  - Lalonde Sec. 3: Eq. (1) is the win condition quoted. S is any nonzero PSD matrix, diagonal without loss of generality. Prop. 3.1 gives the perfect strategy by basis measurements at (S x I)|Omega>.
  - Lalonde Sec. 4.2: "a slightly strengthened version of the n=4 level", a "rational certificate of infeasibility" (5.6 MB), and a Lean formalization.
  - Chen: G_{4,3,5,5}, d=5, Cor. 2.5 (no maximally entangled perfect strategy in any finite dimension).
  - Mancinska: the Flagged Magic Square is d=5 with coefficients proportional to (1, sqrt2, sqrt2, sqrt2, sqrt2).

  **Overstatements:**
  - **Lalonde's Sec. 4.1 search.** The paper calls it "a heuristic procedure". Only the unitaries were enumerated; the range of S is not stated; the text says "unsuccessfully attempted for m in {3,4,5}". My exhaustive exact replay of his family finds:
    - m=3: only 4 bases, and no pseudo-telepathy game even at S = I. So the m=3 failure says almost nothing about two-qutrit games.
    - m=4: every non-scalar S gives a classically feasible game.
    - m=5: every positive-definite non-scalar S is feasible. But singular S = diag(0,1,1,1,1) gives a classically infeasible game, won by a rank-4 maximally entangled state. So "found no classically infeasible game" is literally false if singular S counts as part of the family.
    - m=6, S = diag(1,1,2,2,2,2): infeasible, which matches the success Lalonde reports.
  - **"Would be new in this sense".** A 7x6 game at non-maximal G is new in this sense only with a proof that no maximally entangled strategy of any dimension wins it. Renner et al. already give two-qutrit games at non-maximal states that may also be winnable with maximal entanglement.
  - **"Exactly the project's setting".** This holds only when Bob also measures in bases; inner product games have m outcomes per party and unitary V_y.

  **Limits:** web pages read through WebFetch summaries, with key phrases checked across reads; Mancinska's App. C proof was not read in full.

### L6 [literature] — verdict: survives-but-overstated

Attribution: Kernaghan arXiv:2603.16988 v10 (2026-11-23), App. A item C11, withdraws all bipartite-strategy cost tables of v1-v9 as non-exhaustive, including v1 Sec. 7.4.1 Table 11 ('Exact' 5x9 = 45 on the 14 Eisenstein bases) cited in the research prompt. Item C10 withdraws the pattern |S_A|+|S_B| >= |B|. KS-basis route: 14 complete bases as the minimum for a KS set in d=3 is only conjectured (Cabello 2508.07335 Conclusions), and the proven basis-count bound is |X|+|Y| >= 8 (Trandafir-Cabello PRA 111, 022408, Cor. 1, with v_3 >= 24 from arXiv:2306.13319 and arXiv:2306.10427). A proven 14-basis lower bound for bipartite KS sets would exclude 5x8, 6x7 and 7x6 (|X|+|Y| = 13) only for projective strategies at Phi_3; it would not settle 4x10, 4x11, POVMs or non-maximal states.

*Evidence:* WebFetch of arXiv:2603.16988v1 Sec. 7.4.1 and of v10 at offsets 0 and 100000 (App. A, C10-C11). arXiv:2410.17470v2 Defs. 1-3, Thms 1-2, Cor. 1. arXiv:2508.07335v3 Conclusions. Searches found no proof of 14-basis minimality; Pavicic comments arXiv:2502.13787 and arXiv:2512.10483 dispute definitions and priority only.

*How to check:* Read https://arxiv.org/html/2603.16988v10 Appendix A (items C10, C11) against https://arxiv.org/html/2603.16988v1 Sec. 7.4.1 (Table 11), then https://arxiv.org/html/2410.17470v2 Sec. II.2 (Corollary 1).

- **Skeptic (sources lens): overstated**, confidence high.
  Corrected statement: Attribution. Kernaghan, arXiv:2603.16988 v10 (23 Nov 2026), App. A 'Corrections to versions 1-9', group 'Withdrawn as wrong'. The arXiv comment calls this release 'Version 11' (code tag v11.1), while the body says 'version 10'.
  - Item C11 withdraws the paper's tables of bipartite-strategy costs and of Cabello-Severini-Winter quantities. It gives the reason that the bipartite costs 'came from a search that was not exhaustive' and says v10 'makes no claim about either'.
  - C11 names no table, section or row. By content it covers v1 Sec. 7.4.1 Table 11, whose Eisenstein row reads 33 rays, 14 bases, 5x9 = 45, 'Exact; verified'. The research prompt cites this as 'Sec. 7.4, Table 11'.
  - Two caveats on that row. First, v1 states that it came from exhaustive search (all islands with |B| <= 16). Second, C11 points to recomputed values in the repository, and results/bpqs_exact_v10.jsonl at tag v11.1 lists eisenstein33 as 5x9 = 45, status EXACT ('every (p,q), p<=q, with smaller product refuted', dated 2026-11-22). So the paper withdrew the table, but Kernaghan still asserts the 45 value for the 14 bases, now only in his repository.
  - Item C10 withdraws the pattern '|S_A|+|S_B| >= |B| in every case', which the Q(sqrt-7) row violated (repository: heegner7-43 has 9+12 = 21 < 23 bases). It also withdraws the claim that CK-31 scenarios are cheaper from the Eisenstein set.

  KS-basis route.
  - Cabello (arXiv:2508.07335v3, PRL 135, 190203) calls 14 bases a record, not a proven minimum. His Conclusions say we 'may' already be 'at the true natural limit' and that he is 'actively working to prove this conjecture'.
  - The proven basis-count bound is |X|+|Y| >= v_3/3 = 24/3 = 8 (Trandafir-Cabello, PRA 111, 022408, Sec. II.2, Cor. 1). The bound v_3 >= 24 comes from arXiv:2306.13319 and arXiv:2306.10427.
  - A proven 14-basis lower bound for bipartite KS sets would exclude 5x8, 6x7 and 7x6 (|X|+|Y| = 13), for projective strategies at Phi_3. It would not settle 4x10, 4x11 or POVM strategies.
  - It would also not settle non-maximal states. Cabello's PRL 134 Thm 1 and Trandafir-Cabello's Thm 1 are stated for any pure state, but their orthogonality step holds only at Phi_d. Restricting to Phi_3 is therefore a justified reading by the track, not the scope the sources state.
  - Pavicic (arXiv:2512.10483) also asserts 3D 'contextual' sets with 13 or 7 complete bases, which he calls 'KS in Cabello's notation'. These depend on his rule that every incomplete hyperedge must contain a 1. Under the standard complete-basis KS rule his 13-basis example can be coloured, so it does not affect this route.

## Critic's notes

- **medium** (L, all): The literature closure of min(|X|,|Y|) <= 3 (L2), which removes 3x14 = 42, rests on sources the project has not verified. For projective (<= 3-outcome) settings the source is an unrefereed 2026 preprint (Zambrini Cruzeiro-Cabello). For arbitrary POVMs it is Titov's unreviewed proof.md, whose constant was not audited. All L citations come from WebFetch summaries. L5 was refuted: L missed a local-dimension-4 flagged CK-31 game.
  *Suggested action:* Have a human check the cited theorems. Record 3xB in the T(m) table as 'closed by literature, with these caveats'. Audit Titov's quantitative step before relying on the general-POVM case.

## Files

- `round2/literature/results.json`
- `round2/literature/check_three_setting_argument.py`
- `round2/literature/check_three_setting_argument.log`
- `round2/literature/consistency_renner_appF_vs_kit.py`
- `round2/literature/consistency_renner_appF_vs_kit.log`
- `round2/literature/build_results.py`

## Open issues

- Wall time used: about 25 of 60 minutes. No cap was hit on computation; the two scripts run in seconds.
- Every source was read through WebFetch, which returns model-generated summaries of web pages. Section, theorem and equation numbers should be spot-checked by a human. Long pages were read in parts: 2604.26605 at offsets 0, 60000 and 100000; 2603.16988 v10 at 0 and 100000. The main-text wording of Renner et al. Results 3-4 was taken from the first summary.
- No file downloads. PDFs were not read: Mello's UB thesis (Renner/Acin students), the Heinosaari-Kerppo full text, and Renner-Wolf ISIT 2004 (known only from secondary citations). The HJW realisation theorem (Phys. Lett. A 183, 14 (1993)) is cited from memory, not re-fetched.
- The 3-setting closure under arbitrary POVMs (claim L2) rests on Titov's unreviewed proof.md. Track L re-derived only its qualitative chain and did not audit the quantitative constant 1/2592. Titov's four-bases.md (method behind his 12-setting optimum for four MUBs) was not read.
- Caves-Fuchs-Schack prove their three-state criterion for projective measurements only. The POVM necessity direction used in L2 rests on the determinant/dilation argument (re-derived) and on the necessary condition of Johnston-Russo-Sikora.
- The identification of Renner et al. App. F Eq. (57) bases with Cabello's five comes from the PC-1816 research prompt. The WebFetch summary could not confirm it independently.
- Kernaghan's recomputed v10 values (results/bpqs_exact_v10.jsonl in his repository) were not inspected.
- Search coverage: about 15 web searches; preprints from late 2026 may be missed. A newer result with product below 45, or a lower bound for 4x10/4x11/5x8/6x7/7x6, could exist and should be re-searched before any public claim.
- Suggested follow-ups for other tracks: (1) record the literature closure of every shape with min(|X|,|Y|) <= 3 (L2) in the T(m) table; (2) use the Johnston-Russo-Sikora Gram-matrix test (linear SDP in G) and its thresholds to map W for the 7-basis Fourier lead; (3) a configuration-independent purity cap for n = 4..7 via word averaging would complement state conditions (i)-(ii) but needs an n-state non-antidistinguishability inequality.
