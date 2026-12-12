# Final critic

Generated from the workflow output. The critic ran after all tracks and skeptics; it read every track's results and verdicts and ran a few spot checks of its own (files in `round2/verify/critic/`). Paths are relative to `pc1816-unrestricted-5x8/`.

## Overall

Critic report (quick checks only; one process; about 13 minutes of wall time). Files are in round2/verify/critic/: results.json (summary), issues.json, results_spotchecks.json, prov68_condi.py/.log/.json and m1_nearmiss_condition_i.json.

No round-two track found or came close to a game with product below 45, and no contradiction between tracks changes any verdict. Round one's leads are mostly closed, but the labels are uneven:
- (a) Seven-basis Fourier 7x6: excluded at every state only numerically (F1-1). It is exact only on the ball ||3rho_A-I||_F <= 1/5 (F2-1).
- (b) E57 orbit [10,11,12,14,16,19]: closed exactly at every state (E1, at least 44 settings).
- (c) The two configurations without bounds: eis21_24:Z6c_13_o6 is closed exactly at every state (Z1, at least 8). mubF6_s5:000|001|002|004|010 has an exact bound of 12 only at G = I; elsewhere it has only point samples.
- (d) Seven-basis E57: all 644 orbits are excluded exactly at G = I (E2). At non-maximal states 77 are still open: 46 alive at I with no any-state certificate, and 31 dead at I whose W is nonempty without I/3. Nothing at all was computed on W for those 31.
- (e) Z6c: 134 classes have empty W (exact) and 4 are closed at every state (exact). 23 classes rest on point samples only, 13 of them dead at I with W not containing I/3.
- (f) Steered-basis and coincident-ray 5x8: open in both models. 3xB and 4xB are settled only inside the models, and M1 and M2 use two different coincident-ray models.
- (g) State constant: settled analytically by K (s1 < m s3, plus T5, which gives s3/s1 > 2/19 for 5x8). It has not been fed into the M1/M2 numerics, which still use the 676 box.

Critic spot checks:
- Near-misses (numerical): all 29 near-miss records of the M1-C3 skeptic violate K's T5 (s3/s1 <= 2/19), and 11 to 16 of them also violate condition (i).
- Block 68 (numerical): the M1-C3 skeptic's realization violates condition (i) (s2+s3-s1 = -3.70). On the region with condition (i) and T5, 0 of 110 random starts realize the block; the best residual is 9.7e-4, at the corner where both conditions are tight. As a positive control, the same code finds realizations in 2 of 12 starts in the (ii)-only box and reproduces the skeptic's witness to 2.2e-16.
- File checks: track N marks E2's two grey-zone orbits as 'larger' (supports about 3.5e-5), although the E2 skeptic's dual bounds are at most 5.1e-7. F1 records a 7-clique at I/3, while Z5 claims the exact bound there is only 5.

Results that held up as exact:
- Empty-W certificates: N1 (4,870), F3-C2 (69), Z3 (134).
- Any-state bounds: E1, E2-C2 (97 orbits), Z1/Z2, F2-1 to F2-3.
- Bounds at G = I: E2-C1, F3-C1.
- Analytic proofs: K1/K2.
- Inside the steered models: M1-C1/C6, M2-C1/C4.

Limits shared by all tracks:
- Only library families were searched.
- Alice's measurements are always rank-one projective.
- The steered-basis model has no special-line Bob vectors (Cabello's mechanism).

So this data does not point to an impossibility proof for the general problem. The most useful next steps:
1. Make F1-1 exact (the skeptic's float certificates already exist).
2. Get bounds valid over all of W for the open any-state lists.
3. Prove W = {I/3} exactly using E1's construction.
4. Re-certify the steered-model 5x8 cores on the admissible region given by condition (i) and K's T5.

## Issues

### 1. high — F1, F2

Round one's top lead, the seven-basis Fourier configuration (7x6), is excluded at every state only numerically. F1-1 (survives, numerical) is a uniform 4-orbit weighting over W_A. The only exact result is F2-1, on the ball ||3rho_A - I||_F <= 1/5; the shell 0.2 < ||3G-I||_F <= ~0.4 has no exact certificate, and every F2 any-state run stopped below 6. The pieces for an exact proof largely exist. The F1-1 stress skeptic float-verified dual separating certificates for all 5098 recorded pruning decisions (worst repaired s = -9.08e-5). But the F1-1 independent skeptic finds generator cones within 9.8e-6 of W_A (4 sets below 1e-5), and its coverage DFS is complete at oracle margin 1e-4 but leaves 20 gaps at 1e-3. So the margins are thin and the rounding needs care.

*Suggested action:* Round the 7/6-threshold certificates (1275 + 1356 decisions; 871 maximal sets in 854 orbits) to exact Q(omega) separators of the form H in cone(E)*, -H - delta I in the sum of K(w)* over the 108 W_A words. This is the same form Z, E2 and F2 already verify exactly. Check them with a standard-library verifier that reuses F2's exact-arithmetic routines (verify_ball.py) and F1's verify_uniform.py tree replay. That would exclude Fourier 7x6 exactly at every state.

### 2. high — E2, N

Coverage gap in the remaining seven-basis E57 orbits. All 644 are excluded exactly at G = I (E2-C1), but 77 are open for 7x6 at non-maximal states. 46 are alive at I with W larger than {I/3} and no any-state certificate (round2/e57/seven/results.json, key alive_W_larger_without_anystate_exclusion). The other 31 are dead at I but have W nonempty without I/3 (round2/anystate/results/classify_e57_seven*.jsonl). N6 says these 31 were 'not analysed further', and E2 defers them to N, so nothing at all was computed on their W. They are exactly the configurations where a game could exist only at a non-maximal state.

*Suggested action:* Run N's robust_cg.py over the outer approximation W'' (target > 6), and E2's clique_anystate*.py or Z's wgraph.py for W-persistent cliques, on these 77 orbits, starting with the 31 whose W excludes I/3.

### 3. high — F3, Z

Any-state coverage of the Fourier phase-copy and Z6c families rests on point samples only.
- F3: 23 larger-W orbits besides Cabello's (2 five-basis, 8 six-basis, 13 seven-basis). These include mubF6_s5:000|001|002|004|010, one of round one's two configurations without bounds; it now has an exact bound of 12 only at G = I, with a sampled minimum of 10 elsewhere. F3 sampled 4 directions per orbit and nothing below t = 0.1.
- Z: 23 classes with nonempty W, 13 of them dead at I with W not containing I/3. Z5's sample coverage is thinner than stated: 873 distinct points rather than 1,008, 1 to 34 per class rather than 29 to 35, and 47 distinct points exactly outside W, where the bound is vacuous.
Covers can drop on lower-dimensional strata (as at I/3), so samples cannot exclude isolated low points.

*Suggested action:* Apply the same region-valid tools (N's robust CG on W''; Z/E2 W-persistent cliques with single-word duals) to the 23 F3 orbits, mubF6_s5:000|001|002|004|010 first (target > 7), and to the 23 Z6c classes, the 13 that are dead at I first.

### 4. high — M1, M2, K

The steered-basis and coincident-ray 5x8 models are still open, and the remaining 'degenerate-G' obstructions lie outside the admissible region that K now proves. Critic check (numerical; m1_nearmiss_condition_i.json): every one of the 29 near-miss records of the M1-C3 skeptic, at the first stage, last stage and polish, has s3/s1 <= 2/19, so all violate K's T5 for k = 5. Of these, 16, 11 and 12 respectively also violate condition (i); none satisfies both. Yet M1 and M2 tested realizability only in the box g_max/g_min <= 676 (round one's constant 2m) and never imposed condition (i). That is conservative for rejecting candidates, but it makes cores harder to certify.

*Suggested action:* Re-test and re-certify M1's 141 and M2's 260 provisional cores on the compact K-admissible region: g1 < (sqrt g2 + sqrt g3)^2, written polynomially as g1 <= g2 + g3 or (g1 - g2 - g3)^2 < 4 g2 g3, together with g1/g3 < 361/4. Feed these as constraints to B1's Positivstellensatz engine. Also add the expansion-identity schema, verified in check_closure_cnf.py, and merge M2's 23 algebraic certificates into its loop state.

### 5. medium — M1 (C3 skeptic)

The M1-C3 correction calls provisional block 68 'numerically realizable inside the admissible region', but it used only the (ii) box. Its witness G = diag(20, 0.3055, 0.05) violates condition (i) (s2 + s3 - s1 = -3.70) and T5. Critic re-test (numerical; prov68_condi.json): on the region with condition (i) and T5 (k = 5), 0 of 110 random starts realize the block. The best residual is 9.7e-4, at the corner where both conditions are tight. In the (ii)-only box the same code realizes it in 2 of 12 starts, and it reproduces the skeptic's witness to 2.2e-16. Separately, the skeptic's own explore68 run (unblocking 68 gives 4 unrealizable candidates, then UNSAT) had already closed the hole numerically.

*Suggested action:* Restate the C3 correction: block 68 is realizable only outside condition (i) and T5, so it is a valid block on the admissible region (numerical). Certify it exactly on that region.

### 6. medium — Z, F1, F2

Contradiction at I/3 for the Fourier class (eis3_0:Z6c_01_o6 = mubF6_s6:000|...|005). Z5 says the exact bound there is only 5 and that round one's 7 is merely numerical. But round2/fourier/landscape/point_clique.json records a 7-word clique at I/3, words [4,24,36,396,737,1081,1379], with a complete clique search over 228 candidates; this is numerical and the F1-2 skeptics accept it. And F2-1's exact ball theorem (radius 1/5 around I/3) already gives at least 7 exactly at I/3.

*Suggested action:* Amend Z5 to say the bound at I/3 is at least 7 (exact, via F2-1). Optionally certify F1's 7-clique with Z's separator code at a larger entry bound, to measure how weak Z's exact clique search is.

### 7. medium — F2, F1

F2's statements 'the uniform bound holds only near I/3' and 'the union relaxation is intrinsically weak on large pieces' contradict F1-1: a union-family bound of 7 over all of W_A, numerically float-certified by its stress skeptic. F2's figures of 4.6 to 5.9 are Farley bounds from stopped runs, and the F2-6 skeptic says they are not evidence against uniform weightings. The two regions differ (W_A uses 108 word cones; F2's W' is the coarser 552-cut polytope), and nobody tested F1's weights on W'.

*Suggested action:* Retract the two statements. Run F1's orbital B&B with F1's four-orbit weights over F2's exact W' (or its 5111-facet polytope). If the bound holds there, F2's exact cut library directly supplies the outer region for the exact certificate in the first issue.

### 8. medium — F3, N, E2, Z, E1

Every 'W = {I/3}' classification is numerical: F3's 6 orbits (really 5 configurations, since the 4-MUB set is counted twice), N's 16, E2's 10 (plus 2 grey-zone orbits), and Z's 4-MUB class. The tracks say the dual is too degenerate to round. E1 nevertheless proved W = {I/3} exactly for its orbit, with tight traceless single-word duals that are PSD on the word's planes, sum to zero with positive weights and span the traceless space.

*Suggested action:* Apply E1's construction (make_cert_W) to the 4-MUB set first. That would make the 4x11 exclusion for four MUBs exact at every state, the configuration of Titov's 4x12. Then do the other W = {I/3} configurations; this upgrades their any-state verdicts from numerical to 'exact at G = I plus exact W'.

### 9. medium — M1, M2

There are two different coincident-ray steered-basis models. M1's coincident_model.py drops rules 1 and 3 and adds a C4 rule. M2's cmodel.py has c-variables, rules Q1-Q5, class-level crediting and T3 anchors inside one setting. M1 claims 4xB for any B; M2 claims B <= 11. Neither model is shown to contain the other, and no cross-encoding test was run. Both proofs also rest on lex-leader symmetry breaking with computationally checked premises and on custom RUP checkers (drat-trim is unavailable). No symmetry-free run finished.

*Suggested action:* Cross-test the two encodings on random assignments, as M2 did against graph_sat.py, and state each 4xB result for its own model. Re-check the DRAT proofs with drat-trim when it becomes available.

### 10. medium — M1

Label versus evidence in M1-C2: the exact part is only 'the closure CNF is SAT for 5x3, 5x8, 6x7 and 7x6'. The inference that 'every remaining obstruction is algebraic' is unsupported: a skeptic refuted witness 1 of sat_witness_P5B8_d.json with a pure zero-pattern argument based on the expansion identity. M1's own option 'expand' in closure_enc.py is the relevant tool, but its clauses are not accepted by check_closure_cnf.py.

*Suggested action:* Add a checked expansion schema and re-run the closure on the witness covers and on the 5x8 loop.

### 11. medium — L, all

The literature closure of min(|X|,|Y|) <= 3 (L2), which removes 3x14 = 42, rests on sources the project has not verified. For projective (<= 3-outcome) settings the source is an unrefereed 2026 preprint (Zambrini Cruzeiro-Cabello). For arbitrary POVMs it is Titov's unreviewed proof.md, whose constant was not audited. All L citations come from WebFetch summaries. L5 was refuted: L missed a local-dimension-4 flagged CK-31 game.

*Suggested action:* Have a human check the cited theorems. Record 3xB in the T(m) table as 'closed by literature, with these caveats'. Audit Titov's quantitative step before relying on the general-POVM case.

### 12. medium — all fixed-Alice tracks; M1, M2

Scope gap for any impossibility proof. Every fixed-Alice result assumes rank-one projective Alice measurements and library families (E57, real2, gauss2, u12, Fourier phase-copy, Z6c). Refining Alice's POVM elements to rank one is WLOG, but projectivity is not: rank-one Alice POVMs with more than 3 outcomes add rays and words. The steered-basis SAT models also leave out special-line Bob vectors, Cabello's own mechanism. So even a full UNSAT for 5x8 there would not reach the general question, and those models cannot find a Cabello-type game.

*Suggested action:* Extend the W/cover machinery to rank-one Alice POVMs (words = one POVM ray per setting), and extend the SAT model with special-line Bob-vector variables. Treat any 'all libraries done' statement as negative search only.

### 13. low — N, E2

N6 classifies E2's two grey-zone orbits [0,1,4,10,11,12,14] and [1,2,10,11,13,17,20] as W 'larger', with stored max supports 3.83e-5 and 3.43e-5, above N's 1e-6 threshold. The E2-C4 skeptic bounds their supports by 3.3e-7 and 5.1e-7 with dual certificates. So N's seven-basis counts (10 with W = {I/3}, 133 larger) are probably 12 and 131. The verdicts are unaffected: E2-C2 gives exact any-state exclusions for both.

*Suggested action:* Use dual support bounds for every orbit with support between 1e-6 and 1e-3, and correct the counts.

### 14. low — E1, N, E2

E1 says the full fractional cover at G = I of [10,11,12,14,16,19] is undetermined, in [43.5, 49.5]. N3 has a converged master (495 columns, all feasible at I) with value 43.5. Together the value is 43.5: the lower bound is exact (E1) and the upper bound numerical (N). E2's suggestion to settle this orbit with an 8-word clique is moot, since E1 proves at least 44 exactly at every state.

*Suggested action:* Record the combined value 43.5 and drop the stale suggestion.

### 15. low — E2, N, F2, F3, E1, K, M1, M2

Several labels or wordings do not match their evidence. Skeptics flagged most of these; they are collected here to propagate.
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

### 16. low — K

K's constant 1 and T5 are proved analytically and independently re-derived by skeptics with 62 sympy checks. They have not been propagated: attack/README section 1.1 still states s1 <= 2m s3, and the M1/M2 boxes, A2's region chart and the C-track state scans still use the old region. K3's 'limits' apply only to top-block common-ray arguments.

*Suggested action:* Propagate core.admissible(g, k) to all region-dependent code. Get a human review of the T5 proof before any public claim.

## Next steps

1. Make F1-1 exact: round the F1-1 stress skeptic's float dual certificates at the 7/6 threshold (2631 decisions, 854 orbits) into exact Q(omega) separators against the 108 W_A word cones, and check them with a standard-library verifier. This closes Fourier 7x6 exactly at every state.
2. Get bounds valid over all of W (N's robust CG on W''; Z/E2 W-persistent cliques with single-word duals) for the open any-state lists. In order: the 31 E57 seven-basis orbits and 13 Z6c classes whose W excludes I/3; then mubF6_s5:000|001|002|004|010; then the other 22 F3 larger-W orbits, the 46 E57 seven-basis orbits and the 10 remaining Z6c classes.
3. Prove W = {I/3} exactly with E1's traceless single-word duals: the 4-MUB set first (excludes 4x11 for four MUBs at every state), then the W = {I/3} configurations of F3, N, E2 and Z.
4. Steered-basis 5x8: re-test and re-certify M1's 141 and M2's 260 provisional cores on the K-admissible region (condition (i) + T5, g1/g3 < 361/4). Critic check: all 29 near-misses lie outside it, and block 68 is unrealizable on it (numerical). Add a verified expansion schema, merge M2's 23 certificates, and cross-check the M1 and M2 coincident-ray encodings.
5. Search beyond the libraries for a positive: continuous optimization over Alice unitaries (minimizing the fractional cover at I/3 or over W), seeded from Cabello's five bases and the Fourier seven; a SAT model with special-line Bob vectors; rank-one non-projective Alice POVMs.
6. Bookkeeping before the round-two README: propagate K's T5; record L2's 3xB closure with its caveats; fix the stale or overstated statements (Z5 at I/3, F2's 'union weak', E1's [43.5, 49.5], N6's counts, E2-C6, N4, the M1-C3 block-68 wording); get human review of K's proof and of L's citations.

## Author's notes (added after the write-up review)

A review of the write-up against the data found three slips in this report. [../README.md](../README.md) uses the corrected statements.
- **Issue 4 and next step 4:** "all 29 near-miss records violate K's T5" does not follow from the check that was run. That check tested s₃/s₁ ≤ 2/19, which rules out T5 only together with condition (i). Evaluated directly (k = 5), T5 holds for 9–10 of the 29 records at each stage, and those records violate (i) instead. The valid statement is that none of the 29 satisfies both (i) and T5.
- **Issue 3 and next step 2:** the 13 Z6c classes that are dead at I with nonempty W include two that track Z closes at every state (eis19_16:Z6c_15 and eis21_23:Z6c_25). Of the 23 open classes, 11 are dead at I and 12 survive at I, so "the 10 remaining Z6c classes" should read 12.
- **Overall (c):** Cabello's orbit is among F3's 24 orbits with larger W, but the variable-state kit settles it exactly at every state. So 23 Fourier phase-copy orbits remain open (22 besides mubF6_s5:000|001|002|004|010), as next step 2 says.
