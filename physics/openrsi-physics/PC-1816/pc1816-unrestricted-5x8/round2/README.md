# PC-1816 · Round two: the open leads

Round one ([`../attack`](../attack/README.md)) ended with five open leads (its §4). After a review by Astra, eleven tracks took them on:

| Track | Topic | Report |
|---|---|---|
| F1 | seven-basis Fourier configuration: cover landscape over W, 7×6 construction | [F1](reports/F1.md) |
| F2 | seven-basis Fourier configuration: a uniform bound valid at every state | [F2](reports/F2.md) |
| F3 | the rest of the Fourier phase-copy family | [F3](reports/F3.md) |
| Z | the order-6 phase-copy family Z6c | [Z](reports/Z.md) |
| E1 | the unresolved E57 six-basis orbit [10,11,12,14,16,19] | [E1](reports/E1.md) |
| E2 | seven-basis E57 configurations for 7×6; gauss2 leftovers | [E2](reports/E2.md) |
| N | round one's library exclusions, extended to every state | [N](reports/N.md) |
| M1 | the steered-basis 5×8 loop, exact | [M1](reports/M1.md) |
| M2 | the steered-basis model with coincident rays | [M2](reports/M2.md) |
| K | the state constant in condition (ii) | [K](reports/K.md) |
| L | literature and prior art | [L](reports/L.md) |

The tracks made 64 claims. Each claim then went to skeptics who were told to refute it, each with their own code and a distinct lens: logic, independent re-implementation, stress or coverage, plus a sources lens for the literature claims and an exact-replay lens for one of K3's skeptics. Most claims had two skeptics; the literature claims had one, and K3 had three. A final critic read everything and ran spot checks of its own ([critic report](reports/critic.md)). I then re-ran the tracks' exact verifiers (§10), and three reviewers checked this write-up against the data.
- One claim was refuted: a literature detail (L5, §8).
- 24 claims were broadly right but stated too strongly. Their corrected statements are the ones used below.

Labels, as in round one:
- **Exact** means a rational or combinatorial certificate checked in exact arithmetic, or a proof.
- **Numerical** means floating-point optimization, LP or SDP.
- **Negative search** means nothing was found inside the stated family.

T(m) = ⌊44/m⌋ is the largest number of Bob settings that would beat 45 with m Alice settings: T(4) = 11, T(5) = 8, T(6) = 7, T(7) = 6.

**Bottom line.** No game with question product below 45 was found, and nothing here proves that none exists. What is new:
1. **Round one's main lead is closed, numerically at every state and exactly near the maximally entangled one.** This is the seven-basis Fourier configuration (§1).
2. **Exact at every state:**
   - the E57 orbit [10,11,12,14,16,19] needs at least 44 Bob settings (§2);
   - eis21_24:Z6c_13_o6 needs at least 8, and three more Z6c classes are closed the same way (§3).
3. **Exact at the maximally entangled state:**
   - mubF6_s5:000|001|002|004|010 needs exactly 12 Bob settings, with the upper bound numerical (§3).
   - All 644 seven-basis E57 orbits are excluded for 7×6. 97 of the 143 that survive at G = I are also excluded at every state (§4).
4. **Exact, no game at any state with any number of Bob settings** (W empty):
   - 4,870 of the 4,942 library configurations that track N re-examined (§5);
   - 470 of the 644 seven-basis E57 orbits;
   - 69 Fourier phase-copy orbits;
   - 134 of the 163 Z6c classes.

   Several of round one's finite cover values were not covers: those configurations admit no game at all (§5.2).
5. **Exact within the steered-basis model:** no game with 3 or 4 Alice settings exists, for any number of Bob settings, both with distinct rays and in M1's coincident-ray model. A second coincident-ray model (M2) excludes 3×B for every B and 4×B for B ≤ 11. 5×8, 6×7 and 7×6 stay open (§6).
6. **Exact (analytic):** the constant in state condition (ii) is 1. A new condition, T5, gives s₃/s₁ > 2/19 for 5×8 (§7).
7. **Literature** (negative search through 2026-12-07): no paper or preprint found beats 45, and none excludes 5×8, 6×7, 7×6, 4×10 or 4×11. The literature does close every 3×B shape, including 3×14 = 42, with caveats (§8).
8. **Still open at non-maximally entangled states** (§9):
   - 77 seven-basis E57 orbits, 23 Z6c classes and 23 Fourier phase-copy orbits;
   - as exact statements, because they are excluded there only numerically: a thin shell of the seven-basis Fourier configuration; the five configurations with numerical W = {I/3}, the four MUBs among them (so 4×11 for them); and 68 library configurations of §5.1.

---

## 1. The seven-basis Fourier configuration ([F1](reports/F1.md), [F2](reports/F2.md))

The configuration is the standard basis plus diag(1,1,ζᵇ)F for b = 0…5, written mubF6_s6:000|001|002|003|004|005. At G = I its fractional cover is 7, so 7×6 is excluded there. W reaches marginals with eigenvalues (0.3, 0.3, 0.4), and round one could not evaluate covers at those points.

**Numerical, every state (F1-1; both skeptics confirm).**
- Put group-invariant weights on four word orbits: 31/696, 31/522, 1/72 and 19/1044, total 7.
- Then every word set that one Bob setting can exclude, at any admissible marginal, has weight at most 1. So at least 7 Bob settings are needed at every state, and 7×6 is excluded.
- The proof is an orbital branch and bound over 111 generators (11,598 nodes) on an outer region W_A ⊇ W built from 108 word cones.
- The tree replay and the weight arithmetic are exact. The pruning rests on 2,467 floating-point SDP infeasibility decisions, out of 23,088 SDPs solved.
- The stress skeptic float-verified dual certificates for every recorded decision: these 2,467, plus 1,275 and 1,356 from two runs at threshold 7/6, 5,098 in all. The independent skeptic found generator cones within 9.8·10⁻⁶ of W_A, so the margins are thin.

**Exact, near the maximally entangled state (F2-1).**
- No game with 6 or fewer Bob settings exists for any state that has a pure component whose Alice marginal satisfies ‖3ρ_A − I‖_F ≤ 1/5, equivalently Tr ρ_A² ≤ 76/225. Arbitrary Bob POVMs are allowed.
- Certificate: 61 weighted words (total weight 1,378) and 3,362 separators, combined with 430 exact single-word cuts. Every Bob setting excludes weight at most 212, and 6·212 = 1,272 < 1,378.
- The checker uses only the standard library and rebuilds the configuration from its definition. Four negative controls fail as they should.
- Ball-only certificates, which need no cuts, cover radii 3/50, 2/25 and 1/10.

**Exact geometry (F2-2).**
- 552 single-word cuts hold on W.
- The orbit of H = [[−1, ζ, 0], [ζ̄, 0, 0], [0, 0, 1]] gives G₃₃ − G₁₁ ≥ |G₁₂| and G₃₃ − G₂₂ ≥ |G₁₂|. So G₃₃ ≥ 1/3 on W, and I/3 is a boundary point of W.

**What is not exact: the shell 1/5 < ‖3G − I‖_F ≲ 0.4.**
- The shell is thin. About 0.25% of random directions from I/3 reach it inside W, and most of it has G₃₃ ≥ 0.348.
- No union-relaxation run on it converged. The stopped runs had Farley bounds of 4.6–5.9, while their restricted master stayed at 7.
- These are failures to certify in the time available, not evidence against uniform weights; F1-1's weights exist numerically. F2's statements that "the uniform bound holds only near I/3" and that "the union relaxation is intrinsically weak" are withdrawn (critic issue 7).

**Landscape (numerical).**
- At I/3 the fractional and integer covers are both 7. The cover is the trine+e₃ POVM, which excludes 1,080 of the 2,187 words, plus six bases of special lines that exclude 722 each. F2-1 makes the lower bound of 7 exact at I/3; this corrects Z5's "exact bound only 5" (critic issue 6).
- At diag(0.3, 0.3, 0.4) the fractional cover is 40. At two other far symmetric points it is 34 and 43 (complete pricing). The values 47.5, 51.1 and 50 reported at three more points are recorded only as Farley lower bounds.
- Every other point of F1's landscape that lies in W (41 points, 40 distinct) needs at least 10 settings, by cliques of size 10–56 whose pairs are numerically certified. F2's 180 random samples of W show at least 7 at every point, mostly 7–9.
- Along about 50 sampled rays, cliques of at least 10 persist down to distance 2·10⁻⁵ from I/3. This is sampled evidence that the cover number jumps from 7 to at least 10 as soon as G leaves I/3.
- On W, G₃₃ ∈ [1/3, 0.4]. At any state in W, the largest word set one Bob setting can exclude has 1,080 words.

To close this configuration exactly, round F1-1's float certificates into exact Q(ω) separators. F2, E2 and Z already verify certificates of that form (§9).

## 2. The unresolved E57 orbit ([E1](reports/E1.md)): exact at every state

Round one found no lower bound for E57 [10,11,12,14,16,19] at G = I.

**At G = I.**
- Uniform weights cannot work here. Four Alice rays from different bases form a weighted tight frame, so one POVM along Alice rays excludes 144 of the 729 words.
- E1 used the weights 4/20/24/4/1 on five word orbits, total 1,044. It certified two things exactly:
  - 7,182 word pairs cannot be excluded together;
  - 144 heavy triples cannot be excluded together.
- So every Bob setting excludes weight at most 24. The fractional cover is at least 87/2, and at least 44 settings are needed.
- Track N's converged column generation gives 43.5 numerically. The fractional cover at G = I is therefore 43.5, with the lower bound exact (critic issue 14).

**W = {I/3}, exactly.**
- Take the 18 words of one orbit. Each has a traceless H_w over Z[√−3], PSD on all six planes of the word, so Tr(H_w G) ≥ 0 wherever the word is excludable.
- These H_w sum to zero with positive weights and span the traceless space, so W ⊆ {I/3}.
- Explicit exact POVMs exclude each of the 729 words at G = I, so I/3 ∈ W.

**Conclusion.** For any shared state and arbitrary Bob POVMs, a game with these six Alice bases needs at least 44 Bob settings. Two independently written exact verifiers accept every certificate, and both reject each of 18 kinds of mutated certificate (36 runs).

With round one, all 331 six-basis E57 orbits are now excluded for 6×7 at G = I. With track N they are excluded at every state as well: 296 exactly and 35 numerically.

## 3. The configurations without bounds, and their families ([Z](reports/Z.md), [F3](reports/F3.md))

Round one left two configurations with every word excludable at G = I and no valid lower bound: eis21_24:Z6c_13_o6 (seven bases) and mubF6_s5:000|001|002|004|010 (six bases).

**The Z6c family (Z).** The 400 configurations fall into 163 classes up to monomial unitaries and complex conjugation. 94 classes are new, all with seven distinct bases (T = 6); the other 69 are equivalent to configurations round one evaluated.
- **Exact:**
  - 147 classes have a word that no Bob POVM excludes at G = I.
  - 134 have W = ∅: 67 new classes and 67 of the 69 old ones (all but the Fourier and 4-MUB classes), whose W-emptiness was only numerical in round one.
  - The certificates are exact for the class representatives. Carrying them to round one's equivalent configurations uses floating-point monomial maps.
- **Exact at every state:**
  - The target eis21_24:Z6c_13_o6 needs at least 8 Bob settings. Eight of its words are pairwise incompatible on all of W (28 certificates), so it has no 7×6 game at any state.
  - It needs at least 10 at I/3 and at 28 other exact marginals: 29 distinct points, not the 34 entries listed.
  - Three more classes are closed the same way: eis21_23:Z6c_13 (at least 9), eis21_23:Z6c_25 and eis19_16:Z6c_15 (at least 8 each).
- **Exact at I/3:**
  - 12 new classes that survive there need at least 12 settings, and eis21_23:Z6c_12 needs at least 9.
  - The 4-MUB class needs at least 12 (exact), matching round one's numerical cover of 12 and Titov's 4×12 game. Its W = {I/3} is still numerical.
- **Sample points (exact at each listed matrix).**
  - Every class with nonempty W needs at least 8 settings at each certified point, except the Fourier class at I/3.
  - Corrections by the Z5 skeptics: the 1,008 records are 873 distinct matrices, 1–34 per class. 47 of them lie exactly outside W, where the bound says nothing.
- **Open:** 23 classes with nonempty W have exact bounds only at G = I and at their sample points. 11 of them are dead at I, with W not containing I/3; the other 12 survive at I.

**The Fourier phase-copy family (F3).** These are the 99 orbits of round one's family other than F1/F2's configuration.
- **Exact at G = I:** mubF6_s5:000|001|002|004|010 needs exactly 12 Bob settings, so 6×7 is excluded there.
  - Lower bound: 30 words with weights k/18, total 12. Its 1,356 minimal heavy closed sets each have an exact separator.
  - Upper bound: 12, numerical.
  - Its W is larger than {I/3}. Away from I/3 it has only point samples, with minimum 10.
- **Exact:** W = ∅ for 69 orbits, namely 49 twelfth-root and 20 sixth-root orbits.
- **Numerical, W = {I/3}:** 6 orbits, which are 5 configurations because the 4-MUB set appears in both root orders. Their G = I bounds (12, 12, 19, ≥ 10, ≥ 9, ≥ 9) therefore hold at every state.
- **Larger W:** 24 orbits, 3 five-basis, 8 six-basis and 13 seven-basis. One is Cabello's configuration, which the variable-state kit settles exactly at every state (9 settings). The other 23 rest on point samples (numerical):
  - Every one of the 353 tested points needs more than T(m) settings.
  - States between the tested points are unchecked, and nothing closer to I/3 than t = 0.1 was sampled.
  - Correction by the C4 skeptics: W's eigenvalues reach at least 0.428, beyond the range [0.215, 0.410] of the support maximisers.

## 4. Seven-basis E57 configurations for 7×6 ([E2](reports/E2.md))

**Exact at G = I: all 644 orbits are excluded for 7×6.** That is all 170,544 seven-subsets; the orbit count was re-derived by canonical forms and by Burnside.
- 501 orbits are dead: some word cannot be excluded by any Bob POVM. Each has an exact Q(ω) Farkas certificate.
- The other 143 each contain 7 pairwise-incompatible words, with exact certificates for all 21 pairs, so they need at least 7 Bob settings.

**Exact at every state: 97 of those 143.**
- For each pair of the clique, a separator H₀ is combined with multipliers H_w ∈ K(w)* so that H₀ + Σ H_w ≺ 0. Then no admissible marginal can lie in the pair's cone.
- Together with track N's 470 W-empty orbits, 567 of the 644 are excluded at every state.

**Open at non-maximally entangled states: 77 orbits.**
- 46 survive at G = I and have W larger than {I/3}.
- 31 are dead at G = I, but their W is nonempty and misses I/3. Nothing was computed on their W.

**Numerical, at G = I only.**
- Early-stopped Farley column generation gives bounds above 6 for 110 of the 112 surviving orbits that round one never ran (minimum 409/68 ≈ 6.015).
- The other two are the all-unimodular orbits. Complete re-pricing of their stored duals, with a floating-point oracle, gives 11.37 and 12. This corrects E2-C6's "defeat column generation".

**The gauss2 leftovers (exact).** Round one's strict float test missed six gauss2 orbits at projective LP 12.5. All six are dead at G = I, with 11–16 unexcludable words each, so 5×8 is excluded for them with any number of Bob settings at the maximally entangled state:
- [1,9,23,37,39], [1,39,45,63,68];
- [3,9,17,19,23], [3,9,17,19,24];
- [3,15,35,38,62], [3,15,36,37,62].

Their status at other states was not examined.

## 5. Round one's exclusions at every state ([N](reports/N.md))

### 5.1 Results

N re-examined 4,942 configurations:
- the 331 E57 six-basis orbits;
- the 1,928 five-basis configurations round one ruled out at G = I;
- the 1,642 near-misses;
- the 1,041 sixth-basis extensions.

Each 2×2 PSD block is written as a 4-dimensional second-order cone. That makes W the feasible set of an SOCP, which solves in 0.03 s for 243 words.

**Exact: W = ∅ for 4,870 configurations.** The certificates have entries in Q(ω) or Q(i). A standard-library checker rebuilds the four libraries and accepts all of them.

| library | five bases | six bases |
|---|---|---|
| E57 | 143 / 150 | 295 / 331 |
| real2 | 2,927 / 2,928 | 510 / 513 |
| gauss2 | 475 / 475 | 123 / 124 |
| u12 | 15 / 17 | 382 / 404 |

**Numerical: the other 72.**
- 16 have W = {I/3}. Their covers at G = I are 12–24 (one has only a lower bound of 10), and 43.5 for E1's orbit.
- 56 have W neither empty nor {I/3}: 55 are small neighbourhoods of I/3, and E57 [1,4,11,12,16,17] has a W that excludes I/3 (§5.2). Robust bounds over an outer approximation of W are 9–21 for the five-basis configurations and 7.07–18 for the six-basis ones.

**Net.**
- All 3,570 five-basis inputs are excluded for 5×8 at every state. 3,560 are W-empty (exact). Three more are settled exactly by earlier work: Cabello's configuration, which appears in two libraries (variable-state kit), and the real analogue (follow-up). The other 7 are numerical.
- All 1,372 six-basis inputs are excluded for 6×7 at every state. 1,310 are W-empty (exact), E1's orbit is exact by §2, and the other 61 are numerical.
- Bonus: 470 of the 644 seven-basis E57 orbits have W = ∅ (exact).

### 5.2 Corrections to round one

- **Dead lists.** Every configuration on round one's dead-at-G = I lists is W-empty, so it is dead at every state.
  - This does not hold for every configuration dead at G = I. E57 [1,4,11,12,16,17] is dead at I, yet G₀ = diag(47/200, 153/400, 153/400) lies in its W (exact).
  - That orbit is still excluded for 6×7 at every state, numerically (robust bound 8).
- **E57 six-basis values were not covers.** 279 of the 314 orbits that round one reported with fractional bounds above 7 at G = I are W-empty, so their true cover is infinite. The finite values came from master problems seeded with unattainable singleton columns. They remain valid lower bounds, but they are not cover values.
- **Neither were the near-miss values.** The same holds for 1,637 of the 1,642 near-miss five-basis configurations, whose round-one column-generation values started at 12.5.
- **Old W-empty claims are now exact.** The main README §4 reports W empty numerically for 32 configurations plus E57 (1,2,3,4,5) and (1,2,4,10,17). All 34 now have exact certificates in N's file.
- **Counts.** N counts E2's two grey-zone orbits as having larger W. The E2 skeptic's dual bounds suggest W = {I/3} for both. So N's seven-basis split is probably 12 orbits with W = {I/3} and 131 with larger W, not 10 and 133. No verdict changes, because E2's any-state certificates cover both.

## 6. The steered-basis model ([M1](reports/M1.md), [M2](reports/M2.md))

**The model** ([`../nonmax`](../nonmax/README.md) §2–3):
- Alice settings are rank-one projective, described by their steered rays.
- Bob settings are bases of steered states (types T1/T2/T3).
- Exclusions are counted through cross-setting G-adjacency.

The model does not cover:
- Bob vectors on special lines, which is how Cabello's and Titov's games work;
- general Bob POVMs;
- orthogonality within one setting;
- extra incidences;
- Alice POVMs.

**Exact (M1): no game with 3 or 4 Alice settings, for any number of Bob settings.**
- Method: M1 writes the metric-power closure (12 clause schemas) into the SAT formula itself, so no core is ever learned.
- This holds in the original distinct-ray model and in M1's coincident-ray model. That model drops rules 1 and 3 and adds a coincidence-aware 4-cycle rule.
- Checks:
  - each DRAT proof passes `drup_check` and an independent RUP checker built on MiniSat propagation;
  - every closure clause matches a schema;
  - the lex-leader premises hold.

**Exact (M2), in a different coincident-ray model.**
- M2's model has coincidence variables, rules Q1–Q5, and generalized forms of rules 1 and 3.
- 4×B is UNSAT for every B ≤ 11, by two DRAT-checked routes, and 3×B is UNSAT for every B.
- 759 of the 1,037 archived 5×8 cores are re-certified in this model, at least 501 of them unconditionally.
- Neither coincident-ray model has been shown to contain the other (critic issue 9).

**Open: 5×8, and 6×7 and 7×6, in both models.**
- Exact: M1's closure CNF is satisfiable for 5×3. Hence it is satisfiable for every 5×B with B ≥ 3, and also for 6×7 and 7×6, so metric-power reasoning alone cannot settle them.
- M1's further inference that every remaining obstruction is algebraic is not supported. A skeptic refuted one 5×8 witness by a zero-pattern argument with a single expansion step.
- Numerical:
  - M1's loop met 170 candidates and found none realizable. 28 distinct cores (29 entries) have exact certificates.
  - M2's coincidence branch ran 1,353 models and learned 1,093 exact cores; 260 are provisional, and 23 of those were certified.
- Critic check (numerical): none of the 29 near-miss records of M1's skeptic satisfies both condition (i) and T5, and every realization found for provisional block 68 violates condition (i). So the near-realizations found so far lie outside the admissible region. M2's 260 provisional blocks have not been tested on that region. Re-testing and re-certifying on it is the natural next step.

## 7. The state constant ([K](reports/K.md)): exact, analytic

Let s₁ ≥ s₂ ≥ s₃ be the Schmidt amplitudes, m = |X| + |Y| and k = min(|X|, |Y|).

**Constant 1.** Condition (ii) holds as s₁ < m·s₃; round one had s₁ ≤ 2m·s₃. A1's method cannot give a constant below 1, because a filtered basis frame attains its bad-set bound.

**New condition T5.** s₁(2s₁ + s₃) < k(s₁ − s₂ + s₃)(s₁ + s₂ + s₃), for k = |X| and for k = |Y|. Together with (i), s₁ < s₂ + s₃, it forces s₃/s₁ > 2/(4k − 1).

| shape | s₃/s₁ greater than | round one |
|---|---|---|
| 5×8 | 2/19 ≈ 0.105 | 1/26 |
| 6×7, 7×6 | 2/23 | 1/26 |
| 4×11, 4×10 | 2/15 | 1/30, 1/28 |

**Consequences and caveats.**
- k = |X| alone suffices. So any game with five Alice settings, Cabello's included, needs s₃/s₁ > 2/19 whatever the number of Bob settings.
- The track's 33 symbolic checks reproduce, and 31 of them are non-vacuous. A skeptic re-derived the proof with 62 sympy checks of its own.
- Several steps are derived by hand only, so a human review is advisable before any public claim.
- T5 is not yet built into the region-dependent code: A2's chart, the M1/M2 realizability boxes and the C-track state scans.
- Conjecture (K5): if band frames are extremal, the 5×8 vertex moves from 2/19 to about 0.163.

## 8. Literature ([L](reports/L.md))

The sources were read through web-fetch summaries. Section and theorem numbers should be checked by hand before they are cited.

**Records and lower bounds.**
- Negative search (arXiv and the OpenRSI tracker, through 2026-12-07): no construction found gives a two-qutrit game with product below 45. No paper or preprint excludes 5×8, 6×7, 7×6, 4×10 or 4×11 by a result valid for all states, nor even at Φ₃ with projective measurements. Only partial exclusions exist: at strongly unbalanced Schmidt spectra, within specific Kochen–Specker sets, and for four MUBs at Φ₃.
- The record is Cabello's 5×9 = 45 (arXiv:2508.07335v3; PRL 135, 190203).
- Next is Titov's 4×12 = 48: four MUBs at Φ₃, OpenRSI issue #252. Titov's claim that 12 settings are optimal for these bases is unreviewed. It agrees with the project's W = {I/3} for four MUBs and with Z's exact 12 at G = I.
- 3×B is closed by the literature, with caveats (L2). When two of the three settings have at most 3 outcomes, the source is Zambrini Cruzeiro–Cabello (arXiv:2611.36617, unrefereed); for arbitrary POVMs it is Titov's unreviewed proof. This also removes 3×14 = 42.

**Related results.**
- Renner et al. (arXiv:2604.26605), Thm 2, is the project's W criterion, for fixed Alice measurements and a pure state.
- **L5 refuted.** Games that need a non-maximal state are known in local dimension 4, not only 5–6: Mancinska's flagged CK-31 game. No two-qutrit example is known.

## 9. Open leads

In the critic's order of priority:
1. **Make F1-1 exact.** Round the stress skeptic's float certificates (2,631 decisions in 854 orbits at threshold 7/6) into exact Q(ω) separators. That would close the seven-basis Fourier configuration exactly at every state.
2. **Bounds valid over all of W for the open any-state lists**, using N's robust column generation, or Z/E2 W-persistent cliques with single-word duals. In order:
   - the 31 seven-basis E57 orbits and 11 Z6c classes whose W excludes I/3;
   - mubF6_s5:000|001|002|004|010;
   - the other 22 larger-W Fourier orbits (Cabello's is already settled);
   - the 46 surviving seven-basis E57 orbits;
   - the remaining 12 Z6c classes.
3. **Prove W = {I/3} exactly with E1's construction.** Start with the four MUBs, which would make their 4×11 exclusion exact at every state (away from G = I it is now numerical). Then do the other configurations with W = {I/3}.
4. **Steered 5×8.** Re-test and re-certify the provisional cores on the region given by condition (i) and T5, add a checked expansion schema, and cross-check the M1 and M2 encodings.
5. **Search beyond the libraries:**
   - continuous optimization over Alice unitaries;
   - special-line Bob vectors in the SAT model;
   - rank-one Alice POVMs with more than three outcomes.

**Scope.** Every fixed-Alice result here assumes rank-one projective Alice measurements taken from library families, and the steered-basis model leaves out special-line Bob vectors. For the general question these results are negative search.

## 10. Re-running the exact verifiers

I re-ran the tracks' exact verifiers after the workflow finished, including M1's SAT witnesses and all six lex-premise checks. These runs reproduce the tracks' own checkers; the independent checks are the skeptics' code in [`verify/`](verify/). `python3` is the system Python 3.9 (standard library only); `$PY` is a Python with NumPy, SciPy, CVXPY, Clarabel, HiGHS, python-sat and SymPy.

| Claim | Command (folder under `round2/`) | Result |
|---|---|---|
| F2-1 | `python3 -B verify_bp.py cert/bp_r020.json` (`fourier/uniform`) | OK: cap 212, 6·212 < 1,378; all 4 negative controls FAIL |
| F2-2, F2-3 | `verify_cuts.py`, `verify_ball.py` on `ball_r010`, `ball_r008`, `ball_r006` | OK: 552 cuts; radii 1/10, 2/25, 3/50 |
| F3-C1, C2 | `verify_t1_exact.py [--negative]`, `verify_wcert_fourier.py` (`fourier/family`) | 1,356 separators, at least 12 at G = I, 3/3 mutants rejected; 69 W-empty, 69 controls rejected |
| Z1–Z5 | `verify_certs.py` (`phasecopy`) | 3/3, 3/3, 134/134 W-empty, 147/147 dead, 15/15, 30/30 |
| E1 | `verify_e1.py`, `verify_e1_alt.py`, `negative_controls.py` (`e57/unresolved`) | both verifiers: at least 44, W = {I/3}; 36/36 mutants rejected |
| E2-C1–C3 | `$PY -B` with `verify_dead_exact_copy.py`, `verify_cliques.py`, `check_orbits.py`, `verify_anystate.py`, `negctrl_*.py` (`e57/seven`) | 501 dead; 130 + 13 cliques; 644 orbits; 97 any-state; 6 gauss2; 0/70 and 0/60 mutants accepted |
| N1, N6 | `python3 -B verify_wempty.py results/wcerts.json` and `results/wcerts_e57_seven.json` (`anystate`) | 4,870 and 470 verified |
| M1 | `drup_check`, `check_closure_cnf.py`, `indep_rup.py`, `lex_premise_m1.py`, `sat_witness.py`, `../../../attack/exact/certify/check_certificates.py`, `negative_controls.py` (`steered/exact5x8`) | 6/6 proofs verified, all clauses match schemas, premises hold for all 6; the SAT witnesses for 5×3, 6×7 and 7×6 violate no clause and match the archived ones; 29/29 + 29/29 certificates; controls as expected |
| M2 | `drup_check` on both 4×11 routes and on 3×200, `check_coinc.py`, `audit_c.py`, `../../../attack/exact/certify/check_certificates.py` (`steered/coincident`) | all verified; 25/25, 27/27 and 759/759 certificates; 0 generator violations |
| K | `$PY -B symbolic_checks.py` (`state/constant`) | 33 checks passed |

## Files

| Folder | Track | Contents |
|---|---|---|
| [`fourier/landscape/`](fourier/landscape/) | F1 | W map, covers at 43 tested points of W (42 distinct) and one outside it, orbital branch and bound, `verify_uniform.py` |
| [`fourier/uniform/`](fourier/uniform/) | F2 | exact cuts, ball and ball-plus-cut certificates, standard-library verifiers |
| [`fourier/family/`](fourier/family/) | F3 | W classification, exact W-emptiness and G = I certificates, point covers |
| [`phasecopy/`](phasecopy/) | Z | Z6c classes, 330 certificate files, `verify_certs.py` |
| [`e57/unresolved/`](e57/unresolved/) | E1 | pricing engine, certificates, two exact verifiers |
| [`e57/seven/`](e57/seven/) | E2 | dead-word, clique and any-state certificates, gauss2 rescan |
| [`anystate/`](anystate/) | N | SOCP classification, 4,870 + 470 W-emptiness certificates, robust covers |
| [`steered/exact5x8/`](steered/exact5x8/) | M1 | closure CNF encoder and checker, coincident-ray model, DRAT proofs, 5×8 loop |
| [`steered/coincident/`](steered/coincident/) | M2 | coincident-ray model, two 4×11 routes, re-certified archive, 5×8 branch |
| [`state/constant/`](state/constant/) | K | proofs (in `results.json`), `symbolic_checks.py`, `core.admissible` |
| [`literature/`](literature/) | L | source notes and two small consistency scripts |
| [`probes/`](probes/) | — | `rank_clique.py`, a probe with a negative result (its docstring explains) |
| [`verify/`](verify/) | all | the skeptics' scripts and logs, one folder per claim and lens; `critic/` |
| [`reports/`](reports/) | all | each track's report with every claim and its verdicts, and the critic's report |

[`.gitignore`](.gitignore) excludes regenerable bulk: CNF encodings, DRAT proofs, compiled checkers, checkpoints of stopped runs and large intermediates. It keeps three small headline proof pairs: P3Ball_coinc_M1, P4Ball_coinc_M1 and P3B200_coinc. Two sets of proofs are not kept:
- M1's other four proof pairs (P4B11_M1, P4Ball_M1, P3Ball_M1 and P4B11_coinc_M1; about 28 MB). `steered/exact5x8/verify_all.sh` regenerates and checks them.
- M2's two 4×11 proof pairs (55 MB). To regenerate them, run steps 2a–2b of `steered/coincident/verify_all.sh` with `--out proof --proof`. The CNFs come out byte-identical to the archived ones, and `drup_check` then checks the new proofs.

## Replay

Paths are relative to this folder.

```
python3 -B fourier/uniform/verify_bp.py fourier/uniform/cert/bp_r020.json      # F2-1, 8 s
python3 -B anystate/verify_wempty.py anystate/results/wcerts.json              # N1, 4,870 certificates, 80 s
cd e57/unresolved && python3 -B verify_e1.py cert_P435.json cert_W.json cert_member.json && cd ../..   # E1
cd phasecopy && python3 -B verify_certs.py certs/pairsW_target.json && cd ..   # Z1
cd steered/exact5x8 && PY=$PY ./verify_all.sh && cd ../..                      # M1, regenerates and re-checks, about 6 min; $PY needs python-sat
```

Run each verifier from its own folder if it reads relative paths. The `how_to_check` line of each claim in the reports gives the exact command.
