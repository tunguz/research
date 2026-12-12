# PC-1816 · Three lines of attack after the follow-up review

The [follow-up](../followup/README.md) proposed three lines of attack on the open products 40 (5×8), 42 (6×7) and 44 (4×11):
- **Restrict the shared state** with two necessary conditions on its Schmidt amplitudes.
- **Replace numerical rejections with exact geometry.**
- **Build a final Bob POVM around the classical words that survive.**

This folder runs all three. Eight track agents did the work. Two skeptics then checked each of the 63 resulting claims independently, each with their own code and a distinct lens (logic, independent re-implementation, stress, coverage).
- No claim was refuted.
- 28 claims were broadly right but stated too strongly. Their corrected statements are the ones used below.

Labels: **exact** means a rational or combinatorial certificate checked in exact arithmetic, or a proof. **Numerical** means floating-point optimization, LP or SDP. **Negative search** means nothing was found inside the stated family.

**Bottom line.** No game with product below 45 was found, and the question stays open. What is new:
1. **Exact:** the follow-up's two state conditions are theorems (§1.1).
2. **Exact within its model:** no 4×B game exists for B ≤ 11 in the steered-basis model of [`../nonmax`](../nonmax/README.md). The argument is a DRAT-checked UNSAT proof in which every blocked graph has an exact certificate (§2.2). The general 4×11 question remains open.
3. **Exact:** 25 of the 28 archived four-setting obstructions and 55 of the 137 five-setting ones are certified unrealizable for every Schmidt-rank-3 state (§2.1).
4. **Numerical:** the archived numerical rejections had not covered the whole admissible state region. Re-tested over all of it, every archived obstruction still holds (§1.2).
5. **Exact and numerical:** at the maximally entangled state, every five-basis E57 and real2 configuration is ruled out for 5×8, and 330 of the 331 six-basis E57 orbits for 6×7 (§3.2).
6. **Exact:** for any state and any number of Bob settings, every Cabello-type sign family with a rational real seed of denominator up to 119 is ruled out, other than the real analogue (§3.3).
7. **Open leads:** a seven-basis Fourier configuration whose admissible states extend beyond the maximally entangled one (7×6 = 42 is not excluded there), and three configurations without a valid lower bound (§4).

**Round two update ([`../round2`](../round2/README.md)).** Eleven further tracks took up the open leads; §4 records where each one stands. Round two also corrects several statements below; the corrections are marked *Round two* where they apply.

---

## 1. The state region (track A)

### 1.1 The two conditions are theorems ([A1](reports/A1.md))

Let s₁ ≥ s₂ ≥ s₃ be the Schmidt amplitudes of a pure state, and let m = |X| + |Y| be the number of inputs. Every perfect quantum strategy whose game has no perfect classical strategy satisfies:

  (i) s₁ < s₂ + s₃,  (ii) s₁ ≤ 2m·s₃.

This holds for arbitrary finite POVMs on both sides. A1 re-derived both proofs step by step, and both skeptics confirmed each step independently.
- The tie-break in (i) at s₁ = s₂ + s₃ is necessary. Take D = diag(2,1,1) and the tied frame {(1,±1,0), (1,0,±1)}/√2. A naive choice can select two orthogonal vectors.
- (ii) gives s₃/s₁ ≥ 1/26 for 5×8 and 6×7, and s₃/s₁ ≥ 1/30 for 4×11.
- (i) implies the older lemma in [`../nonmax`](../nonmax/README.md) (no game when g₁ > 4·max(g₂, g₃)). (i) alone also excludes Schmidt rank ≤ 2, so Schmidt rank 3 is no restriction.
- (ii) excludes only a thin corner near Schmidt rank two, s₁ − s₂ < s₃ < s₁/(2m), but that corner is where the archived obstructions approach realizability (§1.2).

Adversarial searches over the bad-set measure in the proof of (ii) never exceeded s₃/s₁, half the proven bound. This suggests (ii) holds with constant 1 (s₁ ≤ m·s₃), but that is unproven. The follow-up's phrase "half their norm" should read "half their squared norm". [`state/inequalities/`](state/inequalities/)

*Round two:* track K proved s₁ < m·s₃, and a stronger condition T5 that gives s₃/s₁ > 2/19 for 5×8 ([`../round2`](../round2/README.md) §7).

### 1.2 Every archived obstruction holds over the whole region ([A2](reports/A2.md))

The archived realizer `nonmax/real3.py` searched G = diag(1, e^{s₁}, e^{s₂}) with |s| ≤ 5. That bounds each consecutive ratio of squared amplitudes by e⁵ ≈ 148. The admissible region allows g₂/g₃ up to 4m², which is 676 for 5×8 and 900 for 4×11. So part of the region was never tested.

[`state/cores/region_real.py`](state/cores/region_real.py) maps a unit square exactly onto the closed admissible region. It keeps real3's equations and analytic Jacobian, and it accepts a realization only strictly inside condition (i).

Results (numerical):
- **No archived obstruction is realizable anywhere in its region:** 0 of 28 four-setting cores (m = 15) and 0 of 137 five-setting cores (m = 13).
  - A skeptic confirmed this with independent code: exactly unitary bases, another state chart, another solver, and 3,330 new starts.
  - No start went below a squared residual of 10⁻²⁰.
- **Every minimizer lies on the edge s₃ = s₁/(2m), outside the archived box.** The residual vanishes only as s₃ → 0. So condition (ii) is what turns "realizable only as the state degenerates" into a strictly positive minimum.
  - The weakest margins are about 3·10⁻¹⁷, for five-setting cores 43, 100 and 131.
  - The reported minima are optimizer upper bounds. Further search lowered some of them by up to a factor of 10.
- The leading terms of the minima at that edge are 2g₃³, 2g₃⁴ or g₃², but these are not exact closed forms.
- **With region-confirmed cores, the archived 4×11 formula is UNSAT.** Its unique minimal UNSAT subset has 15 cores. Five are exact by the follow-up's metric-power rules; the other 10 are numerical. §2.2 removes the numerical dependence entirely.

### 1.3 The 5×8 loop restricted to the region ([A3](reports/A3.md))

The 5×8 loop was resumed with two changes: the region realizer, and the follow-up's exact metric-power checker as a pre-filter. It ran for about 50 minutes.
- It learned 418 new cores: 284 exact and 134 numerical.
- It met no proposal realizable in the region, and it **did not converge**. Lazy blocking of relabelled copies dominated the run time.

Two findings matter for any future search.
- **The distinct-ray assumption is not innocent.**
  - 258 of the 284 exact certificates use the assumption that Alice's rays are pairwise distinct across settings. The model's rules 1 and 3 assume this too.
  - A skeptic found that 243 of those 258 cores *are* realizable inside the region once two rays from different settings coincide.
  - A side run that does not assume distinct rays in its exact oracle learned 433 more cores and met no realizable proposal. It did not converge either, and graph_sat's rules 1 and 3 still assume distinct rays.
- **Some obstructions exist only because of the state conditions.**
  - 64 of the 134 new numerical cores are realizable at positive-definite states that violate condition (i).
  - So no certificate valid for every positive-definite metric can exist for them. For 62 of the 64 this holds even under the distinct-ray assumption.
  - Exact example: core 12 is realized with K = [[1, 2/3, √3/2], [2/3, 1, √3/2], [√3/2, √3/2, 1]], p = e₁ and q = e₂. Its amplitudes are about (1, 0.438, 0.157), which violates the triangle condition by 0.405.

The numerical acceptance rule needs care near the edge of condition (i). Core 342 is realizable on the edge s₁ = s₂ + s₃ itself. By the loop's own tolerances it would count as realized in a strip of slack about 10⁻⁸.

## 2. Exact geometry (track B)

### 2.1 Certificates for the archived cores ([B1](reports/B1.md))

The follow-up's checker reproduces its counts: 7/28 and 25/137 with distinct rays, and 6 and 15 with coincident rays allowed. The audit found it sound. The distinct-ray assumption enters only through the j = 0 common-perpendicular step and through the distinct-ray contradiction.

B1's engine adds two kinds of certificate:
- **Combinatorial:** metric-power propagation plus an eigenvector rule.
- **Algebraic:** a Positivstellensatz identity in the entries of K. HiGHS finds the identity as an LP, and exact rational elimination then makes it exact.

Results (exact):
- **25 of the 28 four-setting cores** are certified, and none of these certificates needs distinct rays.
  - Cores 0, 2, 3, 4, 18 and 26 are combinatorial; the other 19 are algebraic, of degree 2–10.
  - Cores 16, 21 and 22 resisted every reduction tried up to degree 12.
- **55 of the 137 five-setting cores** are certified, all for three settings (7/7), 25/45 for four and 23/85 for five.
  - Five of the certificates use distinct rays (cores 4, 33, 132, 135, 136). A skeptic found an assumption-free certificate for core 135.

Worked example, four-setting core 1. With B ≻ 0 the matrix of K in a K-orthonormal reference frame:

  d₁a₀₂·Re r₀ + d₁b₀₂·Im r₀ + Re r₂ = d₁·det B + m₀₁|B₀₂|² + d₁d₂(|B₀₁|² + |B₀₂|²) + d₀d₂|B₀₁|²,

where the residuals r₀ and r₂ must vanish at any realization. The right side is positive, so core 1 is unrealizable. The archive had flagged this core as numerically ambiguous.

[`exact/certify/check_certificates.py`](exact/certify/check_certificates.py) is a standalone checker: standard library only, exact rationals.
- It accepts all 131 B1 certificates and all 25 B2 certificates.
- It rejects all 723 mutations in the test suite.
- A skeptic found that it did not validate exponent vectors: it accepted a forged certificate with the Laurent multiplier d₀·a₀₁⁻¹ for a realizable graph. **This is now fixed.** The checker rejects that forgery, and every genuine certificate still passes.

### 2.2 4×11: an exact UNSAT within the model ([B1](reports/B1.md), [B2](reports/B2.md))

Two independent routes reach the same exact result.

| | B1 | B2 |
|---|---|---|
| Starting point | archived formula, certified cores only | fresh loop, no archived cores |
| Blocked sets | 25 certified archived cores + 2 new certified sets | 25 new cores |
| Certificate types | 7 combinatorial, 20 algebraic | all combinatorial, no distinct rays |
| Irredundant subset | — | 20 of the 25 |
| DRAT proof | 221,802 lemmas, checked | 196,305 lemmas, checked |

How the proofs were checked:
- `drup_check` ([`exact/cegar4x11/drup_check.c`](exact/cegar4x11/drup_check.c)) is a forward RUP checker written for this track. It gave the expected verdict on 13 of 13 controls.
- A skeptic checked both proofs again with a separate RUP checker built on MiniSat's propagation. The counts and conflict indices were identical.
- Four replicate B2 runs with other solvers and random phases also reached UNSAT, and every one of their proofs verifies.

Example certificate, B2 core 0. Take settings A, B, C and edges A₂B₁, A₂C₀, A₂C₂, B₀C₁, B₂C₁.
1. A₂ and K·C₁ are both orthogonal to C₀ and C₂, so A₂ ∝ K·C₁.
2. K·B₁ and C₁ are both orthogonal to B₀ and B₂, so B₁ ∝ K⁻¹·C₁.
3. Then A₂^*B₁ ∝ C₁^*C₁ > 0, which contradicts the edge A₂B₁.

**Lex-leader step.** Both formulas use lex-leader symmetry breaking. Its premises were checked on the CNF that was actually proved UNSAT, by B2 and again separately ([`verify/B2/C7-parent/`](verify/B2/C7-parent/)):
- the 11 generators generate the full relabelling group, of order 4!·6⁴ = 31,104;
- all 263,508 clauses over semantic variables (model rules, coverage and every blocked image) map onto themselves under each generator;
- the remaining clauses are exactly the lex clauses plus an at-most-11 counter over the 174 Bob-group variables;
- `lex_leq` encodes ≤_lex exactly (10,160 brute-forced cases).

Symmetry-free re-solves did not finish within 23–77 minutes per solver.

**Statement.** In the steered-basis model of [`../nonmax`](../nonmax/README.md) §2–3, **no 4×B pseudo-telepathy game exists for any B ≤ 11.** The model's assumptions:
- four rank-one projective Alice measurements whose steered rays are pairwise distinct across settings;
- Bob settings that are bases of steered states (types T1/T2/T3), with exclusions counted only through cross-setting G-adjacency;
- any state, since Schmidt rank 3 is automatic by (i).

The result does **not** cover:
- Bob vectors on special lines (Cabello's mechanism);
- general Bob POVMs;
- orthogonality within one setting, or settings aligned with G's eigenvectors;
- coincident rays across settings;
- Alice POVMs.

So the general 4×11 question (product 44) remains open. Neither proof uses the uncertified cores 16, 21 and 22.

### 2.3 5×8: the exact loop did not converge ([B1](reports/B1.md))

An exact-only 5×8 loop blocked only certified sets. In about 53 minutes it examined at least 330 SAT models and certified 49 new sets, but it did not converge. B2 notes that in 4×11, shrinking each candidate with the combinatorial closure first never failed (151 of 151 candidates). Trying that first in 5×8 is the obvious next step.

## 3. Completing a game with a final POVM (track C)

### 3.1 The follow-up's results hold ([C1](reports/C1.md))

All three were rechecked with new code that shares nothing with `../followup`, using exact arithmetic.
- **Library result.** In the 22-basis Eisenstein library, used on both sides at the maximally entangled state, the least product is 45.
  - The clause sets equal the follow-up's for every 4-, 5- and 6-subset.
  - All 144 six-basis subsets that the library alone cannot rule out need exactly 9 library Bob bases.
  - The 93 of them that contain no Cabello five-subset form only 3 orbits under the library's symmetry group. Each is a one-basis substitution of Cabello's configuration. At the maximally entangled state each needs at least 9 Bob settings even with arbitrary POVMs (numerical).
- **The 5×11 real game.** Quantum value 1; classical value exactly 54/55. Dropping any one Bob setting breaks it.
- **The lower bound of 11** for that Alice configuration. The audit found no gap. The certificate's cap is exactly 4 (390 weight-4 collections are unseparated), so this certificate cannot prove 12.

### 3.2 Survivors at the maximally entangled state ([C2](reports/C2.md))

- **6×7 with six E57 Alice bases (331 orbits):**
  - 314 orbits have numerical fractional-POVM bounds above 7;
  - 16 more are dead, meaning some Alice word that no Bob POVM excludes, with exact rational dual certificates;
  - one orbit, [10,11,12,14,16,19], is unresolved.
  - *Round two:* 279 of the 314 orbits are W-empty, so they admit no game at any state; their finite bounds were valid lower bounds, not covers. The unresolved orbit needs at least 44 Bob settings at every state (exact). ([`../round2`](../round2/README.md) §2, §5)
  - Survivor completion found no single POVM that finishes any of 114 six-basis projective partial covers. "6 projective + 1 POVM" is infeasible on all 16 orbits tried (numerical; a skeptic reran it with conservative masks and confirmed it by SAT).
- **5×8:** all 1,928 five-basis configurations that had no POVM result are now ruled out.
  - 1,923 are dead with exact certificates; a skeptic re-verified all of them.
  - The other 5 have numerical bounds of 9.5–16.
  - Together with the 1,642 earlier results, this rules out at G = I every E57 orbit (150) and every real2 orbit (2,928), plus every gauss2 and u12 orbit in the archived near-miss lists. *Round two:* these 3,570 configurations are excluded at every state as well, 3,560 of them exactly (track N).
  - Six gauss2 orbits sit at projective LP 12.5 up to rounding and were missed by a strict float test. One is dead exactly; five are untested. *Round two:* all six are dead at G = I (exact); other states were not examined.
- **The 7×6 orientation:** 184 of the 644 seven-basis E57 orbits were evaluated, all with bounds above 6. The rest were not run. *Round two:* all 644 are excluded at G = I (exact), and 567 at every state.

**Caution.** Early-stopped or conservative bounds can sit far below the converged value. Moreover, several "converged" values (25, 13) are really infinite, because the configurations have words that no POVM excludes. *Round two:* the same holds for 1,637 of the 1,642 near-miss values that started at 12.5: those configurations are W-empty, so their round-one values came from unattainable singleton columns.

### 3.3 Cabello-type families ([C3](reports/C3.md))

About 1,240 configurations were scanned: rational and complex seeds O, the standard basis plus sign or phase copies, and Fourier phase-copy families.

- **Sign-orbit triangle lemma (exact).** Fix a coordinate k, a column o of O, and the other two coordinates i and j. If |o_k|√g_k > |o_i|√g_i + |o_j|√g_j, then the word (e_k; o in all four sign copies) cannot be excluded at marginal G. Consequently W is empty whenever the polygon {x ≥ 0, Σx = 1 : |o_k|x_k ≤ |o_i|x_i + |o_j|x_j for all columns and all k} is empty. Here W is the set of state marginals at which every word can be excluded.
- **Exact W-emptiness** means no game for any state and any number of Bob settings. It is certified for:
  - all 223 real rational seeds with denominator 5–119 other than the real analogue (the lemma alone settles 139 of them);
  - 92 complex sign-family entries, which are 91 distinct configurations, or 87 up to monomial equivalence;
  - their sub-configurations.
- **Survivors with every word excludable at G = I** (all numerical):

| configuration | Alice bases | min Bob settings at G = I | product |
|---|---|---|---|
| Cabello | 5 | 9 | 45 |
| real analogue | 5 | 11 | 55 |
| complete set of 4 MUBs (W = {I/3}) | 4 | 12 | 48 |
| standard basis + diag(1,1,ζᵇ)F, b = 0…5 | 7 | 7 | 49 |

  - Completing the best few settings with one or two POVMs never beat the fractional cover.
  - So the follow-up's sign-orbit construction cannot lower 9, 11 or 12 at the maximally entangled state.
  - *Round two:* the four MUBs need at least 12 at G = I (exact, track Z). The seven-basis configuration needs at least 7 Bob settings at every state (numerical, F1); this lower bound is exact for every state with ‖3ρ_A − I‖_F ≤ 1/5 (F2).

## 4. Open leads

Status after round two in brackets; details in [`../round2`](../round2/README.md).

1. **Seven-basis Fourier configuration** (standard basis + diag(1,1,ζᵇ)F for all six b). At G = I its fractional cover is exactly 7, so 7×6 is excluded there. But W reaches marginals with eigenvalues (0.3, 0.3, 0.4) and (0.273, 0.364, 0.364). Column generation at those points was stopped before its first iteration, so **7×6 (product 42) at a non-maximally entangled state is not excluded.** This is the most promising lead.
   [*Closed numerically at every state:* uniform weights show at least 7 Bob settings everywhere. *Exact* within ‖3ρ_A − I‖_F ≤ 1/5. A thin shell beyond that radius has no exact certificate. (round two §1)]
2. **E57 six-basis orbit [10,11,12,14,16,19]** at G = I. One POVM excludes at least 144 of its 729 words, but no lower bound on its fractional cover was obtained, so 6×7 is not excluded there.
   [*Closed exactly at every state:* W = {I/3}, and at least 44 Bob settings are needed. (round two §2)]
3. **Two configurations with every word excludable at G = I and no valid lower bound:**
   - mubF6_s5:000|001|002|004|010, with six bases;
     [*exactly 12 at G = I* (lower bound exact); other states only by point samples. (round two §3)]
   - eis21_24:Z6c_13_o6, with seven bases. It belongs to the order-6 phase-copy family that track C3 listed but never evaluated, about 249 seven-basis configurations.
     [*Closed exactly at every state:* at least 8 Bob settings. Of this family's 94 new classes (240 configurations; its other 9 seven-basis copies are the Fourier configuration), 67 are W-empty and 4 are closed at every state, all exactly; 23 remain open at non-maximal states. (round two §3)]
4. **The 5×8 steered-basis model.** Neither the numerical loop nor the exact loop converged. A search valid without the distinct-ray assumption would also need rules 1 and 3 relaxed.
   [*Still open.* 3 and 4 Alice settings are now excluded exactly for any number of Bob settings, both with distinct rays and in M1's coincident-ray model. For 5 settings the metric-power closure is already satisfiable at 5×3, so it cannot settle 5×8 on its own; what further reasoning is needed is open. (round two §6)]
5. **The constant in (ii).** Numerics suggest s₁ ≤ m·s₃, which would give s₃/s₁ ≥ 1/13 for 5×8.
   [*Proved*, and strengthened: s₃/s₁ > 2/19 for 5×8. (round two §7)]

## Files

| Folder | Track | Contents |
|---|---|---|
| [`state/inequalities/`](state/inequalities/) | A1 | numerical companions to the two state conditions |
| [`state/cores/`](state/cores/) | A2 | `region_real.py`, per-core table `core_table.json`, 4×11 re-check |
| [`state/cegar5x8/`](state/cegar5x8/) | A3 | region-restricted 5×8 loop, coincident-ray run, core-12 construction |
| [`exact/certify/`](exact/certify/) | B1 | `exact_engine.py`, `check_certificates.py`, 131 certificates, exact 4×11 and 5×8 loops, DRAT proof |
| [`exact/cegar4x11/`](exact/cegar4x11/) | B2 | exact-only 4×11 loop, 25 certificates, `drup_check.c`, DRAT proofs, `verify_all.sh` |
| [`povm/verify/`](povm/verify/) | C1 | independent checks of the library result, the 11-setting game and its lower bound |
| [`povm/survivors/`](povm/survivors/) | C2 | survivor completion, POVM bounds, exact dead-word certificates |
| [`povm/families/`](povm/families/) | C3 | family scans, triangle lemma, exact W-emptiness certificates |
| [`verify/`](verify/) | all | the skeptics' independent scripts and logs, one folder per claim and lens |
| [`reports/`](reports/) | all | each track's report with every claim and both verdicts |

Regenerable bulk (CNF encodings, replicate DRAT proofs, pickles, compiled binaries) is excluded by [`.gitignore`](.gitignore). The two canonical 4×11 proof pairs are kept.

## Replay

Python 3 with the standard library suffices for the exact checkers. The other scripts need NumPy, SciPy, python-sat, CVXPY (Clarabel) and HiGHS. Paths are relative to this folder.

```
python3 -B exact/certify/check_certificates.py exact/certify/certificates \
    --cores P4=../nonmax/results/cegar_P4B11_state.json --cores P5=../nonmax/results/cegar_B8_state.json \
    --cores X4=exact/certify/exact_cegar_X4_state.json --cores X5=exact/certify/exact_cegar_X5_state.json   # 131 OK
cd exact/cegar4x11 && ./verify_all.sh && cd ../..          # B2: checkers, CNF regeneration, re-solve, audit, DRAT check
python3 -B verify/B2/C7-parent/lex_premise.py              # lex-leader premises on the proved CNF
python3 -B povm/families/verify_wcerts.py                  # 223 real W-emptiness certificates
python3 -B povm/families/verify_wcerts_complex.py          # 92 complex W-emptiness certificates
python3 -B povm/verify/witness_check.py                    # 5x11 game: quantum 1, classical 54/55
python3 -B povm/verify/lb_check.py                         # lower bound 11 for the real configuration
python3 -B verify/C2/C3-coverage/verify_dead_exact.py povm/survivors/results/exact_dead5.jsonl   # 1,923 dead-word certificates
```

`verify_all.sh` regenerates the B2 proof files deterministically. To check the archived proofs without regenerating them:

```
cc -O2 -o exact/cegar4x11/drup_check exact/cegar4x11/drup_check.c -lz
exact/cegar4x11/drup_check exact/cegar4x11/proof/P4B11_B2.cnf.gz exact/cegar4x11/proof/P4B11_B2.drat.gz
exact/cegar4x11/drup_check exact/certify/sat_proof/P4B11_exact.cnf.gz exact/certify/sat_proof/P4B11_exact.drat.gz
```
