# PC-1816 · The unrestricted five-by-eight question

**Question.** Is there a two-qutrit nonlocal game with 5 Alice inputs and 8 Bob inputs (question product 40) that some quantum strategy wins perfectly and no classical strategy does? Alice's five measurements, the shared state and both parties' POVMs are all free.

*See the [assessment after Round 60](review/progress60/README.md), [consolidated results](RESULTS.md) and [early handoff](HANDOFF.md).*

**Round 68.** The five input distributions must be affinely independent. A 5×8 example needs at least ten and nine distinct rays respectively, and a 6×7 example needs at least nine on each side. A direction appearing on all but two inputs has marginal population at most 1/5. Both sizes remain open. [Progress report](round68/README.md) · [Exact replay](round68/verify_all.sh)

**Round 67.** A five-input party requires reduced-state purity below 0.4551 and a six-input party requires purity below 0.4731. At maximal entanglement the remaining cases require at least six independent projectors per side. Projective 5×8 at maximal entanglement also requires at least two nonorthogonal pairs of shared directions. [Results and proofs](round67/README.md) · [Exact replay](round67/verify_all.sh)

**Round 66.** Four inputs on either side require at least twelve on the other for every shared two-qutrit state and all finite POVMs. The unrestricted interval is now **25 to 45**. The remaining maximal cases below 45 are **5×8** and **6×7**. [Theorem and proof](round66/README.md) · [Exact replay](round66/verify_all.sh)

**Round 12.** Cabello’s five bases exclude `5×8` at all states within projector distance `1/4000`. Eleven additional shared-ray types are excluded at maximal entanglement. The round also audits all 35 registry entries. [Results and standalone exact verifiers](round12/README.md)

**The unrestricted five-by-eight problem remains open.** The results below describe the initial search and its fixed-Alice checks. Round 12 gives the current local exclusion and registry audit.

1. **The two existing fixed-Alice results are correct.** An independent re-implementation from the formulas, with exact arithmetic in Z[ω], reproduces every count and re-verifies both certificates. With Cabello's five Alice measurements, at least nine Bob settings are necessary at every shared state, even for arbitrary finite POVMs. Nine suffice at maximal entanglement (§1).
2. **Structural facts for the unrestricted problem** (§2), proved here. These are reductions to pure states with rank-one effects, a four-type classification for the maximally entangled projective case, and a bound showing a 5×8 must use rays shared between Alice and Bob bases.
3. **No 5×8 exists inside large structured families** (§3–§4). There are about 27 million Alice choices (≈ 105,000 symmetry orbits) from six ray libraries, plus 55,000 closure-generated Alice configurations. For each, Bob ranges over *all* continuously oriented projective measurements. Only Cabello's configuration reaches 9. Every other configuration has fractional projective cover ≥ 12 in the Eisenstein and 12th-root families and ≥ 11 in the Gaussian family. In the real family the conservative bound dips lower only through "free" Bob bases that do not exist.

Of the 2,046 near-misses (projective LP ≤ 12.5), 1,642 were re-tested by column generation over *arbitrary Bob POVMs*: none has fractional POVM cover ≤ 8. Apart from Cabello's, the best is 10.5. 36 of them were tested for *arbitrary shared states* (the 33 with the smallest fractional POVM covers, plus three Eisenstein near-misses). The numerical results are in §4. The [exact follow-up](followup/README.md) settles the real analogue, for which the minimum is eleven Bob settings.

These computations are numerical (floating-point orthogonality tests at 10⁻⁹ on algebraic vectors, HiGHS LP/MILP, Clarabel SDP). They are exhaustive inside the stated families, but they are search results, not exact certificates. A configuration outside these families could still give 5×8.

---

## 1. Audit of the prior work

| Check | Result |
|---|---|
| `pc1816-agent-kit/replay.py` | all 9 checks PASS (fixed state Φ₃: minimum 9, arbitrary Bob POVMs) |
| `pc1816-variable-state/replay.py` | all 7 checks PASS (minimum over shared states is 9) |
| [`audit/independent_audit.py`](audit/independent_audit.py) (standard library only, written from the prompt's formulas, no kit code) | PASS, 25 s |

The independent audit rebuilds the 5 Alice and 9 Bob bases from the signed-Fourier formula, in exact Z[ω] arithmetic. It confirms orthonormality and matches the pinned JSON control as rays, with the Alice rays conjugated. It recomputes:
- 50 exclusions per Bob basis, 8 private words each, 72 in all, and a union covering all 243 words;
- for each dropped basis, a surviving word and explicit Bob answers, checked on all 40 question pairs;
- 69 special lines (51 with two incidences, 18 with three) and the 14 bases among them;
- 1,026,802 targets of ≥ 9 private words, by a different enumeration (DFS over generator intersections).

It then re-checks **both certificates against this independently built geometry**: the 926 fixed-state separators and the 7,199 purity-ball separators, including the (6/19) margin row by row, as well as the 36 single-word inequalities. Every target is separated, and a one-row certificate fails as it should. Receipt: [`audit/independent-audit-receipt.json`](audit/independent-audit-receipt.json).

I also re-derived the reduction by hand. That covers the AND over Bob outcomes versus the OR over Alice choices, refinement into rank-one effects, PSD compression on whole complex planes and closedness of the cones. It also covers the purity argument (6|G_ij| ≤ 4d_k − 3 max(d_i,d_j), the vertex maximum 661/1800, and Cauchy–Schwarz on 3G − I). No gap was found.

One remark, not a gap: the kit's "a basis with no special line excludes at most nine words" is an *upper bound*. Such bases often do not exist. With three target rays spread out, an orthonormal v₁⊥a₁, v₂⊥a₂, v₃⊥a₃ can be impossible (footnote to §3). That is harmless for lower bounds but matters for constructions.

## 2. Structural facts for the unrestricted problem

**2.1 Reductions (all states, all POVMs).**
- Mixed states can be replaced by a pure component: the support only shrinks, so classical strategies only get harder.
- Schmidt rank ≤ 2 is the two-qubit case, which has no pseudo-telepathy (Brassard–Méthot–Tapp).
- Refining any effect into rank-one terms, on either side, preserves "no perfect classical strategy": a classical strategy for the refined game coarse-grains to one for the original.

So WLOG: Alice's steered rays form rank-one POVMs resolving I, Bob's rank-one vectors resolve a common positive-definite G (G = I is the maximally entangled pair), and a pair of outcomes has zero probability iff the two vectors are orthogonal. A Bob setting *excludes* an Alice word iff each of its vectors is orthogonal to some ray of the word. A game exists iff 8 settings exclude all words.

**2.2 Maximally entangled, projective on both sides: four relation types.** A 3×3 unitary has 0, 1, 4 or 6 zero entries. So an Alice basis and a Bob basis are related in only four ways:
- no orthogonal pair;
- exactly one orthogonal pair;
- one shared ray, which forces 4 orthogonal pairs and the constraint "Alice answers r ⟺ Bob answers r";
- identical bases.

**2.3 Shared rays are necessary.** If a Bob basis shares no ray with any Alice basis, it has at most one orthogonal pair per Alice basis. It then excludes at most 3^{5−Σn}·∏(3^{n_j} − 2^{n_j}) ≤ 25 of the 243 words, with the maximum at n = (2,2,1). Eight such bases cover ≤ 200 < 243. So in the maximally entangled projective case, any 5×8 needs Bob bases sharing rays with Alice bases.

For a non-maximally entangled state this classification fails. Alice-basis/Bob-triple matrices are then arbitrary matrices with fixed singular values, so two- and three-zero patterns without shared rays occur. That is one concrete reason the state freedom is a genuinely larger space. Lalonde (arXiv:2608.05378) shows maximally entangled states are not complete for pseudo-telepathy in general.

**2.4 Pure orthogonality combinatorics is not enough.** [`search/sat_proj.py`](search/sat_proj.py) encodes slots, equal and orthogonal rays, orthonormal triples, C⁴-freeness (two distinct rays in C³ have one common perpendicular) and "every Alice word excluded" for projective measurements. The 5×8 instance is **satisfiable in under a second**. Any impossibility proof therefore has to use C³ geometry beyond these axioms (realizability), as in the Kochen–Specker SAT + computer-algebra programme.

A second relaxation also fails. Keeping only "each Bob setting spans C³" and dropping the common G lets Cabello's configuration have fractional cover 2.7. The common reduced state is essential, which is exactly what the variable-state kit's purity argument exploits.

## 3. Exhaustive library searches (maximally entangled, Bob projective with continuous orientations)

For a given Alice configuration, [`search/evaluator.py`](search/evaluator.py) computes the exact minimum number of projective Bob settings, over all continuous orientations. It generalizes the kit's case split to arbitrary Alice rays:
- two or three special lines;
- one special line plus a determined partner;
- an Alice ray with two free outcomes in its perpendicular plane;
- no special line, with these "free" masks included conservatively for lower bounds and checked for realizability for positives.

On Cabello's configuration it reproduces the kit: 69 lines, 225 maximal masks, minimum 9. Set cover is solved exactly by MILP after an LP screen.

| Alice family (orthonormal bases with entries in …) | rays | bases | Alice 5-subsets | orbits evaluated | minimum Bob settings |
|---|---|---|---|---|---|
| {0} ∪ 6th roots of unity (Eisenstein, contains Cabello and Hesse) | 57 | 22 | 26,334 | all | 9 only for Cabello (3 images); all others LP ≥ 12 |
| {0} ∪ 12th roots of unity | 183 | 67 | 9,657,648 | 8,854 | 9 only for Cabello's orbit; others LP ≥ 12 |
| {0, ±1, ±i, ±1±i} | 151 | 75 | 17,259,390 | 93,255 | none ≤ 10; LP ≥ 11 |
| real {0, ±1, ±2} (Conway–Kochen type) | 49 | 26 | 65,780 | all | none ≤ 9 realizable* |
| {0} ∪ 8th roots; {0, ±1, ±i} | 91; 31 | 13; 7 | 1,287; 21 | all | none |
| **Closure:** 4 library bases + any 5th basis built from their special lines (E57 / 12th roots / real) | – | – | 765 / 19,928 / 34,541 configs | all | 9 only for Cabello |

\*Six real configurations reach 9 only through "free" Bob bases that do not exist. With realizable Bob bases they cannot be covered at all, as two independent numerical methods confirm.

Cabello's configuration is isolated: the next best fractional cover in the Eisenstein and 12th-root families is 12, not 10.

## 4. General POVMs and general states for the near-misses

**Bob POVMs (maximally entangled).** [`search/povm_check.py`](search/povm_check.py) runs column generation for the fractional cover over *all* Bob POVMs. The pricing step searches word sets T by DFS, testing I ∈ C(T) by SDP with the kit's line and full-plane cones. The final LP value is a lower bound on the number of POVM settings. On Cabello it reproduces the kit's bound, fractional POVM cover exactly 9, from a 20-word weighted support.

| near-miss set (projective LP ≤ 12.5) | configurations completed | smallest fractional POVM cover |
|---|---|---|
| Eisenstein (6th roots) | 12 / 12 | 9 (Cabello); next 15 |
| 12th roots | 17 / 17 | 9 (Cabello's orbit); next 15 |
| {0, ±1, ±i, ±1±i} | 73 / 475 (all with projective LP ≤ 11.5, plus 48 at 12.0) | 14 |
| real {0, ±1, ±2} | 1,540 / 1,542 (2 stopped at the node limit; projective LP 12.5) | 10.5 |

No configuration has fractional POVM cover ≤ 8. POVMs can exclude far more than bases (columns of up to 176 words appeared), but not enough. The closest non-Cabello configuration is a **real analogue of Cabello's construction**: the standard basis plus the four sign-flipped copies of the rotation (1/3)[[1,2,2],[2,1,−2],[2,−2,1]], with projective LP 11 and POVM LP 10.5.

**Any shared state.** Every word must be excludable with the same G. That confines G to a convex set W, which [`search/w_extent.py`](search/w_extent.py) maps by SDP support functions. For E57 near-misses, W is either empty (no perfect game at all, for any number of Bob settings) or a small neighbourhood of I/3 (support ≤ 0.09). [`any_state_check`](search/povm_check.py) then shows that no Bob POVM excludes ≥ 1/8 of the weighted words for any G ∈ W, using an outer ball first and the exact W if needed.

Outcomes:
- E57 near-miss (0,10,11,16,21): no 8-setting game for any state.
- E57 (1,2,3,4,5), (1,2,4,10,17), and 32 of the 33 configurations with the smallest fractional POVM covers: the numerical test reports **W is empty**. This would mean that for each shared state at least one Alice word survives every Bob POVM. The word can depend on the state. This was cross-checked with a second solver (SCS), and at the maximally entangled state by an explicit dual matrix (Tr H = −1, plane eigenvalues ≥ 0.72). *Round two:* all 34 now have exact W-emptiness certificates ([`round2/`](round2/README.md) §5).
- Real Cabello analogue. **The exact minimum over states is eleven.** A subsequent [lower-bound proof and matching construction](followup/README.md) resolved the case left open by the following numerical search.
  - Its W is tiny: the sampled extreme points have purity ≤ 0.3336.
  - The fractional POVM cover is 10.5 at the maximally entangled state and stays at 10.5–12 at every one of the 17 sampled admissible states ([`state_probe.py`](search/state_probe.py)).
  - A single weighting valid for all of W has not yet been found. The cutting-plane loop ([`robust_any_state.py`](search/robust_any_state.py) `cut`) pools columns from all states. It pools columns from all states and, in the final version, warm-starts column generation at each found state from the pool. Across about 20 rounds in three runs the pooled bound stayed at exactly 10.5. Each round still found new word pairs that one POVM excludes at an admissible state with ‖3G − I‖ ≈ 0.008, and the fixed-state cover there was again 10.5. The run was stopped there. Log of the last run: `search/results/cutting_plane_real_analogue.log`.
  - The subsequent certificate uses a bound on the common real marginal and 39 weighted words. Its proof covers every two-qutrit state.
- Cabello's configuration itself is settled by the variable-state kit.

**Non-projective Alice.** The evaluator also accepts Alice POVMs of any size. I replaced each of Cabello's bases by each of the 291 positive four-outcome frames on its 69 special lines, or by the nine-outcome Hesse SIC. Every replacement makes things worse: fractional cover ≥ 14.8. ([`search/alice_frames_test.py`](search/alice_frames_test.py))

**Exploratory tools not used for conclusions.** [`search/h_evaluator.py`](search/h_evaluator.py) and [`search/state_scan.py`](search/state_scan.py) give an exact projective-Bob case split for a fixed non-maximal state and enumerate candidate states from pairs of strong Bob triples. On Cabello's configuration this produced tens of thousands of candidate states and did not scale, so it was stopped. The variable-state kit already settles that configuration. `evaluator.any_state_masks` is the per-setting-G relaxation that §2.4 shows is too weak.

## 5. What remains open

A complete answer needs a classification of realizable configurations. One route is the Kochen–Specker programme (SAT over orthogonality structures plus Gröbner or numerical-algebraic embeddability). For the maximally entangled projective case §2.2–2.3 cut that space down considerably, but the relaxation in §2.4 shows the embeddability step is unavoidable. General states and POVMs add a positive-definite metric on one side and frames on both. Positive evidence would be a configuration outside all the families above. These computations suggest it would have to be quite different from Cabello's, since every structured relative tested is far from 8.

**Follow-up: configurations designed for non-maximal states** ([`nonmax/`](nonmax/README.md)). The searches above select Alice configurations at G = I. `nonmax/` instead searches configurations built *for* a general state. In the steering picture, Alice's steered vectors of one setting are K-orthonormal (K = G⁻¹), and the new resource is orthogonality between steered vectors of *different* settings. It finds no game.
- Combinatorics alone allows 3-setting covers.
- Every candidate tested is unrealizable with a Schmidt-rank-3 state. The obstructions are positivity of powers of K, several proved exactly.
- The realizable configurations grown there leave Alice words that no Bob POVM can exclude at their state.
- Within its model (Bob measures in bases of steered states, exclusions through cross-setting orthogonality), a 4×11 game is ruled out. This is now exact: the UNSAT proof is DRAT-checked and every blocked graph has an exact certificate ([`attack/`](attack/README.md) §2.2). The 5×8 run did not converge.
- Exact side result: a pure state whose largest Schmidt probability exceeds 4 times each of the others supports no pseudo-telepathy game at all. The [follow-up](followup/README.md)'s condition s₁ < s₂ + s₃ on the Schmidt amplitudes implies this result and is stronger.

**Three lines of attack after the follow-up** ([`attack/`](attack/README.md)). These restrict the state, replace numerical rejections with exact geometry, and complete games with a final POVM. Two skeptics checked every claim independently. No game below 45 was found.
- The follow-up's two state conditions are theorems.
- Every archived obstruction holds over the whole admissible state region (numerically).
- At the maximally entangled state, every five-basis E57 and real2 configuration is ruled out for 5×8, and 330 of the 331 six-basis E57 orbits for 6×7.
- For any state and any number of Bob settings, every Cabello-type sign family with a rational real seed (denominator ≤ 119) other than the real analogue is ruled out (exact).
- The main open lead is a seven-basis Fourier configuration whose admissible states extend beyond the maximally entangled one, where 7×6 is not excluded.

**Round two: the open leads** ([`round2/`](round2/README.md)). Eleven tracks took up round one's open leads, with every claim checked by skeptics and every exact verifier re-run. No game below 45 was found, and the question stays open.
- **The seven-basis Fourier lead is closed numerically at every state.** It is closed exactly for states near the maximally entangled one, ‖3ρ_A − I‖_F ≤ 1/5.
- **Exact at every state:** E57 [10,11,12,14,16,19] needs at least 44 Bob settings, and eis21_24:Z6c_13_o6 needs at least 8.
- **Exact at G = I:** all 644 seven-basis E57 orbits are excluded for 7×6, and 567 of them at every state.
- **Exact W-emptiness**, meaning no game at any state with any number of Bob settings, for:
  - 4,870 of the 4,942 library configurations re-examined by track N (the other 72 are excluded at every state numerically);
  - 470 seven-basis E57 orbits;
  - 69 Fourier phase-copy orbits;
  - 134 Z6c classes.
- **In the steered-basis model:** no game with 3 or 4 Alice settings exists for any number of Bob settings, with distinct rays or in M1's coincident-ray model (exact). A second coincident-ray model (M2) excludes 4×B for B ≤ 11 and 3×B for every B. 5×8 stays open there.
- **State conditions (analytic):** the follow-up's condition s₁ ≤ 2m·s₃ on the Schmidt amplitudes holds with constant 1, as s₁ < m·s₃ (m = |X| + |Y|). A new condition, T5, combined with s₁ < s₂ + s₃, gives s₃/s₁ > 2/19 for every game with 5 Alice settings.
- **Still open at non-maximally entangled states:** 77 seven-basis E57 orbits, 23 Z6c classes and 23 Fourier phase-copy orbits.

## Replay

Standard-library audit: `python3 audit/independent_audit.py`. The searches need NumPy, SciPy, CVXPY (Clarabel) and python-sat. From `search/`:

```
python3 test_evaluator.py                     # Cabello -> 9 (kit cross-check)
python3 library_sweep.py e57                  # 26,334 Alice choices, 30 s on 34 cores
python3 orbit_sweep.py u12 --out results/orbits_u12.json
python3 closure_sweep.py u12 --out results/closure_u12.json
python3 povm_check.py --cabello               # general-POVM weighted test
python3 povm_batch.py e57 u12 gauss2 real2 --out results/povm_cg_part1.json   # writes .jsonl incrementally
python3 any_state_batch.py --top 33 --out results/any_state.json
python3 w_extent.py e57 0,10,13,18,21          # admissible marginals for Cabello's configuration
python3 alice_frames_test.py                    # non-projective Alice settings
python3 summarize.py                            # results/SUMMARY.json
python3 sat_proj.py 5 8                       # C4-free relaxation is satisfiable
```

Outputs and logs are in `search/results/`.

**Round 13.** In the second order-five six-setting family, the 111 viable scan rows have exact maximum clique sizes of 15–63 at their specified marginals. All-state neighbourhoods exclude seven Bob settings at every sampled centre, and the global subdivision excludes 51.71% of the complex chart for every state. [Full report and replay](round13/README.md) · [Per-point results](round13/order5_h51/POINT_RESULTS.md)

**Round 14.** Mixed-word constraints, clique boxes and weighted obstructions exclude 87.265838% of the second order-five complex chart for every shared state. The 12.734162% residual includes a rational point where all individual words are viable at maximal entanglement. [Results, exact fractions and residual lookup](round14/README.md)

**Round 15.** At the positive-sheet point $(9/25,11/50,8/25,1/32)$ of the second order-five family, 240 marginal cells certify that any perfect cover needs at least 20 Bob settings. The exact clique number at $I/3$ is 46. A separate all-state clique excludes $6\times7$ on a closed parameter box of half-width $1/3000$. [Marginal bounds, subdivision and replay](round15/README.md)

**Round 16.** A finite-field $5\times6$ pattern fails an exact complex quantum loss test in every dimension. In the complex shared-ray census, two more types are excluded at all states and a third at maximal entanglement, leaving 48 types at maximal entanglement. [Finite searches, lifting obstructions and structural results](round16/README.md)

**Round 17.** All classically impossible weakenings of the 66-zero finite-field 5×6 template have strictly positive quantum loss in arbitrary dimension. Complex shared-ray type 39 is excluded at every state. Six additional types are excluded near maximal entanglement, leaving 42 open at maximal entanglement. [Proofs, certificates and replay](round17/README.md)

**Round 18.** The five-ray pentagon (5×8 type 19) is excluded at every shared state. Types 4, 7, 8 and 13 are excluded on explicit marginal neighbourhoods about maximal entanglement. Types 1, 2, 3, 5 and 6 remain open at maximal entanglement with arbitrary Bob POVMs. [Ten-type results and exact verifiers](round18/README.md)

**Round 19.** Types 5 and 6 are excluded for arbitrary finite Bob POVMs on explicit marginal and projector neighbourhoods of every realization at maximal entanglement. Types 1, 2 and 3 remain open in full. For the Hesse extension within type 1, exactly twelve Bob settings are necessary and sufficient and the unique viable marginal is \(I/3\). [Whole-type proofs, exact Hesse optimum and replay](round19/README.md)

**Round 20.** For almost every complex realization at maximal entanglement, types 1, 2 and 3 require at least 11, 10 and 10 Bob settings, respectively, even with arbitrary finite POVMs. Exact exclusions cover two order-three orbit families and two sectors of type 2. For type 3 the squared overlap of the two repeated rays must be below $1/8$. Exceptional realizations remain open. [Proofs and exact replay](round20/README.md)

**Round 21.** At a generic complex realization of any remaining $5\times8$ type, eight finite Bob settings require at least three independent linear constraints on the Alice marginal. A generic marginal eigenbasis consequently excludes all spectra simultaneously. All 22 profiles with one additional coplanarity generically exclude eight settings at maximal entanglement. The full order-three orbit family in type 1 needs at least eleven settings near $I/3$, and the allowable squared overlap for type 3 narrows to $(729/10729,1/8)$. [Proofs, qualifications and combined replay](round21/README.md)

**Round 22.** In the perpendicular type-3 profile, the geometry used to test 335 explicit candidate spectra fails for every shared state throughout projector radius $23/200$. At the original Round 21 reference the all-state radius is $67/500$. For generic complex geometry, a generic marginal eigenbasis now excludes every spectrum simultaneously. The full perpendicular profile remains open. [Positivity tests, proof scopes and replay](round22/README.md)

**Round 23.** Every perpendicular type-3 geometry with equatorial companion bases is excluded for every shared state and every finite fifth Alice POVM. Fourteen exact certificates cover all angular separations. Additional exclusions cover aligned companions, both reference geometries with a free fifth basis, and specified exceptional marginal eigenbases. The general perpendicular profile remains open. [Results and exact replay](round23/README.md)

**Round 24.** On the perpendicular type-3 profile, independently tilted companion bases exclude every state for every azimuth when all four axial Bloch magnitudes are at most $19/181$. The full range of tilts is also excluded when the two nearer-ray azimuths in each plane differ by at most $4\arctan(1/10)$. Further exclusions leave two companion bases entirely free. The general tilted profile remains open. [Round 24 report and exact verifiers](round24/README.md)

**Round 25.** The perpendicular type-3 mixed-tilt point now has an all-state exclusion with independent half-width $3/40$ in all six coordinates. At its four amplitude slopes, each allowed to vary by $1/100$, the exclusion covers every pair of azimuths from zero to $180^\circ$. A separate matched-projector radius $1/50$ at the center allows the repeated rays to split. The general perpendicular profile remains open. [Round 25 report and exact replay](round25/README.md)

**Round 26.** For perpendicular type 3, three all-state exclusions cover reflection-symmetric companions over the full tilt square, any one sufficiently near-coordinate companion, and a sufficiently close pair of bases with the other plane unrestricted. Every marginal axisymmetric about the common perpendicular is also excluded for every companion geometry and every finite fifth POVM. The full problem remains open. [Proofs and exact replay](round26/README.md)

**Round 27.** In the perpendicular type-3 profile, no winning marginal can have the common perpendicular as an eigenvector. The anchor populations, their mutual coherence, all four companion tilts and both azimuths are unrestricted. An exact cover of 1,785 cells includes every finite fifth Alice POVM and any finite number of Bob settings. If all five measurement supports have the stated reflection symmetry, every shared state is excluded. [Round 27 report and replay](round27/README.md)

**Round 28.** In the perpendicular type-3 profile, every viable trace-one marginal has smallest eigenvalue greater than $1/20$ and largest eigenvalue below $59/100$. A fifth POVM of weighted rank-two projectors is excluded for every shared state, as is any fifth effect with a support ray within projector distance $1/140$ of either repeated ray. The repeated-ray marginal eigenvector case has additional coherence and spectral restrictions and remains open. [Round 28 report and exact replay](round28/README.md)

**Round 29.** For a repeated ray that is a marginal eigenvector in the perpendicular type-3 profile, every viable marginal has condition number below four. Squared relative coherence lies strictly between $21/352000$ and $3/40$. Every nonzero fifth effect must have rank one. A separate all-geometry certificate excludes an interior marginal with spectrum $(5,6,10)/21$ and a neighbourhood of that marginal. The remaining intermediate cases are open. [Proofs and exact replay](round29/README.md)

**Round 30.** The remaining tilt interval at spectrum $(5,6,10)/21$ is closed for every companion geometry when a repeated ray carries $5/21$. The low-tilt proof restricts each fifth outcome using both companion planes. At intermediate tilts a common affine bound over the entire fifth Bloch sphere contradicts POVM completeness. The combined certificates cover all eigenvector tilts. [Round 30 proofs and exact replay](round30/README.md)

**Round 31.** At spectrum $(5,6,10)/21$, a perpendicular repeated ray carrying $6/21$ excludes a game at every tilt for all four companion bases. A clean-plane slope cap and 7,203 closed pairs of companion-axis patches establish the result. Together with Rounds 27 and 30, all assignments of a marginal eigenvalue to a repeated ray are excluded at this spectrum. [Proof and exact replay](round31/README.md)

**Round 32.** At spectrum $(5,6,10)/21$, let $C$ be the squared overlap of the top marginal eigenray with the common perpendicular. Any surviving perpendicular type 3 configuration requires $33/40<C<2491/2500$ and squared overlap below $9/100$ with each repeated ray. Additional exclusions constrain the middle eigenray and the two couplings to the common perpendicular. All companion bases are allowed. The intermediate region remains open. [Round 32 proofs and replay](round32/README.md)

**Round 33.** The symmetric marginal at $C=19/20$ excludes $5\times8$ for every choice of complex companion bases. The proof constrains the same fifth outcome in both companion planes. An independent certificate excludes the closed operator-norm ball of radius $1/840$ about this trace-one marginal, even when the spectrum varies. With Round 32, the exclusion covers $0\le C\le1$ for the symmetric family with equal top-eigenray weights on the repeated rays and antisymmetric middle eigenray. [Round 33 proofs and exact replay](round33/README.md)

**Round 34.** In perpendicular type 3 at spectrum $(5,6,10)/21$, equal weights of the top eigenray on the two repeated rays exclude $5\times8$ for **every middle eigenray, every $0\le C\le1$ and all complex companion bases**. The two-plane proof allows different bounds in the two planes and constrains each fifth outcome before summing. Unequal top weights remain open. [Round 34 proofs and exact replay](round34/README.md)

**Round 35.** The entire perpendicular type 3 case at spectrum $(5,6,10)/21$ is now excluded for **every marginal eigenbasis and all complex companion bases**. The proof allows unequal top weights, pure or mixed states, an arbitrary finite fifth Alice POVM and any finite family of finite Bob POVMs. Other spectra and the unrestricted $5\times8$ question remain open. [Theorem and exact replay](round35/README.md)

**Round 36.** The perpendicular type 3 exclusion now covers a two-dimensional region around $(5,6,10)/21$, including every trace-one spectrum with maximum ordered eigenvalue shift at most $1/1402$. All marginal eigenbases and complex companion bases are allowed. A larger region includes radius $1/562$ when the reference parameter $k\ge3/5$. [Theorem and plot](round36/README.md) · [Exact spectrum test](round36/region.py) · [Combined replay](round36/verify_all.sh)

**Round 37.** The perpendicular type 3 exclusion now includes the full closed trace-one spectral radius $1/562$ around $(5,6,10)/21$ for **every marginal eigenbasis and all complex companion bases**. The new low and middle proofs cover 368 cells. Combining them with the upper proofs gives normalized error $1/20$ throughout. [Theorem and plot](round37/README.md) · [Exact spectrum test](round37/region.py) · [Combined replay](round37/verify_all.sh)

**Round 38.** In perpendicular type 3 the ordered trace-one marginal eigenvalues must satisfy $3/25<\lambda_1<3/10$, $7/30<\lambda_2<5/12$, $2/5<\lambda_3<27/50$, $\lambda_2-\lambda_1<1/4$ and $\lambda_3-\lambda_2<3/10$. Violating any strict inequality excludes $5\times8$ for every eigenbasis and all complex companion bases. The polygon has 20.44% of the area of the ordered spectral triangle. A separate all-spectrum result bounds the larger coupling to the common perpendicular strictly above $1/1250$ at trace one. The interior remains open. [Theorem and plot](round38/README.md) · [Exact spectrum test](round38/region.py) · [Combined replay](round38/verify_all.sh)

**Round 39.** Perpendicular type 3 is excluded at $(12,13,21)/46$ and throughout the closed trace-one spectral radius $1/568$ for **every marginal eigenbasis and all complex companion bases**. The proof covers 148 boxes. Separate results bound the coupling of the larger repeated-ray diagonal at every spectrum and exclude a wider range when the population on the common perpendicular is sufficiently below the top eigenvalue. Other spectra and unrestricted $5\times8$ remain open. [Theorem and plot](round39/README.md) · [Exact spectrum test](round39/region.py) · [Combined replay](round39/verify_all.sh)

**Round 40.** Perpendicular type 3 is excluded at $(19,21,37)/77$ and throughout the closed trace-one spectral radius $1/554$ for **every marginal eigenbasis and all complex companion bases**. At determinant 300 the full region covers $10.047\le H\le10.147$ and $0\le M-L\le0.646$, including equal smaller eigenvalues. A separate linear inequality constrains the larger repeated-ray diagonal and its coupling at every spectrum. Other spectra and unrestricted $5\times8$ remain open. [Theorem and plot](round40/README.md) · [Exact spectrum test](round40/region.py) · [Combined replay](round40/verify_all.sh)

**Round 41.** The gap between Rounds 39 and 40 is closed for perpendicular type 3, for **every marginal eigenbasis and all complex companion bases**. The determinant-300 region is $9.42\le H\le10.147$ and $0\le M-L\le0.646$. It contains the entire closed trace-one spectral radius $1/133$ around $(65,69,119)/253$. The main proof conditions additional two-plane inequalities on the companion axes. A separate coherence bound holds at every spectrum. The remaining perpendicular cases and unrestricted $5\times8$ are open. [Theorem and plot](round41/README.md) · [Exact spectrum test](round41/region.py) · [Combined replay](round41/verify_all.sh)

**Round 42.** The perpendicular type 3 exclusions from Rounds 37 and 41 are connected. The new closed region is $9.42\le H\le10.05$ and $0\le M-L\le1.1$ after scaling Alice's marginal to determinant 300. It contains $(20,23,39)/82$ and the full trace-one spectral radius $1/361$ for **all marginal eigenbases and all complex companion bases**. A separate result strengthens the coherence bound at every spectrum. Other perpendicular spectra and unrestricted $5\times8$ remain open. [Theorem and plot](round42/README.md) · [Exact spectrum test](round42/region.py) · [Combined replay](round42/verify_all.sh)

**Round 43.** The [general zero-pattern solver](round43/README.md) covers arbitrary finite POVMs and all shared two-qutrit states. New exact $5\times8$ exclusions hold when [two complete groups of three Cabello inputs](round43/controls/RIGIDITY.md) or [any seven inputs](round43/SEVEN.md) retain specified partial supports. Alice's geometry is free. With [active rank-one triples](round43/SPLITS.md) only the specified zeros are needed. The unrestricted searches at $4\times11$, $5\times8$ and $6\times7$ remain undecided. [Exact replay](round43/verify_all.sh)

**Round 44.** [Incidence search and exact results](round44/README.md) · [Combined replay](round44/verify_all.sh). With Cabello's five Alice measurements, equality at nine Bob inputs now forces the pure maximally entangled state and the nine Cabello bases up to equivalences. The active-triple $5\times8$ exclusion now covers all 84 ways to retain six Cabello inputs. Exact phase and positive-loss checks excluded 1,532 distinct labelled supports from the new generator. The unrestricted minimum remains open.

**Round 45.** [Mixed measurements](round45/README.md) · [Combined exact replay](round45/verify_all.sh). Five retained Cabello inputs with label frequencies $3,2,0$ now exclude $5\times8$ for rank-one ternary Alice, grouped Bob outcomes and three unrestricted Bob inputs. A [word-count bound](round45/bounds/GRAPHS.md) excludes 1,760 of the 3,123 profiles with 3–5 slots when every three selected rays on each side are independent. All 2,251 sampled labelled supports have exact exclusions for arbitrary-rank qutrit effects. The unrestricted problem remains open.

**Round 46.** Any two-qutrit game beating 45 must have a repeated ray on one side or a ray perpendicular to three distinct opposite rays in every full rank-one refinement. The [underlying graph theorem](round46/sparse/PROOF.md) allows arbitrary finite dimension. At $5\times8$ the all-state exclusion now covers 117 of the 126 ways to retain five Cabello inputs with grouped Bob outcomes and rank-one ternary Alice measurements. All 3,112 newly sampled supports have exact exclusions. The unrestricted problem remains open. [Report](round46/README.md) · [Combined exact replay](round46/verify_all.sh)

**Round 47.** At $5\times8$ and $4\times11$ a game requires $R+H\ge2$, where $R$ counts repeated directions and $H$ counts rays with at least three distinct perpendicular neighbours. One ray can contribute to both numbers. For every product below 45, any selection of spanning triples requires at least two input blocks with multiple zeros. All 126 choices retaining five Cabello inputs now exclude $5\times8$ with rank-one ternary Alice and grouped Bob outcomes. The unrestricted minimum remains open. [Theorems and scope](round47/README.md) · [Combined exact replay](round47/verify_all.sh)

**Round 48.** At $5\times8$, or with at most four inputs against any finite number, every full refinement requires at least **two distinct directions** that repeat or have at least three opposite perpendiculars. This holds for every shared two-qutrit state and arbitrary finite POVMs. For maximally entangled ternary bases at every product below 45, $R+H\ge3$ is necessary, including at $6\times7$. The unrestricted minimum remains open. [Proofs and solver](round48/README.md) · [Combined exact replay](round48/verify_all.sh)

**Round 49.** At $5\times8$ or with at most four inputs against any finite number, a perfect two-qutrit advantage with no repeated direction requires **at least three high-degree directions**. Each has at least three distinct opposite perpendiculars. The proof covers all states and finite POVMs, including both directions on Alice, both on Bob and one on each side. It adds a [simultaneous Gram test](round49/CONSISTENT.md) and a [whole-input chain test](round49/chain.py). The unrestricted problem remains open. [Report](round49/README.md) · [Exact replay](round49/verify_all.sh)

**Round 50.** At $5\times8$, if no direction has more than two distinct opposite perpendiculars, a perfect two-qutrit advantage requires at least three repeated directions or **two repeats on Bob's side, each with exactly two distinct Alice neighbours**. With four inputs against any finite number the same degree condition requires at least three repeats. The proofs cover all shared states and finite POVMs. The unrestricted problem remains open. [Report and remaining contact patterns](round50/README.md) · [Exact replay](round50/verify_all.sh)

**Round 51.** For maximally entangled qutrits with projective measurements on both sides the product is at least **30**, by exclusions at [4×8](round51/frames/PROJECTIVE.md) and [5×5](round51/five/PROOF.md). At [4×4](round51/cover/PROOF.md), one projective party with marginal $I/3$ suffices even against arbitrary finite POVMs. The unrestricted interval remains **16 to 45**. [Review of the previous approach](review/progress50/README.md) · [Report and scope](round51/README.md) · [Exact replay](round51/verify_all.sh)

**Round 52.** At 4×4 a classical response exists whenever each side can select five spanning rays per input with all twenty positions on that side distinct. The [two-sided count](round52/count/PROOF.md) allows arbitrary states and finite POVMs. Even with repetitions, at least one input in a counterexample has [at most seven directions after reduction](round52/repeats/PROOF.md), or four at marginal $I/3$. The unrestricted interval is still **16 to 45**. [Report](round52/README.md) · [Exact replay](round52/verify_all.sh)

**Round 53.** With four inputs on a qutrit, any finite POVMs and any shared state admit a classical response when each Bob input has at most three nonzero answers. Bob's dimension and input count are arbitrary. Thus projective two-qutrit strategies need **at least 25 question pairs** at every state. For unrestricted measurements the interval is **16 to 45**. [All-state proof](round53/triple/STATES.md) · [Repeated rays](round53/repeats/PROOF.md) · [Report](round53/README.md) · [Replay](round53/verify_all.sh)

**Round 54.** Any eight real qutrit POVMs have refined answers with every pair of unit directions at absolute inner product greater than $1/288$. This excludes 4×4 for real measurements on a real pure state with $287s_1\le289s_3$ for largest and smallest Schmidt amplitudes. It also gives a [complex perturbation bound](round54/README.md). The unrestricted minimum remains **16 to 45**. [Spherical theorem](round54/caps/PROOF.md) · [Conditioning test](round54/condition/PROOF.md) · [Replay](round54/verify_all.sh)

**Round 55.** For maximally entangled qutrits and projective measurements, 5×6 is excluded for every choice of complex bases. This raises the lower bound in that model from 30 to **35**. At arbitrary states the projective lower bound is 25. With arbitrary finite POVMs and states the interval remains **16 to 45**. [Report](round55/README.md) · [Proof](round55/six/PROOF.md) · [Exact replay](round55/verify_all.sh)

**Round 56.** Seven inputs also fail against five in the maximally entangled projective model. This raises its minimum to at least **36**. The unrestricted lower bound remains 16. [Report](round56/README.md) · [Proof](round56/seven/PROOF.md) · [Exact replay](round56/verify_all.sh)

**Round 57.** With maximally entangled qutrits, four inputs require at least twelve on the opposite side, for **arbitrary finite POVMs**. This raises the lower bound in that model to **25**. The exclusion extends to a small operator norm neighborhood. The unrestricted interval remains 16 to 45. [Report](round57/README.md) · [Proof](round57/four/PROOF.md) · [Exact replay](round57/verify_all.sh)

**Round 58.** A prescribed partial word on all but three inputs admits a completion if the hit ranges lie in one plane at maximal entanglement and Bob has at most three answers per input. This removes all 4,038 repeated-ray diagrams in the projective 5×8 search at maximal entanglement. [Report](round58/README.md) · [Proof and tolerances](round58/pin/PROOF.md) · [Exact replay](round58/verify_all.sh)

**Round 59.** At maximal entanglement, projective 5×8 requires a ray shared between the parties that is perpendicular to a ray from a different Alice basis. All 38 distinct surviving lists without such an incidence have integer contradictions. [Report](round59/README.md) · [Proof](round59/cross/PROOF.md) · [Full replay](round59/verify_all.sh)

**Round 60.** For arbitrary shared states and finite POVMs, on a side with four inputs the ranges of effects from two different inputs must have trivial intersection. The combined forbidden answers from any such pair of rank-one answers must span the opposite qutrit. Thus at 4×4 some input has at most four distinct directions after refinement and merging, without a separate assumption on repetitions. The unrestricted interval remains **16 to 45**. [Report](round60/README.md) · [Proof](round60/four/PROOF.md) · [Replay](round60/verify_all.sh)

**Round 61.** In unrestricted 4×4 every original nonzero effect must have rank one. Forced replies form a matching, and each player needs at least six words that cannot be blocked using any three of their four positions. New two-sided counts exclude further cases with three ternary inputs on each side or with at least four answers against at least five. The unrestricted interval remains **16 to 45**. [Report](round61/README.md) · [Joint equations](round61/joint/PROOF.md) · [Exact replay](round61/verify_all.sh)

**Round 62.** A four-input player whose effects are all real in one basis admits a deterministic response against arbitrary finite complex measurements at every shared state. At 4×4 with four distinct directions per input on both sides, a [nonreal trace on two inputs](round62/geometry/PAIRS.md) is necessary on each side. This round also excludes all such four-outcome strategies with every effect trace in $[0.742,0.758]$. A counterexample requires at least two orthogonal pairs of conditional rays and at least 45 joint zeros, rising to 57 without forced replies. The case with arbitrary weights is open. [Report](round62/README.md) · [Weight proof](round62/coupled/BALANCED.md) · [Exact replay](round62/verify_all.sh)

**Round 63.** The four-outcome 4×4 [solver](round63/joint/PROOF.md) enforces the complex amplitude equations, positive weights and common state across all 16 blocks. In any common answer phase choice a counterexample requires nonreal amplitude ratios in at least eight blocks, or eleven without forced replies. If all eight inputs contain a unit effect, at least four nonunit outcomes must force replies. The unrestricted search is undecided. The interval remains **16 to 45**. [Report](round63/README.md) · [Exact replay](round63/verify_all.sh)

**Round 64.** [Amplitude ratios](round64/ratios/PROOF.md) propagate across overlapping blocks. At 4×4 with four directions per input and no forced replies, at least 12 blocks retain nonreal amplitude ratios under simultaneous rephasing. Any two inputs against two have at most 21 hits. If every input has a unit effect, five profiles of plane-to-axis forced replies remain. The unrestricted interval remains **16 to 45**. [Report](round64/README.md) · [Exact replay](round64/verify_all.sh)

**Round 65.** The five remaining unit-effect profiles are excluded. At 4×4 there must be a three-direction input somewhere or a four-direction input on each side. For any four-input player the physical projectors in a rank-one refinement must span at least eight real dimensions. The unrestricted interval remains **16 to 45**. [Report](round65/README.md) · [Exact replay](round65/verify_all.sh)
