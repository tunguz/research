# PC-1816 · The unrestricted five-by-eight question

**Question.** Is there a two-qutrit nonlocal game with 5 Alice inputs and 8 Bob inputs (question product 40) that some quantum strategy wins perfectly and no classical strategy does? Alice's five measurements, the shared state and both parties' POVMs are all free.

**Answer from this session: still open.** No 5×8 game was found, and no impossibility proof covers the full continuum of strategies. What *is* established:

1. **The two existing fixed-Alice results are correct.** An independent re-implementation from the formulas, with exact arithmetic in Z[ω], reproduces every count and re-verifies both certificates. With Cabello's five Alice measurements, nine Bob settings are needed for every shared state and arbitrary Bob POVMs (§1).
2. **Structural facts for the unrestricted problem** (§2), proved here. These are reductions to pure states with rank-one effects, a four-type classification for the maximally entangled projective case, and a bound showing a 5×8 must use rays shared between Alice and Bob bases.
3. **No 5×8 exists inside large structured families** (§3–§4). There are about 27 million Alice choices (≈ 105,000 symmetry orbits) from six ray libraries, plus 55,000 closure-generated Alice configurations. For each, Bob ranges over *all* continuously oriented projective measurements. Only Cabello's configuration reaches 9. Every other configuration has fractional projective cover ≥ 12 in the Eisenstein and 12th-root families and ≥ 11 in the Gaussian family. In the real family the conservative bound dips lower only through "free" Bob bases that do not exist.

Of the 2,046 near-misses (projective LP ≤ 12.5), 1,642 were re-tested by column generation over *arbitrary Bob POVMs*: none has fractional POVM cover ≤ 8. Apart from Cabello's, the best is 10.5. 36 of them were tested for *arbitrary shared states* (the 33 with the smallest fractional POVM covers, plus three Eisenstein near-misses): 34 admit no perfect game at all under any state, one is certified to need more than 8 settings for every state, and the last is in §4.

These computations are numerical (floating-point orthogonality tests at 10⁻⁹ on algebraic vectors, HiGHS LP/MILP, Clarabel SDP). They are exhaustive inside the stated families, but they are search results, not exact certificates. A configuration outside these families could still give 5×8.

---

## 1. Audit of the prior work

| Check | Result |
|---|---|
| `pc1816-agent-kit/replay.py` | all 9 checks PASS (fixed state Φ₃: minimum 9, arbitrary Bob POVMs) |
| `pc1816-variable-state/replay.py` | all 7 checks PASS (any shared state: minimum 9) |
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
- E57 (1,2,3,4,5), (1,2,4,10,17), and 32 of the 33 configurations with the smallest fractional POVM covers: **W is empty**. Some Alice word cannot be excluded by any POVM under any state, so these configurations admit no perfect game for *any* number of Bob settings. This was cross-checked with a second solver (SCS), and at the maximally entangled state by an explicit dual matrix (Tr H = −1, plane eigenvalues ≥ 0.72).
- Real Cabello analogue (the only one of the 36 not settled): **undecided for arbitrary states.**
  - Its W is tiny: the sampled extreme points have purity ≤ 0.3336.
  - The fractional POVM cover is 10.5 at the maximally entangled state and stays at 10.5–12 at every one of the 17 sampled admissible states ([`state_probe.py`](search/state_probe.py)).
  - A single weighting valid for all of W has not yet been found. The cutting-plane loop ([`robust_any_state.py`](search/robust_any_state.py) `cut`) pools columns from all states. It pools columns from all states and, in the final version, warm-starts column generation at each found state from the pool. Across about 20 rounds in three runs the pooled bound stayed at exactly 10.5. Each round still found new word pairs that one POVM excludes at an admissible state with ‖3G − I‖ ≈ 0.008, and the fixed-state cover there was again 10.5. The run was stopped there. Log of the last run: `search/results/cutting_plane_real_analogue.log`.
  - No evidence points toward 8 for this configuration. A finished certificate for every state would need the loop to terminate, or an exact purity/ball argument like the variable-state kit's.
- Cabello's configuration itself is settled by the variable-state kit.

**Non-projective Alice.** The evaluator also accepts Alice POVMs of any size. I replaced each of Cabello's bases by each of the 291 positive four-outcome frames on its 69 special lines, or by the nine-outcome Hesse SIC. Every replacement makes things worse: fractional cover ≥ 14.8. ([`search/alice_frames_test.py`](search/alice_frames_test.py))

**Exploratory tools not used for conclusions.** [`search/h_evaluator.py`](search/h_evaluator.py) and [`search/state_scan.py`](search/state_scan.py) give an exact projective-Bob case split for a fixed non-maximal state and enumerate candidate states from pairs of strong Bob triples. On Cabello's configuration this produced tens of thousands of candidate states and did not scale, so it was stopped. The variable-state kit already settles that configuration. `evaluator.any_state_masks` is the per-setting-G relaxation that §2.4 shows is too weak.

## 5. What remains open

A complete answer needs a classification of realizable configurations. One route is the Kochen–Specker programme (SAT over orthogonality structures plus Gröbner or numerical-algebraic embeddability). For the maximally entangled projective case §2.2–2.3 cut that space down considerably, but the relaxation in §2.4 shows the embeddability step is unavoidable. General states and POVMs add a positive-definite metric on one side and frames on both. Positive evidence would be a configuration outside all the families above. These computations suggest it would have to be quite different from Cabello's, since every structured relative tested is far from 8.

**Follow-up: configurations designed for non-maximal states** ([`nonmax/`](nonmax/README.md)). The searches above select Alice configurations at G = I. `nonmax/` instead searches configurations built *for* a general state. In the steering picture, Alice's steered vectors of one setting are K-orthonormal (K = G⁻¹), and the new resource is orthogonality between steered vectors of *different* settings. It finds no game.
- Combinatorics alone allows 3-setting covers.
- Every candidate tested is unrealizable with a Schmidt-rank-3 state. The obstructions are positivity of powers of K, several proved exactly.
- The realizable configurations grown there leave Alice words that no Bob POVM can exclude at their state.
- Within its model (Bob measures in bases of steered states, exclusions through cross-setting orthogonality), a 4×11 game is ruled out (UNSAT, conditional on numerically established obstructions). The 5×8 run did not converge.
- Exact side result: a pure state whose largest Schmidt probability exceeds 4 times each of the others supports no pseudo-telepathy game at all.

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
