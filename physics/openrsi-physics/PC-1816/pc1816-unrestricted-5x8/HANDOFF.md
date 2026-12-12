# PC-1816 · Handoff for the next agent (written 2026-12-07, revised the same day after a review)

**Latest update, 7 December.** The all-state proofs for Cabello’s nine bases, the nine plus the coordinate basis, and the four Hesse bases are complete. The Hesse quadruple is also locally isolated. Start with the remaining ten-basis Fourier extension. The earlier round-three proposal below records the background and tools. [Current assessment and plan](review/STATUS_AND_PLAN.md) · [Consolidated results](RESULTS.md)

## 1. The problem and the goal

- **Problem.** Find the least question product |X|·|Y| of a nonlocal game that two qutrits win perfectly with some quantum strategy (any shared state, any finite POVMs) and that no classical strategy wins perfectly. The record is 45, Cabello's 5×9.
- **Sources.** The problem statement is [../pc1816-research-prompt.txt](../pc1816-research-prompt.txt). The fixed-Alice kits are `../pc1816-agent-kit/` (maximally entangled state) and `../pc1816-variable-state/` (any state).
- **Goal.** Either construct a game with product ≤ 44, or prove that none exists for a target shape. The shapes are 5×8, 6×7, 7×6, 4×10 and 4×11, in either orientation; 3×14 is closed (RESULTS.md §1).
- **Status.** Open. Four rounds of work have excluded large structured families but cover neither the general problem nor any target shape. The first was the original search ([README.md](README.md), with [nonmax/](nonmax/README.md)), then the [follow-up](followup/README.md), [round one](attack/README.md) and [round two](round2/README.md).
- **Review.** A [review](review/README.md) after round two re-ran the main exact verifiers and re-derived two proofs, all without finding a fault. It also found two families that no round had run: four-basis configurations, and fixed parties with 8–11 bases. The second contains the closest approach to a target so far. The review reordered the plan in §7 accordingly.

## 2. Concepts you need

- **Reduction.** Use pure states and rank-one effects.
  - Alice's settings are orthonormal bases; their rays are her "steered rays".
  - A Bob setting is a POVM resolving a common positive-definite marginal G (G = I/3, up to normalization, is the maximally entangled state).
  - An effect v *excludes* an Alice word (one ray per Alice setting) iff v is orthogonal to some ray of the word. A Bob setting excludes a word iff every one of its effects does.
  - A game exists iff some G and some B settings exclude every word.
- **Fixed-Alice model.**
  - For a word set T, one Bob setting can exclude T at G iff G ∈ C(T): the cone of lines hitting all words of T, plus PSD(a⊥) for rays a common to T.
  - W is the set of G at which every single word is excludable. W = ∅ means no game at any state with any number of Bob settings.
  - A lower bound on Bob settings at G comes from the fractional cover (LP with column generation, Farley bounds). It also comes from pairwise-incompatible word cliques: a Hermitian H with tr(HG) < 0 that is ≥ 0 on the pair's lines and planes.
  - To make a bound hold at every state, add single-word duals H_w ∈ K(w)* so that H + Σ H_w ≺ 0 (round two's "any-state" certificates).
  - "Alice" here means the party whose projective bases are fixed. It can be the larger party: with m fixed bases the free party must manage with T(m) = ⌊44/m⌋ settings, so m = 8 needs 5 and m = 9, 10, 11 need 4.
  - A fractional cover equal to T(m) is not an exclusion. Then test for a cover of exactly that size by complementary slackness (`review/slack.py`): the T(m) columns would have to split the support of an optimal dual into sets of weight exactly 1, each excludable by one POVM.
- **Steered-basis model** ([nonmax/](nonmax/README.md)). Alice's settings are K-orthonormal bases (K = G⁻¹). The new resource is G-orthogonality *across* settings, and Bob measures bases of steered states (types T1/T2/T3). SAT plus realizability (metric-power closure, Positivstellensatz certificates) decides candidates. The model does **not** include Bob vectors on special lines, which is how Cabello's and Titov's games work.
- **State conditions.** With Schmidt amplitudes s₁ ≥ s₂ ≥ s₃:
  - (i) s₁ < s₂ + s₃;
  - (ii) s₁ < m·s₃, with m = |X| + |Y|;
  - T5: s₁(2s₁ + s₃) < k(s₁ − s₂ + s₃)(s₁ + s₂ + s₃), with k = min(|X|, |Y|).

  `round2/state/constant/core.py` has `admissible(g, k)`, which tests a spectrum against all three.
- **Labels.** Every claim carries one of: exact (proof or exact-arithmetic certificate), numerical, negative search, literature. Never let a numerical result be reported as exact.

## 3. Where things are

| Folder | Content |
|---|---|
| `search/`, `audit/` | original library searches (projective Bob, POVM column generation, W maps) and an independent audit of the kits |
| `nonmax/` | steered-basis model: `graph_sat.py`, `real3.py` realizer, CEGAR loops |
| `followup/` | real analogue exact 11, the two state conditions, Eisenstein two-sided library. **Do not modify** (SHA256SUMS-covered). |
| `attack/` | round one, tracks A1–C3: state region, B1's exact certificate engine `exact/certify/exact_engine.py` and checker `check_certificates.py`, 4×11 DRAT proofs, family scans |
| `round2/` | round two, tracks F1, F2, F3, Z, E1, E2, N, M1, M2, K, L. Each track folder has a `results.json`; reports are in `round2/reports/`, skeptics' code in `round2/verify/` |
| `review/` | the review after round two: numerical probes of four-basis configurations, of fixed parties with 8–11 bases, and of how the cover and W react to perturbed bases. Logs are in `review/results/`. Nothing in it has been through skeptics. |

Key reusable tools from round two:
- Exact verifiers that use only the standard library:
  - `round2/fourier/uniform/verify_ball.py`, `verify_bp.py`, `verify_cuts.py` (Q(ω) separators, ball certificates, cuts);
  - `round2/e57/unresolved/verify_e1.py` (pair/triple certificates, the W = {I/3} construction);
  - `round2/anystate/verify_wempty.py` (W-emptiness);
  - `round2/phasecopy/verify_certs.py`.
- Search engines:
  - `round2/fourier/landscape/gf_bb5.py` (orbital branch and bound over W_A) and `verify_uniform.py` (tree replay);
  - `round2/anystate/robust_cg.py` (column generation valid over an outer approximation W″ of W);
  - `round2/e57/seven/clique_anystate*.py` and `round2/phasecopy/wgraph.py` (cliques that persist over W);
  - `round2/e57/unresolved/core.py` (pricing engine) and `make_cert_W.py` (exact W = {I/3} certificates);
  - `round2/steered/exact5x8/closure_enc.py` with `check_closure_cnf.py` (closure-in-CNF and its checker);
  - `round2/steered/coincident/cmodel.py` (M2's coincident-ray model).

From the review (all numerical):
- `review/slack.py`: column generation with Farley bounds, and the complementary-slackness integrality test.
- `review/swap_supersets.py` and `review/swap_extend.py`: a fixed party made of Cabello's nine bases plus extra library bases, and the extension of a candidate split to all words.
- `review/swap9_states_cg.py`: covers at non-maximally entangled states with `round2/anystate/fastcg.py`, seeded only with columns attainable at that state.
- `review/w4_subsets.py`: W for every k-basis subset of a library.

## 4. Environment

- **Machine.** A Mac with 36 cores. Other long jobs may be running; leave processes you did not start alone (in particular anything under `~/Programming/Ising3D`).
- **Python.** Round two used a scratch virtualenv that may be gone (it was still there for the review on 2026-12-07): `/private/tmp/claude-501/s/047177606681/scratchpad/venv`. That is Python 3.13 with numpy 2.5, scipy 1.18, cvxpy 1.9 (Clarabel 0.11, SCS 3.3, OSQP), highspy 1.16, python-sat 1.9.dev, sympy 1.14, networkx 3.7, mpmath. Recreate an equivalent environment if needed; ask the user before installing packages.
  - Several scripts default to that path through `PY=${PY:-...}`. Set `PY` explicitly.
  - Exact verifiers run on the system `python3` (3.9) with only the standard library.
- **Tools.** No `drat-trim`. DRAT proofs are checked with `drup_check` (compiled from `attack/exact/cegar4x11/drup_check.c` or `round2/steered/exact5x8/drup_check.c`) and an independent RUP checker (`indep_rup.py`, or `attack/verify/B2/C1-independent/myrup.c`).
- **Regeneration.** Bulk files (CNFs, DRAT proofs, checkpoints) are git-ignored and regenerate deterministically; see each folder's `.gitignore` and `verify_all.sh`.

## 5. Ground rules

- **Gated material.** Do not read anything under `../private-bench/`, and do not run the gated official checker or copy any of its code into this repository.
- **Protected files.** Do not modify `followup/` (SHA256SUMS-covered) or `nonmax/results/cegar_*.json`.
- **Git.** Do not commit or push unless the user asks. `attack/`, `followup/`, `round2/`, `review/`, `RESULTS.md` and `HANDOFF.md` are currently untracked; `README.md` and `nonmax/README.md` have uncommitted edits.
- **Downloads.** No downloads or package installs without the user's permission.
- **Process.** Every claim gets a label and an independent check before it is reported. A track claims, then two skeptics with different lenses (logic, independent re-implementation, stress, coverage) try to refute it, then a final critic. Exact certificates need a standard-library verifier and negative controls (mutated certificates must be rejected).
- **Write-up.** Use a skeptic's corrected statement when a claim is marked overstated. Re-run exact verifiers yourself before writing.
- **Constructions.** Any claimed game with product < 45 must be checked in exact arithmetic: the quantum strategy wins with probability 1, and an exhaustive or exact classical search finds no perfect deterministic strategy. Only then report it.
- **Positive controls.** Before reporting that a search found nothing, show that the same pipeline finds a known game when its bound is relaxed: Cabello's 5×9, Titov's 4×12 or the real 5×11. The steered-basis model cannot do this, because it contains none of the three.

## 6. Known pitfalls

- **Float SDP decisions.** Floating-point SDP infeasibility decisions are not proofs. Margins can be tiny (F1's W_A distances go down to about 1e-5), so round with care and always verify exactly.
- **Cover values.** Restricted-master LP values seeded with singleton columns can look like covers when the true cover is infinite (W = ∅). Round one fell for this.
- **Seeds at other states.** The same trap applies to projective columns away from G = I. An orthonormal basis resolves I, not G, so the G = I projective columns are usually unattainable at another state. `search/povm_check.column_generation(alice, G=...)` seeds with them regardless, so its value can sit far below the true cover. The review's first state scan did exactly this: it returned 4 for the nine bases at states where the cover is above 20. Check that the point lies in W, seed only with columns that are feasible at G (`fastcg.run_cg(..., filter_seeds=True)`), and expect the master to start high.
- **The cover is not continuous in the bases.** Rotating one of Cabello's five bases by 10⁻³ raises the cover from 9 to at least 23, although every word stays excludable. A local search on the cover sees a cliff. W-nonemptiness is the continuous part: it survives rotations of 10⁻² for Cabello's five, and it was lost at every random rotation tried for the four MUBs, down to 10⁻³.
- **Bound equal to target.** For Cabello's nine bases the fractional cover is exactly 4 = T(9), at G = I. The LP alone then decides nothing; use the slackness test of §2.
- **Optimal duals are not unique.** The slackness test can leave candidate splits for one dual and none for another dual of an equivalent configuration. When splits remain, extend them to all words (`review/swap_extend.py`), or use the configuration's symmetry class.
- **Locality of the cover.** Covers can drop on lower-dimensional strata (at I/3 the Fourier configuration needs 7, nearby points at least 10). Point sampling cannot exclude isolated low points.
- **Region-dependent code.** The old realizability box g_max/g_min ≤ 676 ignores condition (i) and T5. Obstructions that only appear as G degenerates may lie outside the admissible region; use `core.admissible`.
- **Two coincident-ray models.** M1's and M2's coincident-ray models differ, and neither is known to contain the other. State each result for its own model.
- **Critic issue numbers.** The workflow JSON numbers critic issues from 0; `round2/reports/critic.md` numbers them from 1.

---

## 7. Proposed round three (revised after the review)

Tracks are in order of priority. R3-1 to R3-3 are new. R3-4 to R3-7 carry over from the first draft of this plan, whose letters are given in brackets. Each track lists its inputs, method and done criterion.

Why the order changed:
- The first draft put four of its five tracks on making existing negative results exact or complete. Most of those configurations are already closed numerically, and none of that work can change the answer.
- Its one search track proposed a local search on the cover over Alice's unitaries. The cover is not continuous in the bases (§6), so that search is ill-posed as written.
- The review found two families that had never been run, and one of them holds the only configuration whose bound touches its target.

### R3-1 · A fixed party with 8–11 bases
- **Goal.** Decide 8×5, 9×4, 10×4 and 11×4 when the larger party is projective and taken from the libraries.
- **What is known (numerical, [review](review/README.md)).**
  - Cabello's nine bases {e_k, e_i ± p·e_j} at G = I: fractional cover exactly 4 = T(9). Projective settings need 5. No 4-setting cover exists, by the slackness test on an 11-word dual.
  - The same holds at G = I for the nine plus one or two more E57 bases: all 13 ten-basis and all 78 eleven-basis configurations (two and four symmetry classes).
  - Eight of the nine have fractional cover 7, so they are out for 8×5.
  - W of the nine is a two-parameter set of diagonal G. At each of 25 sampled states in it there is no 4-setting cover either: in at least one coordinate order the G = I dual is still valid there and still admits no split. Where column generation was run to the end, the cover away from I/3 is far above 4. No bound has been shown for all of W.
- **Method:**
  1. **Make the nine exact at G = I.** The dual has 11 words with weights in units of 1/14. Find exact Q(ω) separators for the minimal word sets of weight above 1, and for the weight-1 sets that are not excludable. The no-split step is then combinatorial. Each separator H has Tr H < 0, so the certificate also holds wherever Tr(HG) < 0 for all of them: an explicit neighbourhood of I/3, as F2's ball was for the Fourier seven.
  2. **Close the rest of W for the nine.** The samples suggest that step 1's separators, together with their images under coordinate permutations, already cover all of W. W is a planar region and the separators are linear in G, so this is a finite exact check. Where it fails, run robust column generation (`round2/anystate/robust_cg.py`) with target above 4; the margin is wide there.
  3. **Other states for the ten- and eleven-basis extensions.** Their W contains the nine's. Repeat steps 1–2 for one representative per symmetry class (`review/swap_orbits.py`).
  4. **Sweep the libraries.** All 8-basis orbits of E57 against 5 settings, then 9-, 10- and 11-basis orbits against 4; then u12, gauss2 and real2. Seeds worth running first: the nine bases of the real 5×11 game, and supersets of the configurations that survived at seven bases.
     - There is no monotone shortcut. More fixed bases can only lower the cover and enlarge W, so nothing follows from the smaller sweeps.
     - Words number 3^m: 6,561 to 177,147. The G = I engine took from 4 to more than 40 minutes per eleven-basis configuration. Stop column generation as soon as the Farley bound exceeds T(m), and use orbit representatives.
     - When the fractional cover equals T(m), run the slackness test; if splits remain, run `review/swap_extend.py` or change the dual.
- **Done when** every configuration is excluded with a label, or a candidate cover has gone through the exact checks of §5.

### R3-2 · Four settings: the MUB point [includes the first item of B]
- **Goal.** Close 4×10 and 4×11 for a projective four-setting party, as a theorem.
- **What is known (numerical, review).** Among the 2,004,195 four-basis subsets of the four libraries, W is empty for all but the 20 complete MUB sets. W is also empty for every perturbation of the MUB set that was tried and for every random four-tuple.
- **Method:**
  1. **Exact W = {I/3} for the four MUBs,** with E1's construction (`round2/e57/unresolved/make_cert_W.py`): tight traceless single-word duals, PSD on the word's planes, summing to zero with positive weights and spanning the traceless space. With Z's exact bound of 12 at G = I, this makes "four MUBs need at least 12 at every state" exact, and Titov's 4×12 game shows that 12 suffice.
  2. **Test the rigidity conjecture numerically.** Define τ = min over G and G_w of max_w ‖G − G_w‖_F, with Tr G = 1 and G_w ∈ K(w), Tr G_w = 1, for every word w. It is the value of one SOCP built from track N's blocks, it is zero exactly when W is nonempty, and it varies continuously with the bases. Minimize τ over four arbitrary unitaries from many starts. Every zero that is not a MUB set is a new four-setting candidate; if none appears, the conjecture stands.
  3. **Prove it.** The three-setting argument in RESULTS.md §1 is the model: a quantity that is ≤ 0 for every excludable word, and whose Born-weighted average is ≥ 0 with equality only at the MUBs. W = {I/3} at the MUB point is what such an identity would predict.
  4. **Alice POVMs.** Repeat steps 2–3 for four rank-one POVMs with more than three outcomes. Without this the result covers only a projective four-setting party.
- **Done when** step 1 has a verified certificate and step 2 reports its search space and outcome. Step 3 is open-ended.

### R3-3 · Both parties projective at the maximally entangled state
- **Goal.** Prove that no 5×8, 6×7 or 7×6 game exists with projective measurements on both sides at Φ₃, or find one. Then 4×10 and 4×11.
- **Why.**
  - The record lives in this class, and a SAT model of orthogonality graphs is complete for it. The steered-basis model is complete for no class of strategies.
  - Cabello's 5×9 is a positive control.
  - A game of one of these shapes would be a bipartite Kochen–Specker set with 13 bases; Cabello conjectures that 14 is the minimum (literature, round two §8). The result would stand on its own.
- **Inputs:**
  - `search/sat_proj.py`: the orthogonality encoding, satisfiable for 5×8 in under a second, so realizability decides everything;
  - main README §2.2–2.3: the four relation types of two bases, and the need for shared rays;
  - `nonmax/symbreak.py`, `nonmax/embed.py` and `nonmax/real3.py` for symmetry breaking, lazy blocking and realization;
  - B1's certificate engine (`attack/exact/certify/exact_engine.py`) and the DRAT checkers.
- **Method.** A counterexample-guided loop, as in `nonmax/cegar.py` but at G = I: SAT proposal, realization in C³, minimal unrealizable core, exact certificate for the core, blocking. First relax the bound to 5×9 and check that the loop finds Cabello's game.
- **Done when** each shape has a DRAT-checked UNSAT proof in which every blocked graph has an exact certificate, or a realized candidate.

### R3-4 · Any-state screen of the open lists [was C]
- **Goal.** Find out whether any open configuration is a real candidate at a non-maximally entangled state, before certifying anything.
- **Lists (in order):**
  1. 31 E57 seven-basis orbits that are dead at G = I with W nonempty and missing I/3 (from `round2/anystate/results/classify_e57_seven*.jsonl`; nothing has been computed on their W).
  2. 11 Z6c classes that are dead at I with W not containing I/3 (`round2/phasecopy/results.json`, classes 25, 30, 36, 49, 51, 96, 97, 100, 111, 113, 114).
  3. mubF6_s5:000|001|002|004|010 (target: at least 8 at every state).
  4. The other 22 larger-W Fourier orbits.
  5. 46 E57 seven-basis orbits that survive at G = I (key `alive_W_larger_without_anystate_exclusion` in `round2/e57/seven/results.json`; W-persistent cliques there reached only 2–6).
  6. 12 Z6c classes that survive at I.
- **Method.**
  - For lists 1 and 2, first compute the minimum cover over W numerically: map W by support functions, then run column generation at sampled points with seeds that are attainable there (§6).
  - Certify exactly only what comes close to T(m). For the rest, any-state cliques (`clique_anystate*.py`, `wgraph.py`) or robust column generation over W″ (`robust_cg.py`) are enough.
  - Where both stall, cover W by small regions with exact cuts, as F2 did.
- **Done when** every list item is excluded at every state with a label, or reported with the state and cover that defeats the bound.

### R3-5 · Search beyond the libraries [was E]
- **Goal.** Look for a game outside every family tested so far.
- **Directions:**
  1. **A continuous search that is well posed.** Do not minimize the cover over Alice's unitaries. Two alternatives, both untested:
     - Explore the configurations with nonempty W, using τ from R3-2 for m = 5, 6, 7. Random starts are useless on their own (W was empty for 600 of 600 random five-tuples), so start from the known configurations and move along τ = 0.
     - Search jointly over the state and both parties' measurements with an objective that is continuous and vanishes exactly on games, for example L = max over Alice words w of min over Bob settings y of max over Bob outcomes b of min over x of p(w_x, b | x, y). Run the positive controls of §5 first, from perturbed and from random starts.
  2. **Alice POVMs with more than three outcomes.** Extend the W and cover machinery so that words pick one POVM ray per setting. Round one tried only frame substitutions into Cabello's configuration. Any statement about a shape in general needs this.
  3. **Special-line Bob vectors in the SAT model.** Add Bob vectors orthogonal to two steered rays as unknowns; `nonmax/real3.py` already supports line vectors. R3-3 is the G = I case of this and should come first.
- **Done when** each direction reports its search space, its best configuration and its labelled bounds. Any game below 45 goes through the exact checks of §5 before it is reported.

### R3-6 · Exactness upgrades, deferred [was A, the rest of B, and D]

These turn numerical exclusions into exact ones. They cannot change the answer, so run them only when the exact catalogue itself is the deliverable.

**(a) The seven-basis Fourier configuration at every state.**
- **Goal.** No game with ≤ 6 Bob settings for mubF6_s6:000|001|002|003|004|005 at any state, exactly.
- **Inputs:**
  - F1's group-invariant weights (31/696, 31/522, 1/72, 19/1044 on four word orbits, total 7);
  - the branch-and-bound records `round2/fourier/landscape/gf_bb5_{tau1,status,dist}.json` and their `.nomeet.jsonl` (the pruned word sets);
  - the stress skeptic's float dual certificates in `round2/verify/F1/F1-1-stress/dualcert_*.json`;
  - F2's exact cuts and ball certificate in `round2/fourier/uniform/cert/` (`exact_cuts_c1.json`, `bp_r020.json`).
- **Method:**
  1. Re-run F1's branch and bound over F2's exact outer polytope W′ (552 cuts) instead of W_A. If the weights hold there, W′ supplies an exact outer region (critic issue 7).
  2. Round each pruning decision at threshold 7/6 into an exact Q(ω) separator: H ≥ 0 on the set's generators, and −H − δI in the sum of the cones K(w)* (or a cut combination over W′). There are about 2,631 decisions in 854 orbits.
  3. Use symmetry: certify one representative per orbit of the order-72 group.
  4. If margins are too thin, split: F2's exact certificate already covers ‖3G − I‖_F ≤ 1/5, so certify only the shell.
- **Done when** a standard-library verifier replays the tree with exact separators, rejects mutated certificates, and two skeptics confirm.

**(b) The other W = {I/3} configurations.**
- F3's five configurations (`round2/fourier/family/results.json`) and N's 15 besides E1's orbit (`round2/anystate/results/results.json`). The four MUBs are in R3-2.
- **Method.** As R3-2 step 1, over each configuration's number field (Q(ω), Q(i), Q(ζ₁₂)). Also give an exact excluding POVM for every word at G = I, and an exact G = I bound above T(m) where one is still numerical.

**(c) The steered-basis 5×8 on the admissible region.**
- The model contains none of the known games, so even a full UNSAT says little about 5×8. Prefer R3-3.
- **Inputs:**
  - M1's 141 provisional cores (`round2/steered/exact5x8/prov_cores.json`, `state_5x8_final.json`);
  - M2's 260 provisional blocks (`round2/steered/coincident/runs/P5B8_branchC_final.json`, `certs/open_attack/`);
  - B1's Positivstellensatz engine (`attack/exact/certify/exact_engine.py`);
  - `round2/state/constant/core.py`.
- **Method:**
  1. Re-test each provisional core for realizability only on the region where (i) and T5 hold. The critic found every near-miss outside it.
  2. Certify the cores with region constraints as additional Positivstellensatz premises: g₁ ≤ g₂ + g₃ or (g₁ − g₂ − g₃)² < 4g₂g₃, and g₁/g₃ < 361/4.
  3. Add a checked expansion schema to `closure_enc.py` and `check_closure_cnf.py`: one 5×8 witness already falls to a single expansion step.
  4. Merge M2's 23 algebraic certificates, and cross-test the M1 and M2 coincident-ray encodings on random assignments.
- **Done when** a DRAT-checked UNSAT proof exists in which every blocked graph has an exact certificate valid on the admissible region, or a candidate is realized.

### R3-7 · Bookkeeping and review [was F]
- Put the review's results through the usual process. They are numerical and have had no skeptics.
- Feed T5 and condition (i) into the region-dependent code: `attack/state/cores/region_real.py`, the M1 and M2 realizability boxes, and the C-track state scans.
- Get a human review of track K's proof of T5 and of constant 1 (`round2/state/constant/results.json`, key `proof`) before any public claim. The review re-derived steps 1–5; step 6, the strict boundary case, is unchecked.
- Read the cited theorems themselves. The review confirmed four citations only at abstract level. Titov's constant no longer matters for 3×B (RESULTS.md §1).
- Write `round3/README.md` and the per-track reports, keeping the round-two format, and update [RESULTS.md](RESULTS.md).

### Suggested organization and budget

- Run R3-1 and R3-2 first, in parallel. Both are cheap to start, and R3-1 steps 1–2 and R3-2 step 1 are small exact jobs with existing tools.
- Run R3-3 as a long-running track, and R3-4's numerical screen beside it.
- R3-5 needs design work before compute. R3-6 waits. R3-7 runs last.
- Each track gets two skeptics per claim and a final critic, as in round two.
- Per-track caps of about 3–4 hours of wall time and about 4 processes kept the 36-core machine responsive in round two. The review's sweeps used 8–14 processes for up to 40 minutes without trouble.
