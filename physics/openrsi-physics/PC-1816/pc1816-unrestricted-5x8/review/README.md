# PC-1816 · Review after round two (2026-12-07)

The numerical review below preceded the exact proofs for Cabello’s nine bases, their coordinate-basis extension and the Hesse quadruple. [Updated results and next attack](STATUS_AND_PLAN.md)

An independent read of [RESULTS.md](../RESULTS.md) and [HANDOFF.md](../HANDOFF.md), followed by probes of what the rounds had not covered. This folder holds the probes and their logs.

**Bottom line.**
- The rounds' results held up under every re-check made here (§4), and "open" is the right status.
- Two families had never been run: four-basis configurations (§1), and fixed projective parties with 8–11 bases (§2). No game was found in either.
- The second family contains the closest approach to a target in the whole project. With Cabello's nine bases fixed, the fractional cover is exactly 4, which is the target for 9×4 = 36. A 4-setting cover fails only by an integrality argument.
- The cover is not a continuous function of the fixed bases (§3). That makes the first draft's "local search over Alice's unitaries" ill-posed, and the plan in HANDOFF.md §7 was reordered.

**Label.** Everything in §1–§3 is **numerical**: floating-point LP, SOCP and SDP, with incidences tested at 10⁻⁹. None of it has been through skeptics. The sweeps are exhaustive inside their stated families; the state scans are point samples.

Terms as in HANDOFF.md §2: a *word* picks one ray per setting of the fixed party; one POVM of the free party *excludes* a word when each of its effects is orthogonal to some ray of the word; W is the set of state marginals G at which every word can be excluded; T(m) = ⌊44/m⌋.

---

## 1. Four settings

RESULTS.md lists 4×10 and 4×11 as targets, but no round swept four-basis configurations with arbitrary POVMs for the other party.

**Library sweep** ([`w4_subsets.py`](w4_subsets.py), [`check_mub.py`](check_mub.py)).

| Library | Four-basis subsets | W empty | W nonempty |
|---|---|---|---|
| E57 | 7,315 | 7,311 | 4 |
| real2 | 14,950 | 14,950 | 0 |
| u12 | 766,480 | 766,464 | 16 |
| gauss2 | 1,215,450 | 1,215,450 | 0 |

- All 20 survivors are complete sets of four mutually unbiased bases, and each has I/3 in W.
- Round two gives the four MUBs a bound of 12 at G = I (exact) and W = {I/3} (numerical). So every library four-basis configuration is excluded for 4×10 and 4×11 at every state.
- For E57 and real2 most of this also follows exactly from round two: W of a sub-configuration is contained in W of the full one, and track N certified W = ∅ for nearly all five-basis configurations there.

**Is the MUB point isolated?** ([`w_random.py`](w_random.py), [`w_fourier_family.py`](w_fourier_family.py))

| Test | Configurations with W nonempty |
|---|---|
| Random rotation exp(iεH) of each of the four MUBs, ε = 10⁻¹, 10⁻², 10⁻³ | 0 of 40 at each ε |
| Standard basis + three Fourier phase copies diag(1, e^{ia}, e^{ib})·F, phases perturbed from the MUB values by 10⁻¹, 10⁻², 10⁻³ | 0 of 200 at each size |
| The same family with uniformly random phases | 0 of 3,000 |
| Haar-random four-tuples of bases | 0 of 2,000 |

**Conjecture.** For four projective measurements on a qutrit, W is nonempty only for a complete MUB set, at the maximally entangled state. A proof would close 4×10 and 4×11 for a projective four-setting party (HANDOFF.md, track R3-2).

## 2. A fixed party with 8–11 bases

The rounds always fixed the smaller party's bases. The problem is symmetric under swapping the parties; that computation is not, because the fixed party is projective and the free party is not. With m fixed bases the free party has T(m) settings: 5 for m = 8, and 4 for m = 9, 10, 11.

The natural first case is Cabello's own game read backwards: fix his nine Bob bases B(k, p) = {e_k, e_i + p·e_j, e_i − p·e_j}, with p ∈ {1, ω, ω²} and {i, j, k} = {0, 1, 2}. They are bases 1–9 of the E57 library. A word now has nine rays, so there are 19,683 words.

### 2.1 The nine bases at the maximally entangled state ([`swap9_at_I.py`](swap9_at_I.py))

- **Projective settings.** The free party has 13 maximal projective columns:
  - the standard basis, which excludes 19,491 words and leaves 192;
  - the twelve bases with all entries of modulus 1, which exclude 6,859 words each.

  Their LP value is 4 and their integer cover is 5. The 5 is Cabello's game: the standard basis and four of the twelve.
- **Arbitrary POVMs.** Column generation converges at once: no POVM column improves the LP. The fractional cover is exactly 4 = T(9).
- **Integrality.** The optimal dual puts weight on 11 words, in units of 1/14: 14, 3, 1, 9, 4, 1, 5, 8, 6, 3, 2 (total 56/14 = 4). Exactly 13 subsets of these words have weight 1 and can be excluded by one POVM. No four of them partition the 11 words. By complementary slackness ([`slack.py`](slack.py)) there is no 4-setting cover.

So the free party needs exactly 5 settings, and 9×4 is excluded at G = I only by integrality. In every other configuration of the project the fractional bound already exceeds the target.

### 2.2 The nine bases at other states

- **W** ([`w9_supports.py`](w9_supports.py), [`w9_grid.py`](w9_grid.py)). Every off-diagonal support of W is zero, so W contains only diagonal G. It is a two-parameter region around I/3; its extreme points have eigenvalues near (0.178, 0.411, 0.411) and (2/7, 2/7, 3/7). On a grid of step 0.02, 18 of 70 points lie in W. The extreme point (2/7, 2/7, 3/7), rounded to four decimals, already lies outside.
- **The G = I dual at other states** ([`swap9_states_dual.py`](swap9_states_dual.py)). The 11-word dual is tested at 25 states of W besides I/3, in every coordinate order (112 tests).
  - In 101 tests one POVM still excludes weight at most 1, and there is still no split into four tight sets. So no 4-setting cover exists at that state.
  - In 11 tests one POVM excludes more than 1 (up to 2). The dual is not valid there and says nothing.
  - Every one of the 25 states has at least one order of the first kind. The configuration is symmetric under coordinate permutations, so no 4-setting cover exists at any sampled state.
- **Covers** ([`swap9_states_cg.py`](swap9_states_cg.py), with round two's `fastcg.py`). At G ≠ I only the standard measurement survives among the projective columns, so the master starts at 193.

  | Schmidt probabilities | Fractional cover | Column generation |
  |---|---|---|
  | (1/3, 1/3, 1/3) | 4 | complete |
  | (0.30, 0.40, 0.30) | 22 | complete |
  | (0.40, 0.20, 0.40) | 39 | complete |
  | (0.29, 0.42, 0.29) | 40 | complete |
  | (0.38, 0.24, 0.38) | 40 | complete |
  | (0.42, 0.22, 0.36) | 58 | complete |
  | (0.41, 0.18, 0.41) | 75 | complete |
  | (0.33, 0.34, 0.33) | ≥ 10.5 (master 14.7) | stopped at 400 s |
  | (0.345, 0.31, 0.345) | ≥ 13 (master 24.7) | stopped at 400 s |
  | (0.36, 0.28, 0.36) | ≥ 18 (master 23.5) | stopped at 400 s |

  As with round two's Fourier configuration, the cover jumps as soon as G leaves I/3.

### 2.3 Fewer and more bases ([`fixed_cg.py`](fixed_cg.py), [`swap_supersets.py`](swap_supersets.py), [`swap11_classes.py`](swap11_classes.py))

All at G = I.

| Fixed party | Configurations | Fractional cover | Cover of size T(m)? |
|---|---|---|---|
| Eight of the nine | 1 class | 7 | no: 7 > 5 |
| The nine + one E57 basis | 13, in 2 classes | 4 | no |
| The nine + two E57 bases | 78, in 4 classes | 4 | no |

- **Symmetry** ([`swap_orbits.py`](swap_orbits.py)). The group generated by coordinate permutations, diagonal sixth-root phases and complex conjugation has order 432 and preserves the nine. It is transitive on the twelve unimodular bases. Pairs of extra bases fall into 4 classes, of sizes 12, 36, 12 and 18.
- **Ten bases.** All 13 were run. Twelve have no split of their dual support. The thirteenth (extra basis 17) has 4 splits with its dual, and each dies when extended to all words: 102, 42, 42 and 18 words fit no column ([`swap_extend.py`](swap_extend.py)). It is also equivalent to eleven of the others.
- **Eleven bases.** Twelve representatives were run: {0, 10} and {10, b} for b = 11…21.
  - Ten of the eleven that finished have no split, and they cover all four classes.
  - {10, 16} has 5 splits with its dual. It was not extended; five representatives of its class have none.
  - {10, 12} was stopped unfinished after an hour. {10, 14} is in the same class and has no split.

## 3. The cover is not continuous in the bases

([`perturb_cabello.py`](perturb_cabello.py), [`w_random.py`](w_random.py))

- Rotate one of Cabello's five Alice bases by exp(iεH) with ε = 10⁻³. Every word is still excludable at G = I, but the fractional cover goes from 9 to at least 23 (Farley bound; the master was at 36.5 after 45 iterations). At ε = 10⁻² the bound is 22 and the master 39.
- The reason is that the cover depends on incidences: special lines through three rays, and orthonormal triples of special lines. A generic rotation destroys them at any size.
- W is more robust. For Cabello's five it is nonempty after 40 of 40 random rotations of all bases by 10⁻², and empty after 40 of 40 by 10⁻¹.
- Random configurations have empty W: 2,000 of 2,000 Haar-random four-tuples, 600 of 600 five-tuples, 200 of 200 six-tuples and 59 of 60 seven-tuples.

So a local search that minimizes the cover over Alice's unitaries sees a cliff around every known configuration, and random starts are dead for m ≤ 6. HANDOFF.md, track R3-5, gives two formulations that are continuous.

## 4. Re-checks of the rounds' results

| Check | Outcome |
|---|---|
| `round2/fourier/uniform/verify_bp.py` on `bp_r020.json` (F2-1) | OK: cap 212, radius 1/5 |
| `round2/e57/unresolved/verify_e1.py` (E1) | all parts verified: at least 44, W = {I/3} |
| `round2/anystate/verify_wempty.py` on `wcerts.json` (N1) | 4,870 certificates verified |
| `round2/phasecopy/verify_certs.py` on `pairsW_target.json` (Z1) | OK: at least 8 at every state |
| `round2/state/constant/symbolic_checks.py` (K) | 33 checks passed |
| T5 proof (`round2/state/constant/results.json`, key `proof`) | steps 1–5 re-derived by hand: the frame identities, the two-vector lemma, the bathtub lemma, the slack budget 2s₃ − 2Δn_z, the bound κᵢ ≥ 1 + βᵢh_iz, Q = 2s₁(2s₁ + s₃)/T, and the vertex 2/(4k − 1). No gap. Step 6 (strictness at the boundary) was not re-checked. |
| 3×B for arbitrary POVMs | re-derived; see RESULTS.md §1. It uses only the Caves–Fuchs–Schack criterion and a Born-weighted average. |
| Citations arXiv:2611.36617, 2508.07335, 2604.26605 and OpenRSI issue #252 | all exist and match at abstract level; theorem numbers not checked |

## 5. Limits

- No exact certificates. The G = I result for the nine rests on floating-point SDP feasibility for subsets of 11 words; making it exact is small (HANDOFF.md, R3-1 step 1).
- The states of §2.2 are samples. No bound is shown over all of W.
- The extensions of §2.3 were run only at G = I, and only inside E57.
- Fixed parties with 8–11 bases that are unrelated to Cabello's nine have not been run at all.
- §1 covers projective four-setting parties from four libraries, plus random and perturbed ones. It says nothing about four POVMs with more than three outcomes.

## Files

| File | Role |
|---|---|
| `common.py` | paths, thread limits, E57 index names |
| `slack.py` | column generation with Farley bounds; the complementary-slackness test |
| `w4_subsets.py`, `check_mub.py` | §1 sweep |
| `w_random.py`, `w_fourier_family.py` | §1 rigidity probes, §3 random configurations |
| `swap9_at_I.py` | §2.1 |
| `w9_supports.py`, `w9_grid.py`, `swap9_states_dual.py`, `swap9_states_cg.py` | §2.2 |
| `fixed_cg.py`, `swap_supersets.py`, `swap11_classes.py`, `swap_orbits.py`, `swap_extend.py` | §2.3 |
| `perturb_cabello.py` | §3 |
| `results/` | logs and outputs of the runs reported above |

## Replay

`$PY` is a Python with NumPy, SciPy, CVXPY and Clarabel (HANDOFF.md §4). Run from this folder. Times are on the 36-core machine.

```
$PY -B w4_subsets.py e57 4 8            # 10 s;  real2: 18 s;  u12 with 14 processes: 10 min;  gauss2: 17 min
$PY -B check_mub.py e57 u12
$PY -B w_random.py                      # 25 s
$PY -B w_fourier_family.py              # 30 s
$PY -B swap9_at_I.py                    # 5 s
$PY -B w9_supports.py                   # 90 s
$PY -B w9_grid.py 10                    # 40 s
$PY -B swap9_states_dual.py 10          # 1 min
$PY -B swap9_states_cg.py 10            # 7 min
$PY -B fixed_cg.py 1,2,3,4,5,6,7,8      # 2 s
$PY -B swap_orbits.py
$PY -B swap_supersets.py 1 13           # 5 min
$PY -B swap11_classes.py 12             # 4 to 60+ min per configuration
$PY -B swap_extend.py 1,2,3,4,5,6,7,8,9,17   # 20 min
$PY -B perturb_cabello.py 1e-3 2 4      # 2.5 min
```

The outputs of the four slow runs (`w4_subsets.py` on u12 and gauss2, `swap_supersets.py`, `swap11_classes.py`) were produced by the same code before its output paths were made relative to this folder; the others were re-run from here.
