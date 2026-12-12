# PC-1816 · Round three execution report (7 December 2026)

Executed all three tracks from [`review/STATUS_AND_PLAN.md`](../review/STATUS_AND_PLAN.md).

**Bottom line.**
- **Track 1 (CLOSED — exact).** All **five remaining E57 extension classes** of Cabello’s nine bases — the ten-basis Fourier class (12 configurations) and all four eleven-basis classes (78 configurations) — have **exact minimum 5 opposing settings** over **all shared two-qutrit states** (pure or mixed, including rank-deficient marginals) and **arbitrary finite complex POVMs**. Together with Cabello’s nine bases and their coordinate-basis extension, all **92** configurations (`1 + 13 + 78`) require exact minimum **5** (ruling out every `10×4 = 40` and `11×4 = 44` game in this family). Verified independently in pure standard-library Python over two separate rings (`Z[√-3]` and `Z[ω]`), with 36 negative-control mutations rejected.
- **Track 2 (13-setting projective search — mixed exact lemma + negative search).** Passed the `5×9` Cabello positive control through both the enhanced SAT encoding (adding the exact 3×3 unitary 2-zero rule) and the analytic-Jacobian `ℂ³` realizer (recovered from random start with residual `3.69e-31`, `0/243` surviving words). Proved an **exact 4-basis, 10-ray sum-of-squares lemma** in `ℂ³` (17 strictly positive even monomials over `ℤ[i]`) and used it to give an **exact `ℂ³`-unrealizability proof** (allowing vertex collapse) for a 15-vertex, 27-edge, 6-triangle core found by `6×7` CEGAR. Bounded CEGAR runs generated 42 `5×8` patterns (15 blocked immediately by the exact 4-basis lemma, 27 LM failures with `min_cost = 0.718`) and 31 `6×7` patterns (1 exact 4-basis block, 30 LM failures with `min_cost = 0.687`), with 0 realized or unresolved candidates. Both shapes remain open globally.
- **Track 3 (Four-setting search outside Hesse — negative search + numerical control).** Built an exact Riemannian subgradient optimizer for `τ = min_{G, G_w} max_w ‖G − G_w‖_F` (validated against finite differences to `1.35e-6`). It recovered the Hesse MUB quadruple from `8/8` perturbed controls (`ε = 0.05, 0.15`), **`2/36` Haar-random `SU(3)³` starts** (`3/36` after extended/kicked refinement), and **`13/24` complex-Hadamard starts** (`14/24` after refinement). No disconnected zero was found across 240 projective optimizations (every remaining non-Hesse endpoint stayed at `τ ≥ 0.0298`). Guarded genuinely non-projective 4-setting rank-one POVMs (`min_w ≥ 0.15`, `max_ov ≤ 0.85`, completeness `≤ 1.5e-15`) all stayed at `τ ≥ 0.0378` (3 Hesse MUBs + 9-outcome Hesse SIC gave `τ = 0.0772`). Reversed Titov control (12 four-outcome Hesse POVMs) verified exact (`0` surviving words across `4¹²`); furthermore, `k = 11` and `k = 12` both numerically satisfy `W = {I/3}`, with `k = 11` needing 5 settings at `I/3` (5-word pairwise-incompatible clique; attained by the 4 Hesse MUBs plus the dropped 12th POVM) and `0/26` sampled subsets having `I/3 ∈ W` for each `k ∈ {4..10}`.

The global minimum question product for PC-1816 remains **open** (record: Cabello’s `5×9 = 45`).

---

## 1. Track 1 · All 10- and 11-basis E57 extensions of Cabello’s nine bases (`exact`)

### 1.1 Marginal regions `W` (`numerical` characterization)

In `NINE = [1..9]`, grouping the bases by shared coordinate axis collapses all `3⁹ = 19,683` words to `9³ = 729` inclusion-minimal ray sets (`217` when basis `0` is added, `2,187` for `10_F`, `651` for `11_0F`, and `6,561` for each two-Fourier extension). Unlike `NINE` and `NINE + [0]` (which force diagonal `G`), adding any Fourier basis opens all six off-diagonal directions slightly:

| Class representative | Orbit size | Min ray sets | `max \|Re G_ij\|` | `max \|Im G_ij\|` | `[min G_ii, max G_ii]` |
|---|---:|---:|---:|---:|---|
| `NINE` | 1 | 729 | 0.0000 | 0.0000 | `[0.1784, 0.4286]` |
| `NINE + [0]` | 1 | 217 | 0.0000 | 0.0000 | `[0.1784, 0.4286]` |
| `NINE + [10]` (`10_F`) | 12 | 2,187 | 0.0780 | 0.0747 | `[0.1784, 0.4286]` |
| `NINE + [0, 10]` (`11_0F`) | 12 | 651 | 0.0780 | 0.0747 | `[0.1784, 0.4286]` |
| `NINE + [10, 11]` | 36 | 6,561 | 0.0947 | 0.1000 | `[0.1779, 0.4286]` |
| `NINE + [10, 12]` | 12 | 6,561 | 0.0956 | 0.0975 | `[0.1784, 0.4286]` |
| `NINE + [10, 13]` | 18 | 6,561 | 0.0972 | 0.1031 | `[0.1706, 0.4417]` |

Note that `10_F` and `11_0F` share identical support values across all 18 tested coordinate/Gell-Mann directions.

### 1.2 Exact all-state proof mechanism (`exact`)

For any fixed configuration `idx`, any shared two-qutrit state (pure or mixed, including rank-deficient states) induces a single trace-one PSD marginal `G = ρ_Aᵀ ⪰ 0` (`Tr G = 1`) in steered coordinates. Since `G432` contains complex conjugation and preserves `NINE`, the result holds identically whether `idx` is read as steered rays or Alice’s projectors.

1. **Exact single-word cuts.** For every word `w`, excludability implies `G ∈ K(w) = ∑_{a ∈ w} PSD(a⊥)`, so any Hermitian matrix `L` that is PSD on `a⊥` for every `a ∈ w` satisfies `Tr(L G) ≥ 0`.
2. **Exact stabilizer Voronoi fundamental domain (used for the three two-Fourier 11-basis classes).** For any integer Hermitian matrix `F` over `Z[√-3]`, the finite stabilizer subgroup `H = Stab_{G432}(idx)` (orders 12, 24, 36) maps valid 4-setting games to valid 4-setting games via `g(G) = U G^{conj} U†` (for unitary `U` and optional conjugation). Replacing `G` by an element `G*` in its finite `H`-orbit maximizing the real number `Tr(F G*)` yields `Tr((4F − 4 g⁻¹·F) G*) ≥ 0` for every `g ∈ H`, where `g⁻¹·F = (U† F U)^{conj}`. Each symmetry cut is verified in exact arithmetic against its group element `g ∈ H`.
3. **Disjoint 4-partition tree.** Any 4-setting cover of a finite test set `S` at a common `G*` shrinks to a disjoint 4-partition `S = S₀ ⊔ S₁ ⊔ S₂ ⊔ S₃` with `G* ∈ C(S_r)` for every nonempty `S_r`, where `C(S_r)` is the convex cone of all special-line projectors (common perpendiculars of distinct rays in `idx`) hitting every word of `S_r` plus full 2×2 PSD cones on `a⊥` for rays `a` common to `S_r`. Every tree node is one of:
   - `["B", i, subs]`: branch word `i` into every current nonempty bin and (if `< 4` bins exist) one new empty bin (symmetric under `S₄`);
   - `["F", i, r, sub]`: place word `i` in existing bin `r` when `bin_Es[r] ⊆ elig(i)` (moving `i` into `r` preserves `r`’s generator set and cannot shrink any other bin’s);
   - `["P", pid]`: prune using an injective matching of certified generator masks `(E₁, …, E_k)` onto current bins with `b_r ⊆ E_r`, backed by exact integer matrices `H_r ∈ C(E_r)*` (nonnegative on all lines and PSD on all planes of `E_r`) and positive integers `c_j > 0` such that `M = −(∑ H_r + ∑ c_j L_j)` is strictly positive definite (`M ≻ 0`, Sylvester’s criterion). Since `G* ⪰ 0` and `Tr G* = 1` (nonzero), `Tr(M G*) > 0` contradicts `Tr(M G*) ≤ 0`.
4. **Exact orbit decomposition & upper bound.** `G432` (order 432, generated by coordinate permutations, diagonal 6th roots of unity, and complex conjugation) preserves `NINE` and partitions the 13 ten-basis extensions into orbits of sizes `[1, 12]` and the 78 eleven-basis extensions into orbits of sizes `[12, 12, 18, 36]`. Cabello’s five projective bases `[0, 10, 13, 18, 21]` cover all `19,683` words of `NINE` at `I/3`, hence cover all `3^m` words of every extension.

### 1.3 Verified certificates (`exact`)

| Certificate | `idx` (after `1..9`) | Orbit size | `\|Stab\|` | `\|S\|` | Gens | Word cuts | Sym cuts | Unique prunes | Tree nodes (`B` / `F` / `P`) | Size | `Z[√-3]` time | `Z[ω]` time | Neg. controls |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| [`cert_10_19.json`](certs/cert_10_19.json) | `[19]` (`10_F`) | 12 | 36 | 15 | 108 | 217 | 0 | 980 | 5,441 (1,361 / 10 / 4,070) | 557 KB | 0.49 s | 0.43 s | 6/6 rejected |
| [`cert_11_0_10.json`](certs/cert_11_0_10.json) | `[0, 10]` (`11_0F`) | 12 | 36 | 18 | 108 | 302 | 0 | 2,350 | 26,761 (6,605 / 350 / 19,806) | 1.4 MB | 1.11 s | 1.00 s | 6/6 rejected |
| [`cert_11_10_15.json`](certs/cert_11_10_15.json) | `[10, 15]` (`{10,11}` class) | 36 | 12 | 22 | 144 | 303 | 11 | 3,548 | 28,921 (7,049 / 730 / 21,142) | 2.4 MB | 2.07 s | 1.90 s | 8/8 rejected |
| [`cert_11_10_14.json`](certs/cert_11_10_14.json) | `[10, 14]` (`{10,12}` class) | 12 | 36 | 22 | 138 | 188 | 34 | 406 | 1,695 (422 / 12 / 1,261) | 216 KB | 0.24 s | 0.22 s | 8/8 rejected |
| [`cert_11_10_18.json`](certs/cert_11_10_18.json) | `[10, 18]` (`{10,13}` class) | 18 | 24 | 21 | 132 | 234 | 22 | 956 | 5,184 (1,287 / 43 / 3,854) | 552 KB | 0.51 s | 0.47 s | 8/8 rejected |

Coverage: **2/2 ten-basis orbits (13/13 configs; `[0]` covered both by prior `review/verify_nine_all_states.py` and by monotonicity from `cert_11_0_10.json`)** and **4/4 eleven-basis orbits (78/78 configs)**. Total replay time: **~4.4 s** (`verify_ext_all_states.py`, `Z[√-3]`, plus `--selftest` mutations) and **~4.0 s** (`independent_skeptic_check.py`, zero shared imports, `Z[ω]`, iterative stack, explicit matrix-multiply `U†FU`, 6-term `det(M)`).

---

## 2. Track 2 · 13-setting projective constructions at `|Φ₃⟩` (`exact` lemma + `negative search`)

- **Enhanced SAT encoding** ([`track2_proj13.py`](track2_proj13.py)): extends `search/sat_proj.py` by adding the exact **3×3 unitary 2-zero rule** (`O(X_i, Y_j) ∧ O(X_{i'}, Y_{j'}) ⇒ E(X_{i'}, Y_j) ∨ E(X_i, Y_{j'})` for `i ≠ i', j ≠ j'`), restricting every cross-basis matrix `X†Y` to 0, 1, 4 (one shared ray), or 6 (identical bases) zeros.
- **Positive control (`5×9` Cabello, `numerical` realization + `exact` combinatorial check):** `42` slots collapse to `R = 33` rays and `78` orthogonality edges; basis-pair zero histogram `{(0, 10), (1, 63), (4, 18)}`; accepted by the SAT encoding; recovered from random initial vectors by both the scalar and vectorized analytic-Jacobian Levenberg–Marquardt realizers (`cost = 3.73e-31` in `0.09 s` / `3.69e-31`, `0/243` surviving classical words).
- **Exact 4-basis, 10-ray sum-of-squares lemma (`exact`, [`verify_proj13_lemmas.py`](verify_proj13_lemmas.py)):**
  For any four orthonormal bases `(e₀, e₁, e₂)`, `(u₀, u₁, e₂)`, `(x, y, z)`, `(x, w, t)` in `ℂ³` (no distinctness across different bases assumed), if `z ⊥ e₀`, `y ⊥ u₀`, `t ⊥ e₁`, and `w ⊥ u₁`, then `u₀ ∥ e₁` (so the first two bases coincide). In coordinates `(e₀,e₁,e₂) = I`, `u₀ = (C, S, 0)`, `u₁ = (−S, C, 0)` (`C, S ∈ ℝ, C²+S²=1`), `z = (0, α, β) ≠ 0`, exact polynomial arithmetic over `ℤ[i]` gives
  `⟨u₁, w⟩ = −C · [ C²(|α|²+|β|²)² + S²|β|²(2|α|²+|β|²) ]`
  (17 strictly positive even-exponent monomials inside brackets), and the only parallel-cross-product degeneracies (`u₀ ∥ z`, `x ∥ e₁`) also force `C = 0`. Verified `0` violations across all 22 E57 bases.
- **Exact 15-vertex `6×7` core (`exact`, [`verify_proj13_lemmas.py`](verify_proj13_lemmas.py)):** Core 3 of [`track2_6x7.json`](track2_6x7.json) (15 vertices, 27 edges, 6 triangles, non-3-colorable) is proved unrealizable in `ℂ³` **even allowing non-adjacent vertices to collapse**, combining the 4-basis lemma (`v₆ ∥ v₁`) with a 4-step triangle-pole chain reaching `v₈ ∥ v₁ ∥ v₁₀` against the edge `v₈ ⊥ v₁₀`. Negative control (dropping edge `(8, 10)`) is rejected.
- **Initial core extraction (`negative search` / `numerical`, [`track2_5x8.json`](track2_5x8.json), [`track2_6x7.json`](track2_6x7.json)):** 3 minimal pure-orthogonality cores for `5×8` (`25v/47e`, `23v/43e`, `18v/32e`, `LM cost ∈ [0.171, 0.204]`) and 4 for `6×7` (`21v/40e`, `21v/37e`, `27v/50e`, `15v/27e`, `LM cost ∈ [0.079, 0.225]`). All 7 are non-3-colorable and KS 01-colorable; the 6 cores besides `15v/27e` remain numerically unrealizable (not yet certified algebraically).
- **Upgraded CEGAR v2 with lazy exact 4-basis blocking (`negative search`, [`track2_proj13_v2.py`](track2_proj13_v2.py)):**
  - `5×8` (`120.5 s`): `42` SAT proposals — **`15` blocked by exact 4-basis lemma** (`86` exact clauses), `27` LM failures (`min_cost = 0.718`), `0` unresolved candidates, `0` realized games.
  - `6×7` (`121.0 s`): `31` SAT proposals — `1` exact 4-basis block (`2` clauses), `30` LM failures (`min_cost = 0.687`), `0` unresolved candidates, `0` realized games.
  - **Scope limit:** Both CEGAR runs stopped at the 120 s budget and did **not** reach UNSAT; adding symmetry breaking (`symbreak`-style lex-leader) and general symbolic core certification is needed for a global `5×8` or `6×7` theorem.

---

## 3. Track 3 · Four-setting configurations outside the Hesse neighborhood (`negative search` / `numerical`)

- **Objective:** `τ(M₀, M₁, M₂, M₃) = min_{G ⪰ 0, Tr G = 1, G_w ∈ K(w)} max_w ‖G − G_w‖_F`, solved as a single Clarabel SOCP (`τ = 0 ⇔ W ≠ ∅`). Analytic Riemannian subgradient via primal/dual commutator `−i ∑_w [S_{w,x}, H_w]` matches central finite differences to `1.35e-6` max (`4.10e-7` mean). Distance `dist_hesse` minimizes max projector Frobenius error over global `U ∈ U(3)`, complex conjugation, basis permutations, and outcome relabelings.
- **Sanity check:** Hesse MUB quadruple gives `τ = 4.20e-9`, `dist_hesse = 0.0`, `‖G − I/3‖_F = 8.22e-15`.
- **Projective 4-setting search ([`track3_probe.py`](track3_probe.py), [`track3_deep.py`](track3_deep.py), [`track3_followup.py`](track3_followup.py)):**
  - Powell pass (84 starts: 24 Haar, 24 Hadamard, 12 real, 24 far-MUB): 0 non-Hesse zeros (`min τ = 0.0251` at `dist_hesse = 0.177`, sliding toward Hesse).
  - Exact-subgradient `SU(3)³` pass (96 starts, 220 steps):
    - `ctrl_005` (`ε = 0.05`): **4/4** recovered Hesse (`best τ = 4.2e-5, d = 0.0002`).
    - `ctrl_015` (`ε = 0.15`): **4/4** recovered Hesse (`best τ = 3.7e-5, d = 0.0001`).
    - `ctrl_030` (`ε = 0.30`): 0/4 (`best τ = 0.0329, d = 0.856`).
    - `haar` (36 starts): **2/36** recovered Hesse (`best τ = 8.9e-5, d = 0.0004`); all others `τ ≥ 0.0304`.
    - `hadamard_full` (24 starts): **13/24** recovered Hesse (`best τ = 3.2e-5, d = 0.0002`); all others `τ ≥ 0.0294`.
    - `real` (12 starts): 0/12 (`best τ = 0.0447, d = 1.004`).
    - `shared_ray` (12 starts): 0/12 (`best τ = 0.0314, d = 0.894`).
  - Complete 4-parameter complex Hadamard family (by Haagerup’s theorem, covers all quadruples with bases 1–3 unbiased to basis 0; 60 Nelder–Mead starts): 2/60 hit `d < 0.01`; the lowest remaining runs all lie along the Hesse cone (`d = 0.0145, τ = 0.00207` down through `d = 0.0427, τ = 0.00587`, slope `τ/d ≈ 0.12–0.14`).
  - Extended refinement (600 steps + `ε = 0.15` kick) of the 6 lowest far-from-Hesse `SU(3)³` endpoints: `seed=208` (`hadamard_full`) and `seed=125` (`haar`) dropped all the way to Hesse (`τ = 6e-6` and `8e-6`, `d = 0.0000`); the other 4 plateaued at `τ ∈ [0.0298, 0.0308]` (`d ∈ [0.423, 0.891]`).
- **Non-projective 4-setting rank-one POVMs (completeness `∑_a |v_a⟩⟨v_a| = I` enforced to `≤ 1.5e-15`):**
  - Unconstrained `(3,3,3,4)` optimizations near Hesse collapsed back to projective Hesse either by vanishing 4th weight (`0.016`) or collinear ray splitting (`max_ov = 0.980`).
  - With strict non-degeneracy guards (`min_w ≥ 0.15`, `max_ov ≤ 0.85`):
    - `[3,3,3,4]` (11 valid / 12): `min τ = 0.0378` (`min_w = 0.329, max_ov = 0.582`).
    - `[3,3,4,4]` (7 valid / 8): `min τ = 0.0664`.
    - `[4,4,4,4]` (6 valid / 6): `min τ = 0.0723`.
    - `[3,3,3,5]` (6 valid / 6): `min τ = 0.0471`.
  - Structured unbiased/SIC tests: `std + F₀ + F₁ + T₄` gave `τ = 0.1114`; four phase-shifted real tetrahedra `T₄` gave `τ ≥ 0.1644`; 3 Hesse MUBs + 9-outcome Hesse SIC gave `τ = 0.0772`.
  - **Reversed Titov control (12 four-outcome Hesse POVMs):** verified all `4¹² = 16,777,216` words excluded by the 4 Hesse MUBs (`0` surviving Hesse words). Sampled subsets of size `k = 4..10` had `0/26` with `I/3 ∈ W` (`best margin ∈ [−0.1147, −0.0451]`). All `26/26` sampled `k = 11` subsets (symmetry-equivalent under the Clifford group) have `I/3 ∈ W` (`4,765` pruned ray sets, only **6** not excluded by the 4 Hesse MUBs, all 6 jointly excluded by the dropped 12th POVM `{line 11, pt 2, pt 3, pt 7}` giving a `11×5` game). However, `k = 11` contains a 5-word pairwise-incompatible clique at `I/3` (so `11×4` is impossible at `I/3`), and active-rayset SOCP (smallest 300 ray sets) indicates `W = {I/3}` for both `k = 11` and `k = 12` (diagonal supports `= 1/3`, off-diagonal `≤ 3e-5`).
- **Scope limit:** Global projective rigidity outside the Hesse neighborhood and general non-projective four-setting rigidity remain conjectures; the evidence above is negative search / numerical.

---

## 4. Replay & checksums

All exact verifiers require only standard-library Python 3.9+ (run with assertions enabled, i.e., without `-O`):

```bash
cd round3
shasum -a 256 -c SHA256SUMS
bash verify_all.sh
```

Or individually:

```bash
python3 verify_ext_all_states.py --selftest certs/cert_10_19.json certs/cert_11_0_10.json certs/cert_11_10_15.json certs/cert_11_10_14.json certs/cert_11_10_18.json
python3 independent_skeptic_check.py certs/cert_10_19.json certs/cert_11_0_10.json certs/cert_11_10_15.json certs/cert_11_10_14.json certs/cert_11_10_18.json
python3 verify_proj13_lemmas.py
```

Numerical Track 2 and Track 3 scripts (`track2_proj13.py`, `track2_proj13_v2.py`, `track3_probe.py`, `track3_deep.py`, `track3_followup.py`) require NumPy, SciPy, Clarabel, and `python-sat`.
