# PC-1816 Round 7 — Exact All-State Solution of the Seven-Basis Fourier Configuration (`round7/fourier7/`)

**Scope & Status:** All artifacts live exclusively under `round7/fourier7/`. All `414/414` frozen prior-round SHA-256 entries (`followup/`, `round3/`, `round4/*/`, `round5/*/`, `round6/*/`), sibling Round 7 directories, `round2/`, `review/`, `nonmax/results/cegar_*.json`, `RESULTS.md`, and `HANDOFF.md` are untouched. *(The global unrestricted PC-1816 minimum remains **OPEN** at `5×9 = 45`, `literature`.)*

**Main Result (`exact`, two-sided, zero boundary gap):** This track completely upgrades the seven-basis Fourier configuration `F7 = mubF6_s6:000|001|002|003|004|005` (`RESULTS.md` lines 62 & 141; `round2/README.md` §1) from Round 2's partial local-ball proof (`‖3ρ_A − I‖_F ≤ 1/5` exact, outer shell `1/5 < ‖3G − I‖_F ≲ 0.4` numerical) to a **single, self-contained, zero-gap `exact` all-state proof** that both its **integral** and **fractional** optimal opposing setting counts are **exactly `= 7`** (product `7×7 = 49 > 45`; no `7×6` game exists at **any** state):
- **Lower bound (`exact`, stronger than `min ≥ 7`):** At the sharp threshold `τ = 2,089 / 2,088`, every single arbitrary finite complex Bob POVM at **any** shared state `ρ ⪰ 0, Tr ρ = 1` (pure or mixed, arbitrary ancilla Hilbert space `ℋ_B`, **including rank-deficient marginals** `G = Tr_B(ρ)`) whose marginal lies in `W(F7)` excludes weight **`≤ 2,088`** out of **`14,616 = 7 × 2,088`**. Thus the **all-POVM fractional cover satisfies `f_cov(G) ≥ 14,616 / 2,088 = 7` at every `G ∈ W(F7)`** (even in the union-family relaxation where each Bob setting chooses its own marginal `G_y ∈ W(F7)`), and against `K = 6` settings, `6 × 2,088 = 12,528 < 14,616` (a full `2,088`-unit = `1`-setting margin!).
- **Upper bound (`exact`):** Seven explicit exact `ℤ[√-3]` / `ℤ[ω]` Bob POVMs at the maximally entangled state `|Φ₃⟩` (`G = I₃/3`) — one 4-outcome trine+`e₂` POVM (`1,080` words) plus six 3-outcome special-line orthonormal bases (`722` words each) — satisfy exact completeness `∑_b F_{y,b} = I₃` and exclude **all `2,187 / 2,187` words (`0` uncovered)**, simultaneously proving `I₃/3 ∈ W(F7)` and `min = f_cov = 7` two-sided exact, with exact complementary slackness (every POVM hits weight `2,088 / 2,088 = 1`, and every one of the `216` support words is covered by **exactly `1`** POVM).
- **Bonus exact geometry of `W(F7)` (`exact`):** Using `6` exact traceless `F2-2` facets plus `12` exact small-integer `H_top` facets (`|h_k| ≤ 4`), we prove algebraically (zero trigonometry) the exact all-state bounds `1/3 ≤ G₃₃ ≤ 2/5`, `1/4 ≤ G₁₁, G₂₂ ≤ 4/11`, `G₃₃ = 2/5 ⇒ G₁₁ = G₂₂ = 3/10, G₁₃ = G₂₃ = 0`, and `λ_min(G) ≥ 1/18` (`1`-indexed `G₁₁, G₂₂, G₃₃` matching `round2/README.md` §1; `0`-indexed `G₀₀, G₁₁, G₂₂` in code).

**Replay & Footprint Summary (vs. Round 7 Budgets):**
- **One-command sandboxed replay:** `cd round7/fourier7 && bash verify_all.sh` (`~1.3 s` combined dual replay on stock macOS Python 3.9.6 stdlib, `~90×` faster than the `≤ 120 s` cap; rejects both `-O` and `PYTHONOPTIMIZE=1`).
- **Certificate size:** `certs/cert_fourier7_allstate.json.gz` = **`116,639 B` (`0.1112 MiB`)**, `899×` under the `≤ 100 MiB` cap (`max_bits = 40`).
- **Dual independent exact verification (zero shared imports):**
  1. `verify_fourier7_allstate.py` (`ℤ[√-3]`, exact pure-`ℤ` `1×1/2×2/3×3` Sylvester minors, **`30/30` hostile negative controls** rejected).
  2. `independent_verify_fourier7_zw.py` (Eisenstein ring `ℤ[ω]` / `ℚ(ω)`, exact explicit `Fraction` `LDL^†` with full reconstruction check in **both** forward `(0,1,2)` and reverse `(2,1,0)` pivot orderings).

Every claim below carries an explicit tag (`exact`, `numerical`, `literature`). Every number matches `results/fourier7_summary_r7.json` and exact verifier stdout verbatim.

---

## 1. Exact Configuration Definition, `round2` Cross-Check, and `E57` Membership (`exact`)

Let `ζ = e^{iπ/3} = (1 + √(-3))/2 = 1 + ω` (`ω = ζ² = e^{2πi/3} = (-1 + √(-3))/2`, `ω² + ω + 1 = 0`). In `0`-indexed coordinates `(0, 1, 2)`, the seven-basis Fourier configuration `F7` (`mubF6_s6:000|001|002|003|004|005`, matching `round2/README.md` §1 and `RESULTS.md` line 62) consists of:
- `B_0 = I_3 = {e_0, e_1, e_2}` (`norm² = 4` when scaled by `2` in `ℤ[√-3]`),
- `B_{1+b} = diag(1, 1, ζ^b) F` for `b = 0, 1, 2, 3, 4, 5`, where column `k ∈ {0, 1, 2}` is `(1, ω^k, ζ^b ω^{2k})^T / √3` (unnormalized `2(1, ω^k, ζ^b ω^{2k}) ∈ ℤ[√-3]³`, `norm² = 12`).

Verified properties:
- **Cross-check vs. `attack/povm/families/data/cfg_queue1.json` (`numerical` float sanity check):** All `7` bases (`21` rays) match `mubF6_s6:000|001|002|003|004|005` with `max |1 − |⟨u|v⟩|| = 2.220446049250313e-16` (`1` ULP).
- **`E57` membership (`exact`):** Because `ζ^b ∈ {±1, ±ω, ±ω²}`, all `21` rays lie in the `57`-ray Eisenstein library `E57` (`{0, ±1, ±ω, ±ω²}` alphabet). In sorted canonical `E57` ray order (`22` ONBs, `12` Fourier), `F7` is the `7`-basis subset `[0, 16, 17, 18, 19, 20, 21]` (`I_3` plus `6` of the `12` Fourier bases).
- **Orthonormality & distinctness (`exact`):** Every `B_x` is strictly orthogonal with uniform norm; all `21` rays are pairwise non-parallel (`u × v ≠ 0`). Total Alice outcome words: `3^7 = 2,187`.
- **Complete `111`-generator set (`exact`):** Exhaustively forming `(ψ_i × ψ_j)^*` over all `C(21, 2) = 210` unordered pairs of distinct rays yields exactly **`90` pairwise distinct special lines** (`⟨ψ_i | ℓ⟩ = ⟨ψ_j | ℓ⟩ = 0` under physics inner product `⟨a|b⟩ = ∑ a_k^* b_k`) with incidence histogram **`75` lines of incidence `2`**, **`12` lines of incidence `4`**, and **`3` lines of incidence `7`**, satisfying the exact double-count identity `75⋅C(2,2) + 12⋅C(4,2) + 3⋅C(7,2) = 75 + 72 + 63 = 210 = C(21, 2)`. Together with the **`21` whole orthogonal planes** `ψ_i^⊥ = span(B_x[a+1], B_x[a+2])`, this gives **`111` generators**.
- **Exact symmetry group `G₇₂` (`exact`):** Enumerating all monomial maps `v ↦ P D v` and antiunitary maps `v ↦ P D v^*` (`P ∈ S₃`, `D = diag(1, ζ^a, ζ^b)`, `a, b ∈ {0..5}`) preserving the unordered set of `7` bases yields `|G₇₂| = 72` (`36` unitary + `36` antiunitary). Both identity, inverses, full `72×72` closure, and exact line-incidence equivariance are verified explicitly. On Hermitian matrices, unitary `U = P D` acts by `G ↦ U G U^*` and antiunitary `v ↦ P D v^*` acts by `G ↦ (P D) G^* (P D)^* = (P D) G^T (P D)^*`, both preserving `G ⪰ 0`, `Tr G = 1`, `W(F7)`, and `cone(·)` equivariantly (`⟨A ψ | G' | A ψ⟩ = ⟨ψ | G | ψ⟩`).

---

## 2. Complete Proof of the All-State Lower Bound `f_cov(G) ≥ 7` (`exact`)

### 2.1 Reduction to `111` Generators (All Mixed States & Rank-Deficient Marginals Included)
Let `ρ ∈ PSD(ℂ³_A ⊗ ℋ_B)` (`Tr ρ = 1`, arbitrary ancilla space `ℋ_B` — in particular `ℂ³_B`) and let Bob's settings be arbitrary finite-outcome complex POVMs `{F_{y,b}}_{b ∈ B_y}` (`F_{y,b} ⪰ 0`, `∑_b F_{y,b} = I_{ℋ_B}`). Define the steered operators
$$R_{y,b} := \operatorname{Tr}_B\!\bigl(\rho (I_3 \otimes F_{y,b})\bigr) \succeq 0, \qquad \sum_{b \in B_y} R_{y,b} = \operatorname{Tr}_B(\rho) =: G \succeq 0, \quad \operatorname{Tr} G = 1 \;(G \ne 0).$$
Then `P(a, b | x, y) = ⟨ψ_{x,a} | R_{y,b} | ψ_{x,a}⟩`. Setting `y` excludes word `w = (w_0, …, w_6) ∈ {0,1,2}^7` iff for every `b ∈ B_y`, there exists `x ∈ {0..6}` with `⟨ψ_{x, w_x} | R_{y,b} | ψ_{x, w_x}⟩ = 0`. A strategy is a perfect zero-error game (zero classical value) iff `⋃_y S_y = {0,1,2}^7`, where `S_y` is the word set excluded by setting `y`.

1. **Admissibility `G ∈ W(F7)` (zero-probability words & rank-deficient `G` handled automatically):** For every `w ∈ {0,1,2}^7`, pick `y` with `w ∈ S_y`, and for each `b ∈ B_y` choose `x(b)` with `R_{y,b} ∈ PSD(ψ_{x(b), w_{x(b)}}^⊥)`. Putting `T_x := ∑_{b: x(b)=x} R_{y,b} ∈ PSD(ψ_{x, w_x}^⊥)` yields `G = ∑_{x=0}^6 T_x ∈ K(w)`. *(No division by `⟨ψ|G|ψ⟩` occurs: if `⟨ψ_{x, w_x}|G|ψ_{x, w_x}⟩ = 0`, then `0 ⪯ R_{y,b} ⪯ G` forces `R_{y,b} ∈ PSD(ψ_{x, w_x}^⊥)` for all `b`, so `G ∈ PSD(ψ_{x, w_x}^⊥) ⊆ K(w)` automatically.)*
2. **Single-setting cone inclusion `G ∈ cone(E(S_y))`:** If `S_y = ∅`, then `μ(S_y) = 0 ≤ 2,088` trivially. Otherwise take any spectral decomposition `R_{y,b} = ∑_r λ_{b,r} |u_{b,r}⟩⟨u_{b,r}|` (`λ_{b,r} > 0`, `‖u_{b,r}‖ = 1`) of each nonzero `R_{y,b}`. For every `w ∈ S_y` and every `(b, r)`, `Z(u_{b,r}) := {i ∈ {0..20} : ⟨ψ_i | u_{b,r}⟩ = 0}` hits `w` (again valid for zero-probability outcomes). Since `u_{b,r} ≠ 0` and `S_y ≠ ∅`, `dim span Z(u_{b,r}) ∈ {1, 2}`:
   - If `dim = 1`: pairwise distinctness of all `21` rays forces `Z(u_{b,r}) = {i}`, so `|u_{b,r}⟩⟨u_{b,r}| ∈ PSD(ψ_i^⊥)` (plane generator `90 + i ∈ E(S_y)`).
   - If `dim = 2`: `u_{b,r}` is orthogonal to two distinct rays `ψ_i, ψ_j`, hence parallel to a unique line `ℓ_k` among the `90` special lines (`Z(u_{b,r}) = Z(ℓ_k)`), so `|u_{b,r}⟩⟨u_{b,r}| ∈ ℝ_+ |ℓ_k⟩⟨ℓ_k|` (line generator `k ∈ E(S_y)`).
   Summing over all `(b, r)` yields `G ∈ cone(E(S_y))`, where `E(S_y) ⊆ {0..110}` is the set of generators hitting every word in `S_y`.
3. **Exact dual separation `cone(F) ∩ W(F7) = ∅` (zero gap, all ranks `1, 2, 3`):** Each separator certifies:
   - `H ∈ ℍ_3(ℤ[√-3])` with `H ∈ cone(F)^*` (`⟨ℓ | H | ℓ⟩ ≥ 0` for each line `ℓ ∈ F`, `H|_{ψ^⊥} ⪰ 0` for each plane `ψ^⊥ ∈ F`);
   - Single-word cuts `C_i ∈ K(w_i)^*` (`H_i|_{ψ_{x, w_{i,x}}^⊥} ⪰ 0` for all `x = 0..6`), with positive integer weights `wt_i > 0`;
   - **`M := -(H + ∑_i wt_i C_i) ≻ 0`** (STRICT `3×3` Hermitian positive definite).
   If any nonzero `G ⪰ 0` (rank `1`, `2`, or `3`) belonged to `cone(F) ∩ W(F7)`, then `Tr(H G) ≥ 0` and `Tr(C_i G) ≥ 0`, giving `Tr((H + ∑ wt_i C_i) G) ≥ 0`, contradicting `Tr(M G) > 0`.

### 2.2 `G₇₂`-Invariant Four-Orbit Weights (`den = 2,088`, Total `= 14,616 = 7 × 2,088`)

| Orbit Seed Word `(w_0,…,w_6)` | Weight (`num / 2088`) | Reduced Fraction | Orbit Size | Orbit Sum (`num`) |
|---|---:|---|---:|---:|
| `(0, 0, 0, 0, 0, 1, 1)` | `93 / 2088` | `31 / 696` | `72` | `6,696` |
| `(0, 0, 0, 0, 1, 1, 1)` | `124 / 2088` | `31 / 522` | `36` | `4,464` |
| `(0, 0, 0, 0, 1, 1, 2)` | `29 / 2088` | `1 / 72` | `72` | `2,088` |
| `(0, 0, 0, 1, 0, 1, 1)` | `38 / 2088` | `19 / 1044` | `36` | `1,368` |
| **Total (`4` disjoint orbits)** | — | — | **`216` words** | **`14,616 = 7 × 2,088`** |

### 2.3 Explicit `G₇₂`-Orbital Proof Tree Soundness & Certificate Statistics (`certs/cert_fourier7_allstate.json.gz`)
Each node `(K, X, H)` tracks disjoint `K, X ⊆ {0..110}` (`E := {0..110} \ X`) and a subgroup `H ≤ G₇₂` stabilizing `K` and `X` setwise, covering all candidate sets `E'` with `K ⊆ E' ⊆ E`, `cone(E') ∩ W(F7) ≠ ∅`, and `μ(closure(E')) ≥ τ_num = 2,089`:
- **`["W"]` (`11,548` leaves):** Verifies `μ(closure(K)) < 2,089` (observed max `= 2,088`). By `K ⊆ E' ⇒ closure(E') ⊆ closure(K)` and `μ ≥ 0`, no such `E'` exists.
- **`["C", sid, sym]` (`51` leaves):** Verifies `E ⊆ sym(F_{sid})`, so `cone(E') ⊆ sym(cone(F_{sid}))` misses `W(F7) = sym(W(F7))`.
- **`["F", g, sid, sym, child]` (`2,416` nodes):** Verifies `g ∈ E \ K` and `E \ {g} ⊆ sym(F_{sid})`. For every `h ∈ H`, `h(E \ {g}) = E \ {h(g)}`, so `h(g) ∉ E'` would force `cone(E') ∩ W = ∅`; hence `orbit(g, H) ⊆ E'`, updating `K ← K ∪ orbit(g, H)` (still `H`-invariant).
- **`["B", g, left, right]` (`11,598` nodes):** Verifies `g ∈ E \ K` and exact orbit-stabilizer `|orbit(g, H)| ⋅ |Stab_H(g)| = |H|`. Any `E'` either intersects `orbit(g, H)` — so some `h^{-1}(E')` (`h ∈ H`, preserving `K, X, W, μ`) enters `left = (K ∪ {g}, X, Stab_H(g))` — or misses `orbit(g, H)` and enters `right = (K, X ∪ orbit(g, H), H)`.

**Certificate summary (`cert_fourier7_allstate.json.gz`, `116,639 B` = `0.1112 MiB`, SHA-256 `500b204b2acd4858f88fd82ca2971a9995637d6b67e00bd1159ffab05c6f3c40`):**
- Built from Round 2 `gf_bb5_tau1` (`2,467` raw float `nomeet` sets) reduced modulo `G₇₂` and inclusion to **`898` maximal orbits** (`68` containing planes; generator set sizes `16..43`).
- **`898 / 898` separators certified (`used = 898`, `0` failures):** **`886`** certified using **only** Round 2's exact `552`-cut polytope (`354` distinct cuts retained), plus **`12`** using fresh curved `W_A` SOCP cuts (`105` distinct cuts added) — directly answering Round 2 Critic Note #3!
- **Total verified exact `ℤ[√-3]` single-word cuts:** **`459`** (`used = 459`), supported on only **`28`** unique words out of `2,187`; `comb` lengths `6..36`.
- **Integer bit widths:** `word_cuts ≤ 21` bits, `comb_wt ≤ 27` bits, `h_cone ≤ 40` bits.
- **Total tree nodes:** **`25,613`** (`W=11,548`, `C=51`, `F=2,416`, `B=11,598`), `max_depth = 65`, `max_w_pruned = 2,088 / 2,088`.

---

## 3. Exact `7`-Setting Upper-Bound Witness at `G = I₃/3` (`exact`)

At the maximally entangled state `|Φ₃⟩ = (1/√3) ∑_{j=0}^2 |j, j⟩` (`G = I₃/3`), for any rank-1 vector `v_b` with positive rational weight `wt_b / den_y` satisfying `∑_b (wt_b / den_y) |v_b⟩⟨v_b| = I₃`, setting Bob's POVM effects to the transpose **`F_{y,b} := (wt_b / den_y) |v_b^*⟩⟨v_b^*| = ((wt_b / den_y) |v_b⟩⟨v_b|)^T`** gives `F_{y,b} ⪰ 0`, `∑_b F_{y,b} = I₃^T = I₃`, and
$$\operatorname{Tr}\!\bigl(|\Phi_3\rangle\langle\Phi_3| (|\psi\rangle\langle\psi| \otimes F_{y,b})\bigr) = \frac{1}{3}\operatorname{Tr}\!\bigl(|\psi\rangle\langle\psi| F_{y,b}^T\bigr) = \frac{\mathrm{wt}_b}{3\,\mathrm{den}_y}\,|\langle\psi | v_b\rangle|^2,$$
which vanishes iff `⟨ψ | v_b⟩ = 0`. Using unnormalized `ℤ[ω]` vectors (scaled by `2` in `ℤ[√-3]`):

| Setting `y` | Outcomes | `den_y` | Effects `(wt_b, v_b)` in `ℤ[ω]³` | Words Covered | `μ`-Weight (`num / 2088`) |
|---|---:|---:|---|---:|---:|
| `0` (trine + `e_2`) | `4` | `3` | `(3, (0,0,1))`, `(1, (1, −ω^k, 0))` for `k = 0,1,2` | `1,080` | `2,088` (`= 1`) |
| `1, 2, 3` (ONBs) | `3` | `2` | `(2, (1,0,0))`, `(1, (0, 1, ±ζ^c))` for `c = 0,1,2` | `722` each | `2,088` each (`= 1`) |
| `4, 5, 6` (ONBs) | `3` | `2` | `(2, (0,1,0))`, `(1, (1, 0, ±ζ^c))` for `c = 0,1,2` | `722` each | `2,088` each (`= 1`) |
| **Union (`7` POVMs)** | — | — | Exact completeness & ONB ortho verified | **`2,187 / 2,187`** (`0` uncovered) | **`7 × 2,088 = 14,616`** |

**Complementary slackness (`exact`):** Every one of the `216` support words in `Q` has cover multiplicity **exactly `1`**. Over all `2,187` words, the multiplicity histogram is `1: 228`, `2: 960`, `3: 750`, `4: 240`, `6: 9` (`228+960+750+240+9 = 2,187`; `1⋅228+2⋅960+3⋅750+4⋅240+6⋅9 = 5,412 = 1,080 + 6⋅722`).

---

## 4. Bonus Exact Geometry of `W(F7)` (`exact`, Zero Trigonometry)

Using Round 2's `1`-indexed notation `G₁₁, G₂₂, G₃₃` (matching `0`-indexed `G₀₀, G₁₁, G₂₂` in code), `verify_fourier7_allstate.py` checks two exact small-integer `ℤ[√-3]` facet orbits:

1. **Bottom `6` traceless `F2-2` facets (`h9` entries in `{-2,-1,0,1,2}`):** Orbit of `2[[-1, ζ, 0], [ζ^*, 0, 0], [0, 0, 1]]` on `(0,1,1,1,1,1,1)` and images (`3` phases `{-2, 1±√-3}` for each diagonal `(-2,0,2)` and `(0,-2,2)`). Writing `G₁₂ = x + i y`, `G₃₃ − G₁₁ ≥ max(2x, −x + √3 |y|)`. Algebraically (no trig): if `x ≥ 0` and `|y| ≤ √3 x`, `(2x)² = x² + 3x² ≥ x² + y²`; otherwise `−x + √3 |y| ≥ 0` and `(−x + √3 |y|)² − (x² + y²) = 2|y|(|y| − √3 x) ≥ 0`. Hence **`G₃₃ − G₁₁ ≥ |G₁₂|`** and **`G₃₃ − G₂₂ ≥ |G₁₂|`**. Summing yields `3 G₃₃ − 1 ≥ 2|G₁₂| ≥ 0` ⇒ **`G₃₃ ≥ 1/3`**, with equality forcing `G₁₁ = G₂₂ = G₃₃ = 1/3` and `G₁₂ = 0`. *(Attained exactly at `I₃/3 ∈ W(F7)`.)*
2. **Top `12` exact `H_top` facets (`h9` entries in `{-3,-2,-1,0,1,2,3,4}`):** Discovered directly by our `W_A` SOCP (orbit of `[[4, 0, 0], [0, 0, −2√(-3)], [0, 2√(-3), −3]]` on word `(2,2,2,1,1,0,0)`). For `G₂₃ = x + i y`, the `6` phases `{±2√-3, ±3 ± √-3}` give `4 G₁₁ − 3 G₃₃ ≥ 2 max(2√3 |y|, 3|x| + √3 |y|)`. Algebraically: if `|y| ≥ √3 |x|`, `(2√3 |y|)² = 12 y² ≥ 9(x² + y²)`; if `|y| ≤ √3 |x|`, `(3|x| + √3 |y|)² − 9(x² + y²) = 6|y|(√3 |x| − |y|) ≥ 0`. Hence **`4 G₁₁ − 3 G₃₃ ≥ 6 |G₂₃|`** and **`4 G₂₂ − 3 G₃₃ ≥ 6 |G₁₃|`**. Immediate exact corollaries on all of `W(F7)`:
   - Adding both: `4 − 10 G₃₃ ≥ 6(|G₁₃| + |G₂₃|) ≥ 0` ⇒ **`G₃₃ ≤ 2/5`**, and **`G₃₃ = 2/5` forces `G₁₁ = G₂₂ = 3/10, G₁₃ = G₂₃ = 0` exactly** (upgrading Round 2 `F1-3`'s numerical top-face bound!).
   - **`1/4 ≤ G₁₁, G₂₂ ≤ 4/11`** (since `G₁₁ ≥ (3/4)G₃₃ ≥ 1/4`, and `11 G₁₁ = 7 G₁₁ + 4 G₁₁ ≤ 7 G₃₃ + (4 − 7 G₃₃) = 4`).
   - **Strict positive spectral gap via Gershgorin:** `G₁₁ − |G₁₂| − |G₁₃| ≥ G₁₁ − (G₃₃ − G₁₁) − (4 G₂₂ − 3 G₃₃)/6 = (16 G₁₁ + G₃₃ − 4)/6 ≥ (13 G₃₃ − 4)/6 ≥ 1/18` (same for row 2; row 3 gives `≥ (8 G₃₃ − 2)/3 ≥ 2/9`), so **`λ_min(G) ≥ 1/18`** for every `G ∈ W(F7)`!
3. **Consistency on non-maximal diagonal points vs. all `459` cert `word_cuts` (`exact` cut evaluation; note non-maximal `W`-membership itself is from `round2` `F1-3`, `numerical`):**
   - `I₃/3` (`‖3G−I‖_F = 0`, `exact` in `W`): `0/459` neg, `6/459` tight.
   - `diag(3,3,4)/10` (`‖3G−I‖_F = √(6/100) ≈ 0.244949 > 1/5`): `0/459` neg, `8/459` tight.
   - `diag(4,3,4)/11` (`‖3G−I‖_F = √(6/121) ≈ 0.222681 > 1/5`): `0/459` neg, `5/459` tight.
   - `diag(3,4,4)/11` (`‖3G−I‖_F = √(6/121) ≈ 0.222681 > 1/5`): `0/459` neg, `9/459` tight.
   - Exterior controls: `diag(299,299,402)/1000` (`94/459` neg), `diag(34,34,32)/100` (`230/459` neg), plus all `6/6` diagonal rank-`1`/`2` states strictly excluded.

---

## 5. Hostile Negative Controls (`30 / 30` Rejected) & Independent Verification

`verify_fourier7_allstate.py` enforces `CertError` rejection on `30` independent hostile controls:
- `NC1–NC3`: duplicate JSON key, floating-point JSON literal, `NaN` JSON constant.
- `NC4–NC11`: wrong `kind`, wrong `config_name`, extra top-level key, missing top-level key, `k_excluded = 7`, mismatched `max_single_bob_num`, `tau_num = 2437` (`6×2436 = 14616`), tampered `orbit_seeds`.
- `NC12–NC14`: `bool` / `float` injection in `word_cut` `h9`, `None` injection in cut weight.
- `NC15–NC22`: out-of-range word `2187`, non-PSD `word_cut`, duplicate generator in `glist`, `h_cone` negative on line, `h_cone` non-PSD on plane, `wt = 0`, `wt = -1`, broken strict `3×3` PD of `-(H + ∑ wt_i C_i)`.
- `NC23–NC27`: invalid root `W`-leaf, invalid root `C`-leaf, unknown tree tag `"Q"`, invalid root `F`-node, re-branch on `g ∈ K`.
- `NC28–NC30`: `6`-POVM truncated witness, tampered witness completeness, zero-determinant rank-2 `3×3` Hermitian matrix rejected by `is_strict_pd_3x3`.

`independent_verify_fourier7_zw.py` (zero shared imports) maps every `h9` via the exact ring homomorphism `a + b√(-3) ↦ (a + b) + (2b)ω` into `ℤ[ω]`, rebuilds `F7` / `90` lines (reducing out Eisenstein prime `1 − ω`) / `21` planes / `G₇₂` / `7`-POVM witness from scratch, checks all `459 × 7 = 3,213` word-cut plane blocks and all plane-cone blocks via explicit `ℚ(ω)` `Fraction` `2×2` `LDL^†`, checks all `898` `3×3` strict PD matrices `-(H + ∑ wt_i C_i) ≻ 0` via explicit `ℚ(ω)` `Fraction` `LDL^†` with full `L D L^† == P` reconstruction in **both** forward `(0,1,2)` and reverse `(2,1,0)` orderings, and replays all `25,613` tree nodes.

---

## 6. File Manifest (`round7/fourier7/`, checksummed in `SHA256SUMS`)

| File | Role | Trusted? |
|---|---|---|
| `verify_all.sh` | Sandboxed one-command replay (clean tree, `SHA256SUMS`, `-O` & `PYTHONOPTIMIZE=1` checks, both verifiers) | Orchestrator |
| `verify_fourier7_allstate.py` | Primary standalone exact verifier (`ℤ[√-3]` Sylvester, `30` neg ctrls, `7`-witness, `18` facets) | **YES** (stdlib only) |
| `independent_verify_fourier7_zw.py` | Independent zero-shared-import exact verifier (`ℤ[ω]`/`ℚ(ω)` fwd+rev `LDL^†`, `7`-witness) | **YES** (stdlib only) |
| `certs/cert_fourier7_allstate.json.gz` | Exact `tau1` all-state certificate (`116,639 B` = `0.1112 MiB`, `459` cuts, `898` seps, `25,613` nodes) | Input data (checked) |
| `results/fourier7_summary_r7.json` | Machine-readable exact summary receipt matching `REPORT.md` verbatim | Receipt |
| `build_fourier7_cert.py` | Offline Clarabel SOCP generator (`6.87 s` on 6 cores; never imported by verifiers) | No (untrusted) |
| `REPORT.md`, `SHA256SUMS` | This report & complete SHA-256 manifest | Docs / checksums |
