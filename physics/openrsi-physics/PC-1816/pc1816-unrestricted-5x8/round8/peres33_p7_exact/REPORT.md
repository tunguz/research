# PC-1816 Round 8 Wave 2 — Exact All-State Solution of `Peres-33 p7` and Full-Complex Self-Testing of `b6` (`round8/peres33_p7_exact/`)

**Scope & Status:** All new artifacts live exclusively inside `round8/peres33_p7_exact/`. All `519 / 519` frozen prior and Round 8 Wave 1 `SHA256SUMS` entries (`followup/`, `round3/`–`round7/`, `round8/{hunt_alg_povm,synth_cont,c2_sos,m56_bounds}/`), sibling Round 8 Wave 2 directories, `nonmax/results/cegar_*.json`, `RESULTS.md` (`48,567 B`), and `HANDOFF.md` (`27,349 B`) are untouched. *(The global unrestricted PC-1816 minimum question product remains **OPEN** at `5 × 9 = 45`, `literature`.)*

**Claim Labels:**
- `exact` — zero-float exact algebraic verification over `ℤ`, `ℚ`, `ℤ[√2]`, `ℚ(√2)`, or `ℤ[√2, i]`, independently replayed inside the sandbox on stock macOS `/usr/bin/python3 -B` (`3.9.6`, stdlib only, zero shared/repo imports, zero float literals or `float()` calls in the AST, `-O` and `PYTHONOPTIMIZE=1` refused).
- `numerical` — non-load-bearing floating-point Clarabel SDP/SOCP reference diagnostics recorded in `results/peres33_p7_numeric_diag_r8.json`.
- `literature` — prior repository or published results cited for context.

---

## Executive Summary

In Round 8 Wave 1 (`round8/hunt_alg_povm/`, `#87`), `lib8to11` discovered a new-in-repo **all-real `Peres-33 7×7 = 49` exact zero-error game over `ℚ(√2)`** (`peres33_7x7_real_game_r8.json`) and certified `1,277 / 1,278` (`99.9958%`, `23,815 / 23,816` configs) of all `m = 5, 6, 7` `Peres-33` `O(3, ℤ)` orbits exact all-state, leaving **only** `p7 = [0, 10, 11, 12, 13, 14, 15]` (`sz = 1`, `|SO(3, ℤ)| = 24`) numerical. This track closes **`p7`** **two-sided exact** (both integral **and** fractional `= 7`!) **and** completes the exact full-complex viable-state classification `W_ℂ` across **all `1,278 / 1,278` orbits (`23,816 / 23,816` configs = `100.0000%`)** of `Peres-33` `m = 5, 6, 7`:

| Theorem | Target | Exact Result (All Complex States & All Finite Complex POVMs) | Certificate Size / Witness | Label |
|---|---|---|---|---|
| **Thm P1** | `Peres-33 p7` (`m=7`) | **`min(p7) = 7`** (`7×7 = 49 > 45`; no `7×6` game at any state). Complete `orb 27` (`24` words) hypergraph + `25`-word pigeonhole (`3 + 5·4 = 23 < 24`). Closes **`1,278/1,278` (`23,816/23,816`)** `Peres-33` `m=5,6,7`! | `7` pair + `19` triple + `3` rank-2 line-pair orbits (`cert_peres33_p7_allstate_r8.json.gz`, `10,678 B`) | `exact` |
| **Thm P2** | `Peres-33 p7` (`m=7`) | **`f_cov(p7, G) = 7`** (`168 / 24 = 7`, **zero slack**) for **every** `G ∈ W_ℂ(p7)` (even in the union-family relaxation `cone(E_y) ∩ W_ℝ(p7) ≠ ∅`), with exact complementary slackness (`24/24` per Bob setting, mult `1` on all `48` support words). | `2` orbits (`48` words: `orb 27` wt `6`, `orb 7` wt `1`), `2,859`-node tree, `90` `SO(3,ℤ)` seps, `10` base `ℤ^6` cuts on `8` words | `exact` |
| **Thm P3** | `Peres-33 p7` (`m=7`) | **`6`-setting `orb 27` rigidity:** Any `6` arbitrary finite complex Bob POVMs excluding the `24` words of `orb 27` at any `ρ` with `Tr_B(ρ) ∈ W_ℂ(p7)` uniquely partition `orb 27` into `b6`'s `6` blocks, forcing **`G = I_3/3`** (`Re G = I_3/3` **and** `Im G = 0`, rank `5 + 3 = 8`) and steered Bob settings `= b6`. | Exact `ℚ(√2)` linear system (`rank = 5 + 3 = 8`) | `exact` |
| **Thm B1** | `b6` & `3` `m=7` supersets | **Full-complex self-test `W_ℂ = {I_3/3}` (`Re G = I_3/3` *and* `Im G = 0`!)** for **all `4`** live `b6`-family `Peres-33` orbits (`11` configs: `b6` [`1`], `b6+B_0` [`1`], `b6+B_1` [`3`], `b6+B_{10}` [`6`]). Every pure component `|ψ_k⟩` of any zero-error mixed state `ρ` is maximally entangled (`(I_3 ⊗ V_k)|Φ_3⟩`, `d_B ≥ 3`). | `3`-word diagonal CS + `9`–`12` traceless `ℤ[√2]` cuts (`rank = 5`) + `±i[e_k]_×` coplanar duals (`cert_b6_and_wgeom_r8.json.gz`, `26,814 B`) | `exact` |
| **Thm B2** | `Im(G)` subtlety (`p7`) | **Explicit non-maximally-entangled complex witness** `G_im = I_3/3 + (1/24) i (E_{01} - E_{10}) ∈ W_ℂ(p7)` (eigenvalues `3/8, 1/3, 7/24`, `Re G_im = I_3/3`, `Im G_im ≠ 0`), proving real-part projection alone only pins `Re(G)`. | `291` `D_4`-orbit exact `ℤ[√2, i]` Hermitian decompositions covering all `2,187 / 2,187` words (`max den bits = 21`) | `exact` |
| **Thm B3** | `b6 = [2,3,5,6,8,9]` | **All-state `min(b6) ≥ 13`** (upgrading Wave 1's root `8`-clique by `+5`). | `13`-clique (`3` diag + `6` `h12` + `4` axis-`0` words), `78/78` `ℤ^6` `Tr(H) < 0` duals (`max_bits = 8`) | `exact` |
| **Thm W1** | `W_ℝ(p7)` geometry | **`703/2500 ≤ G_{ii} ≤ 1911/5000`**, **`|Re G_{ij}| ≤ 67/1000`**, **`|G_{ii} - G_{jj}| ≤ 39/500`**, **`Re(G_{01}+G_{02}+G_{12}) ∈ [-143/1000, 19/250]`**, **`λ_min(Re G) ≥ 92/625 = 0.1472`**, **`‖Re G - I_3/3‖_F^2 ≤ 20097/1000000` (`‖·‖_F ≤ 0.1417639`)**. | `6` exact `ℤ^6` facet combinations from only **`2`** base word cuts (mod `SO(3,ℤ)`) | `exact` |

- **Total compressed certificate footprint:** `10,678 + 26,814 = 37,492 B` (`0.03575 MiB`, **`1,398×`** under the `≤ 50 MiB` cap).
- **Combined sandboxed dual replay (`bash verify_all.sh`):** stock `/usr/bin/python3 -B` (`3.9.6`), **`0.65 s` primary + `1.94 s` independent ≈ `2.6 s`** (`~35×` faster than the `≤ 90 s` cap), **`52 / 52`** (`36 + 16`) hostile negative controls rejected, **`4 / 4`** `-O`/`PYTHONOPTIMIZE=1` CLI checks rejected, exact byte-for-byte deterministic receipt match.

---

## 1. Exact Setup, Real-Part Projection, and Read-Only Reference Pins (`exact`)

Let `ρ ∈ PSD(ℂ^3_A ⊗ ℋ_B)` (`Tr ρ = 1`, pure or mixed, arbitrary ancilla space `ℋ_B`, **including rank-deficient marginals**) be any shared quantum state with Alice marginal `G := Tr_B(ρ) ∈ PSD(ℂ^3)` (`G = G^† ⪰ 0`, `Tr G = 1`), and let Bob's settings be arbitrary finite-outcome complex POVMs `{F_{y,b}}_{b ∈ B_y}` (`F_{y,b} ⪰ 0`, `∑_b F_{y,b} = I_{ℋ_B}`). Define the complex Hermitian steered operators `Σ_{y,b} := Tr_B(ρ (I_3 ⊗ F_{y,b})) ⪰ 0`, summing to `∑_b Σ_{y,b} = G`. For any **real** Alice ray `ψ ∈ ℝ^3 \ {0}`,
$$P(ψ, b \mid x, y) = \langle ψ \mid Σ_{y,b} \mid ψ \rangle = ψ^T \operatorname{Re}(Σ_{y,b})\, ψ, \qquad R_{y,b} := \operatorname{Re}(Σ_{y,b}) = \tfrac{1}{2}(Σ_{y,b} + Σ_{y,b}^T) \succeq 0.$$
Thus `R_{y,b} ∈ Sym_3(ℝ)` is real symmetric PSD, `∑_b R_{y,b} = Re(G) ⪰ 0`, `Tr(Re G) = 1`, and `⟨ψ | Σ_{y,b} | ψ⟩ = 0 ⇔ ψ^T R_{y,b} ψ = 0` (no division by `⟨ψ|G|ψ⟩` occurs, so zero-probability outcomes and rank-`1, 2` marginals are covered with zero gap). Every word `w` excluded by setting `y` certifies `G ∈ K_ℂ(w)` and `Re(G) ∈ K_ℝ(w) := ∑_x PSD_ℝ(ψ_{x, w_x}^⊥)`. Hence `G ∈ W_ℂ := ⋂_w K_ℂ(w) ⇒ Re(G) ∈ W_ℝ := ⋂_w K_ℝ(w)`.

- **Configuration `Peres-33 p7 = [0, 10, 11, 12, 13, 14, 15]`:** Read-only pinned verbatim to `alice_z2` (ordered `[0, 11, 15, 10, 13, 12, 14]`) in `round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json`.
  - `7` real orthonormal bases over `ℤ[√2]^3`, **`21`** pairwise non-parallel rays (`C(21, 2) = 210` nonzero cross products), `3^7 = 2,187` Alice outcome words.
  - Exhaustive cross products yield **`85`** distinct special lines with incidence histogram **`{2: 36, 3: 40, 4: 9}`** (`36·1 + 40·3 + 9·6 = 210 = C(21, 2)`), plus **`21`** orthogonal planes `ψ_r^⊥`, forming the complete **`106`-generator** set. Every nonzero rank-1 real component `u u^T` of `R_{y,b}` hitting a nonempty word set `S_y` has `dim span Z(u) ∈ {1, 2}`, hence lies in either a plane (`dim = 1`) or a unique special line (`dim = 2`) of `E(S_y) := ⋂_{w ∈ S_y} hit(w) ⊆ {0..105}`. Thus `Re(G) ∈ cone(E(S_y))`.
  - **Symmetry group `SO(3, ℤ)` (`|G| = 24`, projective `O(3, ℤ)/{±I}`):** All `24` signed permutation matrices with `P^T P = I_3, det P = +1`; identity, inverses, `24×24` closure, and exact ray/line/incidence/word equivariance are verified explicitly.
- **Upper-bound witness (`Peres-33 7×7 = 49`, read-only pinned):** Bob's `7` settings (`6` real ONBs `b6 = [2, 3, 8, 9, 5, 6]` + `1` four-outcome regular tetrahedron POVM `{(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)}`, unit-ray weights `3/4` each) satisfy exact completeness `∑_o w_o (v_o v_o^T)/‖v_o‖^2 = I_3` over `ℚ(√2)`, **`49 / 49`** exact quantum win probabilities `= 1` at `|Φ_3⟩` (`G = I_3/3`, note `F_{y,b}^T = F_{y,b}` because all effects are real symmetric), **`2,187 / 2,187`** forward words excluded (`[855, 855, 855, 855, 855, 855, 747]`, `drop1 = [36, 36, 36, 36, 36, 36, 48]`, multiplicity histogram `{1: 264, 2: 648, 3: 807, 4: 444, 5: 24}`), and **`2,916 / 2,916`** reversed words (`3^6 · 4`) excluded by Alice's `p7`.

**Frozen Wave 1 Read-Only SHA-256 Pins Checked by `verify_peres33_p7_r8.py`:**

| File (read-only) | Bytes | SHA-256 |
|---|---:|---|
| `round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json` | `10,359` | `22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb` |
| `round8/hunt_alg_povm/certs/flagships_zsqrt2_r8.json.gz` | `88,825` | `79b0a2a47910b957ed828cb197a332a68d967f2051910530e7fb3da291fae8bf` |
| `round8/hunt_alg_povm/certs/peres33_emptyw_zsqrt2_r8.json.gz` | `373,374` | `cdaa89fb923692d9453f24c35a9a08d902184c31486ebe471729d1ff373e456f` |

---

## 2. Exact All-State Lower Bounds for `Peres-33 p7`: `min(p7) = f_cov(p7, G) = 7` (`exact`)

Both Theorems P1 and P2 share a single compact pure-`ℤ^6` certificate `certs/cert_peres33_p7_allstate_r8.json.gz` (`10,678 B`, SHA-256 `3957c6266d48000e5b4cc989bf2e3dfbd63a178a83921986f40b7998c5dcc58d`):
- **`10`** unique base single-word dual cuts `C_{cid} ∈ Sym_3(ℤ) ∩ K_ℝ(w_{cid})^*`, supported on only **`8`** distinct words out of `2,187` (`max_bits = 21`), all `10 / 10` referenced (`0` unused).
- **`90`** maximal `SO(3, ℤ)`-orbit dual separators `F_{sid} ⊆ {0..105}`, each providing `H_{sid} ∈ Sym_3(ℤ) ∩ cone(F_{sid})^*` (`max_bits = 30`) and positive integer weights `wt_i > 0` (`max_bits = 14`) such that **`M := -(H_{sid} + ∑_i wt_i · g_i(C_{cid_i})) ≻ 0`** (strict `3×3` integer SPD; min numerical margin `t = 0.007522659`, `numerical` diagnostic). If any nonzero `G_r ⪰ 0` (rank `1, 2,` or `3`) belonged to `cone(F_{sid}) ∩ W_ℝ(p7)`, then `Tr((H_{sid} + ∑ wt_i g_i(C_{cid_i})) G_r) ≥ 0`, contradicting `Tr(M G_r) > 0`. All `90 / 90` separators are referenced (`0` unused).

### 2.1 Theorem P1 — Complete `orb 27` Hypergraph & `25`-Word Pigeonhole Proof of `min(p7) = 7` (`exact`)
Let `orb 27 := SO(3, ℤ) · (0, 0, 1, 0, 1, 1, 1)` (`|orb 27| = 24`). Across **all** states `G ∈ W_ℂ(p7)` (tested in the union relaxation `cone(E(S)) ∩ W_ℝ(p7) ≠ ∅`):
1. **`k = 2` (`C(24, 2) = 276` pairs):** `7` certified `SO(3, ℤ)`-orbit separators eliminate **`96`** pairs, leaving **`180`** feasible pairs (`9` orbits).
2. **`k = 3` (`504` candidate triangles among the `180` feasible pairs):** `19` certified `SO(3, ℤ)`-orbit separators eliminate **`440`** triangles, leaving **`64`** feasible triples (`4` orbits).
3. **`k = 4` (pure combinatorics, `0` extra separators):** Exhaustive enumeration of all `4`-subsets whose four triples lie in those `64` yields **exact count `6`**, a single pairwise-disjoint partition `S_0 ⊔ … ⊔ S_5 = orb 27`! Each `S_y` has `|E(S_y)| = 3` lines and `0` planes, equal to Bob's `6` orthonormal bases **`b6 = [2, 3, 5, 6, 8, 9]`**.
4. **`k = 5` (pure combinatorics):** **`0`** feasible `5`-subsets exist (`|S_y ∩ orb 27| ≤ 4` for every setting `y`).
5. **Tetrahedron-unique words (`48` words = `orb 2 [12] ∪ orb 7 [24] ∪ orb 15 [12]`, seeds `(0,0,0,0,0,1,1)`, `(0,0,0,0,1,1,1)`, `(0,0,0,1,1,1,1)`):** For every `y ∈ {0..5}` and every `w*` among these `48` words, `|E(S_y ∪ {w*})| ≤ 2` (`0` planes), covered by the `SO(3, ℤ)` images (`18` concrete pairs) of **`3`** certified rank-`2` line-pair separators. Thus `w* ∈ S_y ⇒ |S_y ∩ orb 27| ≤ 3`.
6. **Pigeonhole (`25` words = `orb 27 ∪ {w*}`):** If `K = 6` arbitrary finite complex Bob POVMs exclude `orb 27 ∪ {w*}`, pick `y_0` excluding `w*`. Then `|⋃_{y=0}^5 (S_y ∩ orb 27)| ≤ 3 + 5 · 4 = 23 < 24`, contradiction. Hence **`min(p7) ≥ 7`**; combined with `Peres-33 7×7 = 49`, **`min(p7) = 7` two-sided exact**.

*(Note: `independent_verify_peres33_p7_r8.py` pushes the dual matrices `P H P^T` forward and checks **all `96` concrete pairs, all `440` concrete triangles, and all `18` concrete rank-`2` line pairs** directly on `orb 27` with zero symmetry trust.)*

### 2.2 Theorem P2 — Exact All-State Fractional Optimum `f_cov(p7, G) = 7` (`exact`)
Assign `SO(3, ℤ)`-invariant integer weights (`den = 24`) to just **`2` disjoint orbits (`48` words out of `2,187`)**:

| Orbit Seed Word `(w_0, …, w_6)` | Orbit Size | Weight (`num / 24`) | Reduced | Orbit Sum (`num`) | Covered By in `7×7` |
|---|---:|---:|---|---:|---|
| `(0, 0, 1, 0, 1, 1, 1)` (`orb 27`) | `24` | `6 / 24` | `1 / 4` | `144` | `bob[0..5]` (`4` each, `4·6 = 24`) |
| `(0, 0, 0, 0, 1, 1, 1)` (`orb 7`) | `24` | `1 / 24` | `1 / 24` | `24` | `bob[6]` (all `24`, `24·1 = 24`) |
| **Total (`2` disjoint orbits)** | **`48`** | — | — | **`168 = 7 × 24`** | **All `7` settings hit `24 / 24 = 1`** |

An explicit **`2,859`-node** `SO(3, ℤ)`-orbital word-branching proof tree (`B = 1,429`, `C = 1,227`, `W = 203`, `max_depth = 48`, `tau_num = 25`, `max_w_pruned = 24 / 24`) certifies that **no** single arbitrary finite complex Bob POVM at **any** state `G ∈ W_ℂ(p7)` (even in the union-family relaxation where each setting chooses its own `G_y ∈ W_ℂ(p7)`) excludes weight `≥ 25 / 24`. Soundness of the `["W"]`, `["C", sid, sym]`, and `["B", qi0, left, right]` nodes holds because any setting excluding `S_y` satisfies `Re(G) ∈ cone(E(S_y ∩ Q))`, deterministic absorption of `qi ∈ rem` with `cur_em ⊆ hit(qi)` preserves `cur_em` and only increases weight, and `H`-invariance plus exact orbit-stabilizer `|orb| · |Stab_H(qi0)| = |H|` are verified at every node. Therefore **`f_cov(p7, G) ≥ 168 / 24 = 7`** for all `G ∈ W_ℂ(p7)`, and exact complementary slackness (`bob_setting_weights = [24]*7`, multiplicity `1` on all `48` support words) pins **`f_cov(p7, I_3/3) = 7`**.

### 2.3 Theorem P3 — Exact `6`-Setting `orb 27` State & Measurement Rigidity (`exact`)
Suppose `ρ ∈ PSD(ℂ^3_A ⊗ ℋ_B)` (`Tr ρ = 1`) satisfies `G = Tr_B(ρ) ∈ W_ℂ(p7)` and **six** arbitrary finite complex Bob POVMs exclude all `24` words of `orb 27`. By Thm P1, up to permutation the `6` settings uniquely partition `orb 27` into `{S_0, …, S_5}` with `E(S_y) = b6[y]` (`3` orthogonal real lines, `0` planes). For every nonzero eigenvector `u ∈ ℂ^3` of any complex steered operator `Σ_{y,b} ⪰ 0`, the real ray set `Z(u)` hits all `4` words of `S_y`, forcing `dim span_ℂ Z(u) = 2` (since no plane is in `E(S_y)`); the complex cross product of two independent real rays is parallel to a **real** line `ℓ ∈ b6[y]`, so `|u⟩⟨u| = |ℓ⟩⟨ℓ|` is purely real rank-`1`. Hence every `Σ_{y,b}` — and thus `G = ∑_b Σ_{y,b}` — is diagonal in **all `6` orthonormal bases `b6`**. Exact `ℚ(√2)` Gaussian elimination (forward in primary, reverse-column in independent) proves the `18` off-diagonal equations `⟨v_{y,a} | G | v_{y,b}⟩ = 0` (`a < b`) have full rank **`5`** on the `5` traceless real symmetric coordinates **and** full rank **`3`** on the `3` skew-symmetric imaginary coordinates (`5 + 3 = 8`). Therefore **`G = I_3 / 3` uniquely** (`Re G = I_3/3` and `Im G = 0`), every pure component `|ψ_j⟩` of `ρ` is maximally entangled (`(I_3 ⊗ V_j)|Φ_3⟩`), and after merging parallel outcomes Bob's `6` steered settings uniquely equal `{(1/3)|v_{y,a}⟩⟨v_{y,a}|}` (`b6`).

---

## 3. Exact Full-Complex Self-Testing of `b6` (`W_ℂ = {I_3/3}`), the `Im(G)` Subtlety, and `min(b6) ≥ 13` (`exact`)

All certificates in §3–§4 live in `certs/cert_b6_and_wgeom_r8.json.gz` (`26,814 B`, SHA-256 `e270e524b3124fa9e83fd7c8dc57ab17587ea6b277843a97530026db5dede814`).

### 3.1 Real-vs-Complex `Im(G)` Subtlety and Positive Witness `G_im ∈ W_ℂ(p7)` (Theorem B2, `exact`)
For **real** Alice measurements, real-part projection `R_x = Re(Σ_x)` only certifies `Re(G) ∈ W_ℝ`. In general, a Hermitian matrix `G = I_3/3 + i A` (`A` nonzero real skew-symmetric, eigenvalues `1/3 ± ‖a‖_2, 1/3`) is **NOT** maximally entangled even though `Re(G) = I_3/3`! **Peres-33 `p7` itself proves this distinction is strict:**

- **Theorem B2 (`exact`):** Let `G_im := I_3/3 + (1/24) i (E_{01} - E_{10}) = (1/24)(8 I_3 + i(E_{01} - E_{10}))`. Its exact characteristic polynomial `(1/3 - λ)((1/3 - λ)^2 - 1/576) = 0` gives **strictly positive, distinct eigenvalues `(3/8, 1/3, 7/24)`** (genuinely non-maximally entangled, `Re(G_im) = I_3/3`, `Im(G_im) ≠ 0`). Under the `8`-element dihedral subgroup `D_4 ≤ SO(3, ℤ)` preserving `G_im` up to complex conjugation (`P A_{01} P^T = ±A_{01}`), all `2,187` words of `p7` split into **`291`** orbits; `cert_b6_and_wgeom_r8.json.gz` certifies an explicit exact `ℤ[√2, i]` Hermitian PSD decomposition `∑_{x=0}^6 R_x = den · (8 I_3 + i(E_{01} - E_{10}))` with `R_x v_x = 0` (`max den bits = 21`) for all `291 / 291` orbits, proving **`G_im ∈ W_ℂ(p7)`**. *(Numerical Clarabel SOCP estimates the imaginary boundary of `W_ℂ(p7)` near `ε ≈ 0.080845` along `i(E_{01}-E_{10})` and `ε ≈ 0.070044` along `i(E_{01}-E_{10}+E_{12}-E_{21}+E_{20}-E_{02})/√3`, `numerical`.)*

### 3.2 Theorem B1 — Full-Complex `W_ℂ = {I_3/3}` for ALL `4` Live `b6`-Family Orbits (`11` Configs, `exact`)
Despite the general `Im(G)` subtlety above, `b6 = [2, 3, 5, 6, 8, 9]` (ordered `[2, 3, 8, 9, 5, 6]` in `bob_z2`) **and all three of its live `m = 7` `Peres-33` supersets** rigidly self-test **`G = I_3 / 3` in full complex `ℍ_3(ℂ)`** (both `Re(G) = I_3/3` **and** `Im(G) = 0`):

- **Proof of `Re(G) = I_3/3`:** For each orbit we give traceless real symmetric cuts `H_k ∈ Sym_3(ℤ[√2]) ∩ K_ℂ(w_k)^*` with strictly positive integer weights `wt_k > 0` satisfying `∑_k wt_k H_k = 0` identically and **`rank_{ℚ(√2)}({H_k}) = 5`** (full traceless `Sym_3` space). Since `Tr(H_k G) = Tr(H_k Re G) ≥ 0` and `∑_k wt_k Tr(H_k G) = 0`, we obtain **`Tr(H_k G) = 0` for every `k`**, forcing **`Re(G) = I_3 / 3`**.
- **Two independent proofs of `Im(G) = 0`:**
  1. **Complementary slackness (covers all `4` orbits):** For any cut `H_k` whose `2×2` real symmetric restriction `H_k|_{v_x^⊥} ⪰ 0` has **`rank ≥ 1`** for **every** `x ∈ {0..m-1}`, `0 = Tr(H_k G) = ∑_x Tr(H_k Σ_x)` with complex Hermitian `Σ_x ⪰ 0` supported on `v_x^⊥` forces `Σ_x = 0` (when `rank = 2`) or `Σ_x = c_x u_x u_x^T` with `c_x ∈ ℝ_{≥ 0}` and a **real** kernel vector `u_x ∈ ℝ^3` (when `rank = 1`, since `H_k|_{v_x^⊥}` is real symmetric). Thus every `Σ_x` is purely real, so **`Im(G) = ∑_x Im(Σ_x) = 0`**.
  2. **Direct coplanar Hermitian dual cuts (no CS needed, covers all `3` axes on `b6`, `b6+B_0`, `b6+B_1`, and axis `1` on `b6+B_{10}`):** Whenever all rays of a word `w` satisfy `v_x[k] = 0` (lie in `e_k^⊥`), both Hermitian dual matrices `±i [e_k]_×` restrict identically to `0_{2×2}` on every `v_x^⊥`, directly enforcing `±Tr(i[e_k]_× G) ≥ 0 ⇒ Im(G_{ij}) = 0` (`{i, j} = {0, 1, 2} \ {k}`).
- **Bonus `3`-word napkin proof for `b6` (and `b6 + B_0`):** Just the **`3` diagonal matrices** `H_k = I_3 - 3 e_k e_k^T` on `w_0 = (0,0,2,2,2,2)`, `w_1 = (2,2,0,0,1,1)`, `w_2 = (1,1,1,1,0,0)` (every `2×2` restriction is literal diagonal integer `diag(3,3)`, `diag(1,0)`, or `diag(0,1)`!) give `G_{00}, G_{11}, G_{22} ≤ 1/3 ⇒ G_{ii} = 1/3`, and complementary slackness immediately forces `Σ_{e_k} = 0`, unique real rank-`1` weights `α = β = γ = δ = 1/12` (verified `rank = 4`), `Im(G) = 0`, **and** `Re(G_{ij}) = 0` simultaneously!
- **Mixed states & ancillas:** If any mixed state `ρ = ∑_j p_j |ψ_j⟩⟨ψ_j|` (`p_j > 0`) wins with zero error, every pure component `|ψ_j⟩` also wins with zero error, hence `Tr_B(|ψ_j⟩⟨ψ_j|) ∈ W_ℂ = {I_3/3}`, so `d_B ≥ 3` and every `|ψ_j⟩` is maximally entangled (`(I_3 ⊗ V_j)|Φ_3⟩`).

| Orbit Label | `m` | Peres-33 Indices | `O(3,ℤ)` Size | Traceless Cuts (weights) | `rank_{ℚ(√2)}` | `rank ≥ 1` CS Words | Coplanar `±i[e_k]_×` Axes | Exact `W_ℂ` |
|---|---:|---|---:|---|---:|---:|---:|---|
| `b6` | `6` | `[2, 3, 5, 6, 8, 9]` | `1` | `9` (`3` diag + `6` `±E_{ij}`, all wt `1`) | `5` | `3` | `3` (`x, y, z`) | **`{I_3/3}`** |
| `b6_plus_B0` | `7` | `[0, 2, 3, 5, 6, 8, 9]` | `1` | `9` (`3` diag + `6` `±E_{ij}`, all wt `1`) | `5` | `3` | `3` (`x, y, z`) | **`{I_3/3}`** |
| `b6_plus_B1` | `7` | `[1, 2, 3, 5, 6, 8, 9]` | `3` | `12` (`SO(3,ℤ)·H_0`, all wt `1`) | `5` | `12` | `3` (`x, y, z`) | **`{I_3/3}`** |
| `b6_plus_B10` | `7` | `[2, 3, 5, 6, 8, 9, 10]` | `6` | `11` (`off_02_-1` wt `4` + `10` `h12` wts `1,2`) | `5` | `10` | `1` (`y`) | **`{I_3/3}`** |

*(Here `H_0 := [[-2, -√2, -√2], [-√2, 1, -1], [-√2, -1, 1]] ∈ Sym_3(ℤ[√2])`, whose `SO(3, ℤ)` orbit has size `12` and sums identically to `0`.)*

### 3.3 Complete `Peres-33` `m = 5, 6, 7` Classification (`1,278 / 1,278` Orbits = `23,816 / 23,816` Configs, `exact`)
Combining pinned Wave 1 certificates (`flagships_zsqrt2_r8.json.gz` and `peres33_emptyw_zsqrt2_r8.json.gz`, `#87`/`#89`) with Theorems P1, P2, B1, and B2:
- **`1,273` orbits (`23,804` configs):** `W_ℂ = ∅` (`m=5`: `249 / 4,368`; `m=6`: `431 / 8,007`; `m=7`: `593 / 11,429`, Wave 1 `exact`).
- **`4` orbits (`11` configs — `b6`, `b6+B_0`, `b6+B_1`, `b6+B_{10}`):** **`W_ℂ = {I_3/3}`** (Thm B1 `exact`; Wave 1 root cliques `min ≥ 8` [`m=6`] and `min ≥ 7` [`m=7`], upgraded for `b6` below).
- **`1` orbit (`1` config — `p7 = [0, 10..15]`):** **`W_ℂ(p7)` full `8`-dim** (`Re G ≠ I_3/3` and `G_im ∈ W_ℂ(p7)` by Thm B2), **`min(p7) = f_cov(p7, G) = 7`** (Thms P1 & P2 `exact`).
- **Total:** **`1,278 / 1,278` orbits = `23,816 / 23,816` configs (`100.0000%`) certified exact all-state.**

### 3.4 Theorem B3 — Exact All-State `13`-Clique for `b6` (`min(b6) ≥ 13`, `exact`)
Because `W_ℂ(b6) = {I_3/3}` (Thm B1), certifying `I_3/3 ∉ cone(E(w_i, w_j))` via an exact integer matrix `H ∈ Sym_3(ℤ) ∩ cone(E(w_i, w_j))^*` with `Tr(H) < 0` on every pair of a `13`-word set (`3` `diag` words + `6` paired `h12` reps corresponding to `p7[1..6]` + `4` axis-`0` words `(0,0,1,2,2,2), (0,0,2,1,2,2), (0,0,2,2,1,2), (0,0,2,2,2,1)`) over `b6`'s exhaustively rebuilt `15` rays and `63` special lines proves **`min(b6) ≥ 13`** over **all** complex states and all finite complex Bob POVMs (`78 / 78` exact pairs verified, **`max_bits = 8`**), upgrading Wave 1's root `8`-clique by `+5`. *(Note: the exact optimal integer `min(b6)` is `≥ 13`; since `6 × 13 = 78 ≫ 45`, pinning the upper bound above `13` was not needed.)*

---

## 4. Theorem W1 — Exact Outer Facet Geometry of `W_ℝ(p7)` (`exact`)

Using only **`2`** base `ℤ^6` single-word cuts (on `2` distinct words, `max_bits = 21`, conjugated by `SO(3, ℤ)`), `cert_b6_and_wgeom_r8.json.gz` verifies `(ub_num · scale) I_3 - (ub_den · scale) D - ∑ wt_i g_i(C_{cid_i}) ⪰ 0` (`3×3` integer PSD, all `7` principal minors `≥ 0`) for `6` linear objectives, giving exact bounds valid for every `G ∈ W_ℂ(p7)` (by `SO(3, ℤ)` symmetry, holding for all `i ≠ j` and all `4` even-minus sign choices `s_k ∈ {x+y+z, x-y-z, -x+y-z, -x-y+z}`):

| Quantity | Exact Rational Bound (`exact`) | Rounded Safe Bound | Numerical Opt (`numerical`) |
|---|---:|---:|---:|
| `G_{ii}` (upper) | `≤ 1911 / 5000` | `≤ 0.3822000` | `0.381798352` |
| `G_{ii}` (lower) | `≥ 703 / 2500` | `≥ 0.2812000` | `0.281508441` |
| `|Re G_{ij}|` (`i ≠ j`) | `≤ 67 / 1000` (`2|·| ≤ 67/500`) | `≤ 0.0670000` | `0.066832755` (`2· = 0.133665509`) |
| `|G_{ii} - G_{jj}|` | `≤ 39 / 500` | `≤ 0.0780000` | `0.077737339` |
| `s_k = Re(G_{01}+G_{02}+G_{12})` (upper) | `≤ 19 / 250` (`2· ≤ 76/500`) | `≤ 0.0760000` | `0.075877567` (`2· = 0.151755134`) |
| `-s_k = -Re(G_{01}+G_{02}+G_{12})` (upper) | `≤ 143 / 1000` (`2· ≤ 143/500`) | `≤ 0.1430000` | `0.142857961` (`2· = 0.285715921`) |
| **`λ_min(Re G)`** (Gershgorin `g_lb - 2 off_ub`) | **`≥ 92 / 625`** | **`≥ 0.1472000`** | `> 0` (`rank(Re G) = 3`) |
| **`‖Re G - I_3/3‖_F^2`** | **`≤ 20097 / 1000000`** | **`≤ 0.0200970`** | `≈ 0.0136231` |
| **`‖Re G - I_3/3‖_F`** | **`≤ √(20097)/1000`** | **`≤ 0.1417639`** | `0.116717905` (`#87`) |

*(Frobenius proof: `∑_i (G_{ii} - 1/3)^2 = (1/3) ∑_{i<j}(G_{ii} - G_{jj})^2 ≤ (2/3)(39/500)^2 = 507/125000`, and `4(x^2+y^2+z^2) = ∑_{k=1}^4 s_k^2` where `∑ s_k = 0` and `-c ≤ s_k ≤ b` with `b = 19/250`, `c = 143/1000` satisfying `0 < b ≤ c < 2b`; by convexity of `∑ s_k^2`, the unique extreme-point orbit of `{s ∈ [-c, b]^4 : ∑ s_k = 0}` is permutations of `(-c, b, b, c - 2b)`, giving `2(x^2+y^2+z^2) ≤ (c^2 + 2b^2 + (c-2b)^2)/2 = 16041/1000000`, and `507/125000 + 16041/1000000 = 20097/1000000`. Note the chirality asymmetry `b = 0.076` vs `c = 0.143 ≈ 1/7`: `O(3, ℤ)` maps `x+y+z` only to the 4 even-minus signs, never to `-(x+y+z)`.)*

---

## 5. Dual Independent Verification, Negative Controls, and Manifest

1. **Primary verifier ([verify_peres33_p7_r8.py](verify_peres33_p7_r8.py)):** Pure Python 3.9 stdlib (AST-checked, zero repo imports, zero float literals/calls, zero unused top-level defs), forward pure-`ℤ` Bareiss/Sylvester SPD, `ℤ[√2]` `2×2` minors, forward `ℚ(√2)` RREF, recursive orbital tree replay with explicit `H`-invariance checks at every node, deterministic receipt diff against `results/peres33_p7_exact_summary_r8.json`, **`36 / 36` hostile negative controls rejected**.
2. **Independent secondary verifier ([independent_verify_peres33_p7_r8.py](independent_verify_peres33_p7_r8.py)):** Zero shared code, pure Python 3.9 stdlib (AST-checked zero float literals/calls, zero unused defs), **reverse-order (`2 → 1 → 0`) exact `Fraction` `LDL^T`** with full `L D L^T == M` reconstruction, **reverse-pivot `ℚ(√2)` Schur complement** for `2×2` plane PSD, **zero-symmetry-trust concrete `P H P^T` replay** of all `96` pairs + `440` triangles + `18` rank-`2` pairs in Thm P1, **iterative stack-based** tree replay of Thm P2 (`2,859` nodes), **reverse-column `ℚ(√2)` RREF** for Thms P3 & B1, **explicit `3×3` `ℤ[√2, i]` Hermitian matrix reconstruction** `R_x = U_x P_x U_x^T` (`291 × 7 = 2,037` matrices, 7-minor Hermitian PSD + `R_x v_x == 0`) for Thm B2, **`16 / 16` independent negative controls rejected** (`52` total across both verifiers).

**One-command sandboxed replay:**
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/peres33_p7_exact && bash verify_all.sh
```

**Directory Manifest (`10` files total, `9` hashed in `SHA256SUMS`):**
- `verify_peres33_p7_r8.py` — Standalone primary exact verifier (`36` neg ctrls)
- `independent_verify_peres33_p7_r8.py` — Standalone zero-shared-import independent verifier (`16` neg ctrls)
- `verify_all.sh` — One-command sandboxed replay (AST + `-O`/`PYTHONOPTIMIZE=1` + dual verifiers + diff + `SHA256SUMS` + hygiene)
- `build_peres33_p7_certs.py` — Non-trusted offline certificate builder (uses numpy/scipy/clarabel)
- `certs/cert_peres33_p7_allstate_r8.json.gz` (`10,678 B`) — Exact `p7` all-state cert (Thms P1, P2, P3)
- `certs/cert_b6_and_wgeom_r8.json.gz` (`26,814 B`) — Exact `b6` family self-tests, `G_im` witness, `b6` `13`-clique, `W_ℝ(p7)` facets (Thms B1, B2, B3, W1)
- `results/peres33_p7_exact_summary_r8.json` — Deterministic exact JSON summary written by primary verifier
- `results/peres33_p7_numeric_diag_r8.json` — Non-load-bearing `numerical` diagnostic receipt
- `REPORT.md` — This report
- `SHA256SUMS` — SHA-256 manifest of the `9` hashed files above
