# Round 8 Wave 2 Report — `round8/mubf6_exact/`

**Status:** Complete & independently stdlib-verified (`python3 -B` 3.9.6, zero external/repo imports, sandboxed).  
**Global PC-1816 status (`literature` / `negative search`):** No zero-error game with product `≤ 44` overall (nor all-real game with product `≤ 48`) was found; global minimum remains **OPEN** at Cabello's `5 × 9 = 45` (best known all-real game in repo remains `Peres-33 7 × 7 = 49` from Wave 1 `round8/hunt_alg_povm/`).

---

## 1. Executive Summary

| Deliverable | Claim Label | Main Result | Certificate / Receipt | Size (bytes) |
|---|---|---|---|---:|
| **`mubf6_75_m7` (`E57 [0,10,11,12,14,16,19]`, `m=7, K=6`)** | `exact` | **`f_cov(G) ≥ 27/4 = 6.75 > 6`** (`min ≥ 7`, no `7×6 = 42` game) over **all** complex pure/mixed states (incl. rank-deficient marginals `G = Tr_B(ρ)`) and **all** finite complex Bob POVMs (even union-family relaxation) | `certs/cert_mubf6_75_allstate_r8w2.json.gz` (`799517b5...`) | `643,039` |
| **Wave 1 + Wave 2 `ℤ[√-3]` flagship suite completion** | `exact` | **`13 / 13` canonical `Stab(Titov-12)` orbits (`126` configs) = `50 / 50` (`100.00%`) specs** certified exact all-state (`12` Wave 1 orbits [`123` cfgs, `49` specs] + `mubf6_75_m7` [`1` orbit, `3` cfgs, `1` spec]) | Pins `round8/hunt_alg_povm/certs/flagships_zsqrt3_r8.json.gz` (`04da2ef8...`) | read-only pin |
| **Reversed `Peres-33 7×7 = 49` (`b6 + tet`, `m=7, K=6`)** | `exact` | Two-sided **`min = f_cov = 7`** over all complex states & arbitrary finite complex POVMs (`21`-pair pure-`ℤ^6` root `7`-clique + exhaustive `2,916/2,916` reversed word cover by `p7` w/ 1-to-1 CS bijection `[0,5,6,3,4,1,2]`) | `certs/cert_b6tet_allstate_r8w2.json.gz` (`72afb915...`) | `17,933` |
| **Full complex self-test `W_ℂ(b6 + tet) = {I_3/3}`** | `exact` | `12`-matrix `ℤ[√2]` traceless `det = -8` proof of **`Re(G) = I_3/3` AND `Im(G) = 0`** + kernel-basis rigidity forcing all `6` non-standard `p7` ONBs `A_1..A_6` (corollary: `W_ℂ(b6) = {I_3/3}`, independently complementing sibling `#99`) | Embedded in `cert_b6tet_allstate_r8w2.json.gz` (`self_test_W_C_z2`) | embedded |
| **`b6/p7` + polyhedral / `Peres-33` POVM `m = 7..11` sweep** | `numerical` / `negative search` | `56` configs (`49` `comp=True`, `7` `comp=False`; `48` in-library `Peres-33` 4-outcome real POVMs discovered); `0` `< 49` all-real games (best = `49` at `b6+tet0`); `2` raw sampled `a44` alarms resolved → **`0` final unresolved alarms** | `results/b6_extensions_sweep_r8w2.json` | `42,039` |

- **Total compressed certificates:** `643,039 + 17,933 = 660,972 B` (`0.630 MiB`, **`79×` under** the `50 MiB` budget).
- **Notation hygiene:** Conjugate transpose is written `F^\dagger`, entrywise complex conjugate `\overline{F}` (so Hermitian `F` satisfies `\overline{F} = F^T`). Every dual PSD check distinguishes **distinct dual matrices `M`** from **total PSD/line evaluations**.

---

## 2. Exact All-State Closure of `mubf6_75_m7` (`exact`)

**Configuration:** `mubF6_s6:000|001|002|004|010|013` = `E57` bases `[0, 10, 11, 12, 14, 16, 19]` (`m = 7`, target `K = floor(44/7) = 6`, `|Stab_{G_{432}}| = 36` unitary/antiunitary monomial symmetries, `Stab(Titov-12)` orbit size `3`).  
**Geometry (`exact` over `ℤ[√-3]`):** `21` pairwise non-parallel unit rays (`7` ONBs), `111` special lines `u = \overline{\psi_i \times \psi_j}` (`132` generators total: `111` lines + `21` planes `\psi_r^\perp`), incidence histogram `{2: 93, 3: 9, 5: 9}`, `3^7 = 2,187` Alice words partitioning into `69` `G_{36}`-orbits (`1` of size `9`, `15` of size `18`, `53` of size `36`).

### 2.1 Non-Maximal Subtleties Diagnosed (`numerical` diagnostic, non-load-bearing)
- From `results/initial_probe_r8w2.json`: `W(mubf6_75_m7)` is non-trivial (`max ||G - I_3/3||_F = 0.133229`, `min eig = 0.225485`, diagonal ranges `[0.27273, 0.4]` across all three coordinates; `10/10` extreme non-maximal probes excluded at `K = 6` via `kpart_refute`).
- At `I_3/3`, restricted CG reached `LP = 7.5` (`MILP_ub = 9` on harvested columns). Pure `I_3/3`-seeded weightings (e.g., `orb([0,0,0,1,1,0,1]) ∪ orb([0,0,1,2,0,0,2])`) fail the union-family relaxation at genuine non-maximal `G ∈ W_ℂ` (`dI ≈ 0.105–0.107`), where `11`-line cone columns achieve weight fraction `1/6` exactly.
- Solving `G_{36}`-symmetric union-family CG across `I_3/3` and extreme `W` witnesses revealed a sharp **2-orbit (`72`-word)** weighting supported on `orb([0,0,0,1,1,0,1])` (size `36`) and `orb([0,0,0,1,2,0,2])` (size `36`).

### 2.2 Exact `ℤ[√-3]` / `ℤ^9` Orbital Word-Branching Certificate (`exact`)
File: `certs/cert_mubf6_75_allstate_r8w2.json.gz` (`643,039 B`, SHA-256 `799517b58f0a5890e4270bbd97fcad633d89e83953485d1357b34b7d228f760b`, built in `60.62 s` via `build_mubf6_cert_r8w2.py --procs 6`; metadata in `results/mubf6_75_build_r8w2.json`).

- **Candidate:** `2orb_20_30_2_1_tau17` — integer `G_{36}`-invariant weights:
  - `G_{36} · (0, 0, 0, 1, 1, 0, 1)` (`36` words), weight `2` each (`72`),
  - `G_{36} · (0, 0, 0, 1, 2, 0, 2)` (`36` words), weight `1` each (`36`),
  - Support `|Q| = 72` disjoint words, total weight **`W_tot = 108`**, threshold **`tau_num = 17`**, observed maximum weight across all `W`-pruned leaves **`max_single_bob_num = 16`** (`6 × 16 = 96 < 108`).
  - *(Sharpness note, `numerical`: `tau_num = 16` hits a genuine `W`-feasible `6`-generator column of weight `16` at `dI = 0.10723`, so `max_single_bob_num = 16` is tight for the `(2, 1)` weighting on these two orbits.)*
- **Word cuts `C_k ∈ K(w_k)^* ∩ Herm_3(ℤ[√-3])`:** `740` cuts (all `740/740` referenced, zero unused) on `115` distinct Alice words; `740 × 7 = 5,180` exact `2×2` plane PSD evaluations; `max_int_bits(cuts) = 16`.
- **Cone–`W` separators `F_s ⊆ {0..131}`:** `212` separators (compacted via greedy set-cover from `455 → 212`, all `212/212` referenced, tightened to exact pulled-back required unions), each certified by `H_s ∈ Herm_3(ℤ[√-3])` with `u_l^\dagger H_s u_l ≥ 0` (`6,347` line checks), `H_s|_{\psi_p^\perp} ⪰ 0` (`166` plane PSD checks), positive integer weights `c_{s,k} > 0` (`156,669` combination terms), and **`M_s = -(H_s + ∑_k c_{s,k} C_k) ≻ 0` strictly PD** (**`212` distinct strictly PD `3×3` dual matrices `M_s`**). Integer bit widths: `max_bits(h9) = 46`, `max_bits(comb wt) = 38` (overall `max_int_bits = 46`).
- **Soundness for ALL states including rank-deficient marginals:** If `G = Tr_B(ρ) ∈ W_ℂ` (`G ⪰ 0, Tr(G) = 1`, arbitrary rank `1, 2, 3`) and a finite complex Bob POVM `{F_b}` excludes every word in `S ⊆ Q`, every nonzero steered state `G_b = Tr_B((I_3 ⊗ F_b) ρ) ⪰ 0` lies in the orthogonal complement of ≥ 1 ray of every `w ∈ S`, hence in some line/plane generator `g_b ∈ E(S)`, giving `G = ∑_b G_b ∈ cone(E(S)) ∩ W_ℂ`. If `E(S) ⊆ g(F_s)` for some `g ∈ G_{36}` (unitary `D P` or antiunitary `D P \overline{(\cdot)}`, which pushes `G` to `(D P) G^T (D P)^\dagger ∈ PSD_3` with same trace, preserving `W_ℂ` and `cone`), then `Tr(H_s G') ≥ 0` and `Tr(C_k G') ≥ 0` imply `Tr(M_s G') ≤ 0`, contradicting `M_s ≻ 0` and `G' ⪰ 0, Tr(G') = 1`.
- **Proof tree (`W / C / X / B` word-branching):** **`2,508` total nodes** (`W = 170` weight leaves, `C = 0` direct cone leaves, `X = 2,169` orbital forced-exclude nodes, `B = 169` orbital binary splits; `max_branch_depth = 59` counting `B` splits, `max_node_depth = 67` counting `X + B`). Group axioms (identity, closure, inverses of `G_{36}`), orbit-stabilizer identity, and explicit `H`-invariance of `(I, U)` are checked directly by the primary verifier.
- **Exact consequence:** **`f_cov(mubf6_75_m7, G) ≥ 108 / 16 = 27 / 4 = 6.75 > 6`** for every `G ∈ W_ℂ(mubf6_75_m7)` (and across the union-family relaxation), hence **`min(mubf6_75_m7, G) ≥ 7`**.
- **Suite completion (`exact`):** Together with read-only pinned Wave 1 `round8/hunt_alg_povm/certs/flagships_zsqrt3_r8.json.gz` (SHA-256 `04da2ef8be7477dcd148ce5c97a8c0d9046bb4b995eb44f76680f6f9139026e9`, `12` orbits, `123` configs, `49` specs), the entire `ℤ[√-3]` flagship suite is now **`13 / 13` canonical `Stab(Titov-12)` orbits (`126` configs) = `50 / 50` (`100.00%`) specs certified exact all-state**.

---

## 3. Reversed `Peres-33 7×7 = 49` (`b6 + tet`) Exact Two-Sided Bound & Full Complex Self-Test (`exact`)

**Configuration:** `peres33_reversed_b6_plus_tet` (`m = 7`, target `K = floor(44/7) = 6`), obtained by swapping Alice and Bob in the Wave 1 exact all-real `Peres-33 7×7 = 49` zero-error game (`round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json`, read-only SHA-256 pin `22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb`):
- `6` real ONBs `b6 = Peres-33 [2, 3, 5, 6, 8, 9]` (outcome profile `[3,3,3,3,3,3]`, unit-ray weights `1`), plus
- `1` four-outcome regular tetrahedron POVM `tet0 = {(1,1,1), (1,1,-1), (1,-1,1), (1,-1,-1)}` (unit-ray weights `3/4`, summing to `I_3`).
- Geometry (`exact` over `ℤ[√2]`): `19` distinct real rays, `117` special lines (`136` generators), incidence histogram `{2: 108, 3: 6, 6: 3}`, `3^6 × 4 = 2,916` raw Alice words (`500` minimal raysets).

**Dramatic POVM effect (`numerical` baseline from `results/b6tet_build_r8w2.json`):** `b6` alone (`m = 6`, `nr = 15, nl = 63, nw = 125`) has exact `I_3/3` `LP = LB = 14.0` (`MILP = 15`, product `6 × 15 = 90`). Appending the single 4-outcome tetrahedron POVM `tet0` **cuts Bob's required settings by more than half (`15 → 7`, product `90 → 49`)**.

File: `certs/cert_b6tet_allstate_r8w2.json.gz` (`17,933 B`, SHA-256 `72afb9153f4a84f3cfeb522d96e247c368c554aa89dc0dd9f0aec394e1147452`, built in `2.29 s` via `build_b6tet_cert_r8w2.py`; metadata in `results/b6tet_build_r8w2.json`).

### 3.1 Exact Two-Sided Bound `min = f_cov = 7` (`exact`)
- **Lower bound (`21`-pair pure-`ℤ^6` root `7`-clique):** Because all `19` rays of `b6 + tet` are real, for any complex state `ρ` and complex Bob POVM `{F_{y,b}}`, the real part `Re(G_{y,b}) = (G_{y,b} + \overline{G_{y,b}})/2 = (G_{y,b} + G_{y,b}^T)/2 ⪰ 0` preserves zero-error orthogonality against every real ray `v` (`v^T Re(G_{y,b}) v = Re(v^\dagger G_{y,b} v) = 0`) and trace `Tr(Re(G)) = 1`. Thus `W_R(b6 + tet) ⊇ Re(W_ℂ(b6 + tet))` suffices for the covering lower bound.
  - The `7` clique words `[0,0,0,0,2,1,1]`, `[0,0,2,1,2,1,3]`, `[0,0,2,1,1,2,1]`, `[2,1,0,0,2,1,2]`, `[2,1,0,0,1,2,1]`, `[2,1,2,1,0,0,1]`, `[2,1,1,2,0,0,2]` are pairwise mutually incompatible over all `G ∈ W_R(b6 + tet)`: all `C(7,2) = 21` pairs are refuted by exact pure-integer symmetric `ℤ^6` duals `H_{ij}` combining `182` single-word cuts (`3,822` positive linear-combination terms; all `182/182` cuts used; **`21` distinct strictly PD `3×3` dual matrices `M_{ij}`**; `max_bits: cuts = 13, pair_H = 25, pair_wt = 16`, overall `25`).
  - Therefore **`f_cov(b6 + tet, G) ≥ 7`** and **`min(b6 + tet, G) ≥ 7`** over all complex states & arbitrary finite complex POVMs (no `7×6 = 42` game).
- **Upper bound & complementary slackness (`exact`):** Exhaustive check confirms all **`2,916 / 2,916`** raw reversed words (`0` uncovered) are excluded with exact zero error over `ℤ[√2]` by `p7`'s `7` real ONBs (`Peres-33 [0, 10, 11, 12, 13, 14, 15]`). Moreover, each of the `7` clique words is excluded by **exactly one** unique `p7` ONB, forming the exact 1-to-1 bijection **`[0, 5, 6, 3, 4, 1, 2]`**. Hence **`min(b6 + tet) = f_cov(b6 + tet) = 7`**.

### 3.2 Exact Full Complex Marginal Self-Test `W_ℂ(b6 + tet) = {I_3/3}` (`exact`)
Note: Real-part projection alone only pins `Re(G) = I_3/3`; to rule out nonzero skew-imaginary `Im(G)` (which exists e.g. for `p7` itself, cf. sibling `round8/peres33_p7_exact/`, board `#99`), `self_test_W_C_z2` supplies **`12` explicit real symmetric matrices in `ℤ[√2]`** parameterized by axis `c ∈ {0, 1, 2}` (`{j, k} = {0,1,2} \ {c}`) and signs `s_1, s_2 ∈ {±1}`:
- `H^{(c)}(s_1, s_2)[c, c] = -2`, `H[j, j] = H[k, k] = 1`, `H[c, j] = s_1 √2`, `H[c, k] = s_2 √2`, `H[j, k] = -s_1 s_2`.
- Every matrix satisfies **`Tr(H) = 0`** and **`det(H) = -8 ≠ 0`**, and admits a **unique** PSD outcome plane per setting (`84 / 84` checks across `12 × 7` settings), yielding `12` valid single-word dual cuts `H^{(c)}(s_1, s_2) ∈ K(w)^*` with plane-restriction ranks a permutation of `[1, 1, 2, 1, 2, 1, 2]`.
- **Proof of `Re(G) = I_3/3`:**
  1. For each axis `c`, summing the `4` matrices gives `∑_{s_1, s_2} H^{(c)}(s_1, s_2) = -8 e_c e_c^T + 4(I_3 - e_c e_c^T) = 4 I_3 - 12 e_c e_c^T`, so `Tr(H G) ≥ 0` forces `4 - 12 G_{cc} ≥ 0 ⇒ G_{cc} ≤ 1/3` for all `c = 0, 1, 2`. Since `∑_c G_{cc} = 1`, **`G_{00} = G_{11} = G_{22} = 1/3`**, which in turn forces **`Tr(H^{(c)}(s_1, s_2) G) = 0`** for all `12` matrices!
  2. Signed Hadamard combinations on axis `c = 0` isolate `Re(G_{01}) = Re(G_{02}) = Re(G_{12}) = 0` (and independently, the secondary verifier solves the exact `13 × 6` linear system over `ℚ(√2)` via Gaussian elimination to confirm the unique solution `Re(G) = I_3/3`).
- **Proof of `Im(G) = 0` (rigorous complex nullspace rank step):** For any `G ∈ W_ℂ(b6 + tet)` and any of the `12` words `w`, write `G = ∑_{x=0}^6 T_x` with `T_x ∈ PSD_ℂ(\psi_{x, w[x]}^\perp)`. Since `Tr(H G) = 0` and each `H|_{\psi_{x, w[x]}^\perp} ⪰ 0`, every `Tr(H T_x) = 0`. Because `det(H) = -8 ≠ 0`, `H` has no `2`-dimensional nullspace, so `rank(H|_{\psi_{x, w[x]}^\perp}) ∈ {1, 2}` on every plane:
  - if `rank = 2`, then `T_x = 0`;
  - if `rank = 1`, the kernel of the real symmetric operator `H|_{\psi_{x, w[x]}^\perp}` is a **real `1`-dimensional line** `ℝ v_x`, so `T_x = λ_x v_x v_x^T` (`λ_x ≥ 0`) is real symmetric!
  Hence `G = ∑_x T_x` is a real symmetric matrix, so **`Im(G) = 0`** and **`W_ℂ(b6 + tet) = {I_3/3}`**.
- **Corollary 1 (`b6` self-test, `exact`):** Dropping the 7th setting (`tet0`) leaves valid 6-setting words of `b6` (`H^{(c)}(s_1, s_2)` is PSD on all `6` `b6` planes, and `I_3/3 ∈ W_ℂ(b6)`), so **`W_ℂ(b6) = {I_3/3}`** (independently matching Theorem B1 of sibling `round8/peres33_p7_exact/`, board `#99`).
- **Corollary 2 (`A_1..A_6` kernel-basis rigidity, `exact`):** Across the `12` matrices, the `3` distinct rank-1 kernel rays of each `H^{(c)}(s_1, s_2)` form an exact real orthonormal triple equal to one of the `6` non-standard ONBs **`A_1, A_2, A_3, A_4, A_5, A_6`** of `p7` (`self_test_forced_p7_onbs = [1, 2, 3, 4, 5, 6]`), verified explicitly by both verifiers.

---

## 4. Bonus Sweep: `b6 / p7` + Polyhedral & `Peres-33` 4-Outcome POVMs (`numerical` / `negative search`)

Scripts: `sweep_b6_extensions_r8w2.py` (`518.15 s`) + `resolve_2_b6_alarms_r8w2.py` (`129.94 s`). Receipt: `results/b6_extensions_sweep_r8w2.json` (`42,039 B`).

- **In-library 4-outcome real POVMs:** Found **`48`** exact rank-1 4-outcome real `Peres-33` POVMs, supplemented by `tet0`, `tet_{x,y,z}45` (rotated tetrahedra, also in `Peres-33`), `cuboct6`, and `icosa6`.
- **Coverage (`56` configs across `m = 7..11`):**
  - `m = 7`: `10` configs (`10` `comp=True`, `0` `comp=False`)
  - `m = 8`: `22` configs (`20` `comp=True`, `2` `comp=False`)
  - `m = 9`: `12` configs (`10` `comp=True`, `2` `comp=False`)
  - `m = 10`: `7` configs (`5` `comp=True`, `2` `comp=False`)
  - `m = 11`: `5` configs (`4` `comp=True`, `1` `comp=False`)
  - Total: **`56` configs (`49` `comp=True`, `7` `comp=False`)**.
- **All-real `< 49` screen:** **`0` alarms** (`n_alarms_48_real = 0`). Best all-real product remains **`49`** (`7 × 7`, `b6+tet0`); next best is **`56`** (`8 × 7`, e.g., `b6+tet0+bis1`, `b6+tet0+cuboct6`, `b6+tet0+icosa6`, `b6+tet0+p4_0`). Every tested `b6 + tet0 + 1..4` polyhedral/POVM extension stayed pinned at `LP = LB = 7.0`.
- **Global `≤ 44` screen & resolution of `2` raw sampled alarms:** In the initial sweep (`40` non-maximal probes), `2` sampled (`comp=False`) rows triggered raw `alarm_44 = True`. Both were escalated on `nw_pool = 6,000` warm CG + `4` extreme non-maximal probes each (`+8` non-maximal probes → **`48` total non-maximal probes**):
  - `b6+tet0+p7_10+11+12+13` (`m = 11`, `T(11) = 4`, `nr = 31, nl = 236`, `total_min_raysets = 40,500`, `comp = False`): warm `LP = 6.606061`, **Farley `LB = 4.037037 > 4`**, `4/4` extreme non-max excluded (`dI ∈ [0.19154, 0.21793]`, `64.35 s`).
  - `p7+tet0+b2` (`m = 9`, `T(9) = 4`, `nr = 27, nl = 149`, `total_min_raysets = 14,580`, `comp = False`): warm `LP = 7.570027`, **Farley `LB = 4.024253 > 4`**, `4/4` extreme non-max excluded (`dI ∈ [0.06347, 0.14312]`, `65.59 s`).
  - **`final_unresolved_alarms_44 = 0`**. *(Note: because these `2` escalated configurations have `comp = False`, this screening claim is strictly `numerical` / `negative search`, not an exact proof.)*

---

## 5. Independent Dual Stdlib Verification & Negative Controls

Both exact verifiers run on stock macOS `/usr/bin/python3 -B` (3.9.6, **stdlib only**), share **zero imports** with each other or the repository, pass AST audit with **zero unused top-level defs**, **zero float literals**, and **zero `float()` calls**, refuse `-O` and `PYTHONOPTIMIZE=1` (`4/4` CLI checks), enforce strict JSON parsing (reject duplicate keys, float literals in exact certs, `NaN`, `Infinity`), exact key sets, strict `type(x) is int` (including inside integer-list equalities such as `e57_bases`), nonempty lists, non-negative bounds (blocking Python negative-index wraparound), explicit `K == 44 // m`, exact read-only relative path strings, and SHA-256 pins of both frozen Wave 1 certs:

1. **`verify_mubf6_allstate_r8w2.py`** (`5.99 s` standalone):
   - `ℤ[√-3]` exact Sylvester minors (`212` separators, `740` cuts, `G_{36}` axioms + explicit `H`-invariance + iterative DFS word-branching replay).
   - Verifies `13/13` `Stab(Titov-12)` orbits (`126` configs, `50/50` specs) against pinned Wave 1 `flagships_zsqrt3_r8.json.gz`.
   - `ℤ[√2]` exact Sylvester minors (`21` pairs, `182` cuts), `12`-matrix axis-sum + Hadamard `W_ℂ = {I_3/3}` + `A_1..A_6` kernel rigidity + `2,916/2,916` reversed word cover + CS bijection.
   - Reconciles `results/b6_extensions_sweep_r8w2.json` and checks zero drift against `results/mubf6_exact_summary_r8w2.json`.
   - **`44 / 44`** built-in hostile & boundary negative controls rejected.
2. **`independent_verify_mubf6_r8w2.py`** (`2.92 s` standalone: `0.64 s` `mubf6_75_m7` + `0.06 s` `b6+tet` + `selftest`):
   - **Eisenstein `ℤ[ω]` / `ℚ(ω)` arithmetic** (`√-3 = 1 + 2ω`), **reverse-`(2,1,0)` `Fraction` `LDL^\dagger`** with full `L D L^\dagger == M` matrix reconstruction, and **FIFO-BFS** traversal.
   - **Reversed-axis `(e_2, e_1, e_0)` plane bases**, **both** cyclic-`(1,2,0)` integer Bareiss (zero-remainder) **and** reverse-`(2,1,0)` `Fraction` `LDL^T` with full reconstruction, and explicit **`13 × 6` `ℚ(√2)` Gaussian elimination** proving unique `Re(G) = I_3/3` + `Im(G) = 0` + `A_1..A_6` rigidity.
   - **`18 / 18`** built-in hostile negative controls rejected.
3. **Extra out-of-tree `/tmp` gzipped-file hostile controls:** **`40 / 40`** rejected (`20` mutated/malformed `.json.gz` payloads × both verifiers, including duplicate keys, float `tau_num`, `NaN`/`Infinity`, empty objects/lists, path traversal & integer `relpath`, `False` inside `e57_bases`, negative/unsorted `gens`, `bool` weights, negative/duplicate `X`/`B` word indices, stale `F` tag, tampered `det` in `self_test_W_C_z2`). Total: **`102 / 102` hostile controls rejected** (`44 + 18` built-in + `40` extra `.json.gz`).

### One-Command Sandboxed Replay
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/mubf6_exact && bash verify_all.sh
```
Checks `shasum -a 256 -c SHA256SUMS`, `4/4` `-O` / `PYTHONOPTIMIZE=1` rejections, `verify_mubf6_allstate_r8w2.py --selftest`, and `independent_verify_mubf6_r8w2.py --selftest` (runtime `~9 s`, `10×` under the `90 s` budget).

---

## 6. File Manifest (`round8/mubf6_exact/`)

- `certs/cert_mubf6_75_allstate_r8w2.json.gz` (`643,039 B`) — exact `ℤ[√-3]` / `ℤ^9` `G_{36}`-orbital word-branching certificate for `mubf6_75_m7` (`f_cov ≥ 27/4 > 6`).
- `certs/cert_b6tet_allstate_r8w2.json.gz` (`17,933 B`) — exact `ℤ[√2]` / `ℤ^6` two-sided certificate (`min = f_cov = 7`) + `12`-matrix `W_ℂ(b6 + tet) = {I_3/3}` self-test.
- `verify_mubf6_allstate_r8w2.py` — primary standalone stdlib verifier (`44` neg ctrls).
- `independent_verify_mubf6_r8w2.py` — zero-shared-import independent stdlib verifier (`18` neg ctrls).
- `verify_all.sh` — one-command deterministic replay script.
- `build_mubf6_cert_r8w2.py` — builder for `cert_mubf6_75_allstate_r8w2.json.gz` (venv, `≤ 6` cores).
- `build_b6tet_cert_r8w2.py` — builder for `cert_b6tet_allstate_r8w2.json.gz` (venv).
- `sweep_b6_extensions_r8w2.py`, `resolve_2_b6_alarms_r8w2.py` — `m = 7..11` `b6/p7` + polyhedral/POVM bonus sweep scripts.
- `probe_all_r8w2.py`, `quick_diag_r8w2.py` — initial diagnostic scripts.
- `results/mubf6_exact_summary_r8w2.json` (`1,911 B`) — live-verified summary checked for zero drift by `verify_mubf6_allstate_r8w2.py`.
- `results/mubf6_75_build_r8w2.json` — builder metadata for `mubf6_75_m7`.
- `results/b6tet_build_r8w2.json` — builder metadata & `b6` alone baseline (`LP = 14.0, MILP = 15`).
- `results/b6_extensions_sweep_r8w2.json` (`42,039 B`) — `56`-config bonus sweep + `2`-alarm escalation receipt.
- `results/initial_probe_r8w2.json` — initial non-load-bearing probe log (`mubf6_75_m7` `W` span & `b6+tet` probe).
- `REPORT.md` — this report.
- `SHA256SUMS` — deterministic SHA-256 manifest covering every other file under `round8/mubf6_exact/`.
