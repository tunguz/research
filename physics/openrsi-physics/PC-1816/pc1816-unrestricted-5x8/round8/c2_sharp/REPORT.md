# PC-1816 — Round 8 Wave 2 Report (`round8/c2_sharp/`)

> **Scope & Status:** Standalone exact certification package pushing universal `4×B` two-qutrit state bounds **below `Tr(G²) < 0.420`** (both with slack and at **exact zero slack `ε = 0`**), introducing the first `D₄`-symmetric asymmetric `ℂ³`-only antidistinguishability SOS certificates, proving **three exact no-go barriers** (a `16×16` 4-qubit bound-entanglement PPT obstruction and dual water-filling floors), and auditing Round 8 Wave 1's degree-6 real Cabello hyperplane. **The global PC-1816 minimum remains OPEN** (best upper bound `5×9 = 45`). Every claim below carries an explicit epistemic badge (`exact`, `numerical`, `negative search`, `literature`), and every number reconciles against archived JSON receipts (`results/c2_sharp_summary_r8.json` and `results/cabello_deg6_probe_r8.json`).

---

## 1. Executive Summary

| Result | Label | Exact Statement / Quantity | Key Impact / Witness |
| :--- | :---: | :--- | :--- |
| **Thm W1** (`ℂ³`-only) | `exact` | `(a₁ + a₂)² + a₃² = sp2 + 2 a₁a₂ ≤ 10001/10000` (`cert_d4_asym_120.json.gz`, `15,782 B`) | First `D₄` asymmetric `ℂ³` SOS cert; **violated in `ℂ⁴` at `17/16 = 1.0625`** (`ℚ(√2)` witness); shatters symmetric chord barrier (`26/25 = 1.04`) |
| **Thm W2** (`ℂ³`, `D₄` d4) | `exact` | `5` asymmetric `c₁₂ = a₁(a₂+a₃)` deg-4 cuts: `211 ≤ 4251/1000`, `432 ≤ 8751/1000`, `522 ≤ 9087/1000`, `944 ≤ 438/25`, `532 ≤ 9271/1000` | Valid on sorted `a₁ ≥ a₂ ≥ a₃ ≥ 0` by `S₄` relabeling; `134,400` exact `ℤ` eqs (`152,320` incl. W1) |
| **Thm W2'** (`ℂ³`, `D₄` d5) | `exact` | `5 sp2 + 2 a₁(a₂+a₃) + 2 sr2 ≤ 451/50 (= 9.02)` (`cert_d5_asym_522.json.gz`, `317,962 B`) | `13` `D₄` families, `144` blocks, `43,008` exact `ℤ` eqs; closes parabolic cap around `(0.8, 0.2, 0.046)` |
| **Thm W3** (`ℂ³`, `S₄` d5) | `exact` | `522 ≤ 913/100`, `211 ≤ 427/100`, `11_4_4 ≤ 9501/500`, `512 ≤ 4501/500` | `8` `S₄` families, `88` blocks each, `229,376` exact `ℤ` eqs; yields `Cor A4'`, `Cor W3a`, `Cor W3b` via `det(G) = 0` |
| **Thm W4** (PPT no-go) | `exact` | Strict-PPT `16×16` integer `R_BE` at `w = (1000,1000,1000,1)` (`cert_ppt_be_522_nogo.json.gz`, `832 B`) | **All 16 PT strictly PD**; `522 = 5613584880743986/622304209029581 ≈ 9.020644243 > 9`, `17_6_7 ≈ 31.015734803 > 31` — **kills all `16×16` PPT matrix-SOS of ANY `w`-degree!** |
| **Thm W5a & W5b** (WF floors) | `exact` | Symmetric chord `(3/5,2/5,1/5,133/50) ⇒ wf_pure28 = 11/50` (`λ = 11/18`); **absolute `ℝ²` qubit** over `ℚ(√3)` `(3/4,1/4,0,11/4) ⇒ wf_pure28 = 11/64 = 0.171875` (`λ(4/5) = 99/191`) | True `pure28 = 0` on `ℝ²` qubit; proves **no `(a₁,a₂,a₃,sr2)` inequality of any degree can beat `11/64`** under water-filling |
| **Thm W6c** (`ℂ³`, **headline**) | `exact` | `pure28 = 28 sp2 + 11 sadj − 19 sr2 + 10 ≤ 7/40 (= 0.175)` (slack `1/320 = 0.003125` above `11/64` floor!) | **`Tr(G²) < 0.419295564`**, **`λ₁ < 0.572724549`**, **`λ₃ > 0.093942118`** (`3.170329×` R7 `T5(4)`, `35.9650%` of R5 `Thm S2`); closes **`55.78%`** of W1 gap to `5/12` |
| **Thm W6b** (`ℂ³`, **zero-slack!**) | `exact` | `11 pure28 + 6 simple = 326 sp2 + 127 sadj − 221 sr2 + 116 ≤ 0` (`ε = 0`!) | **`Tr(G²) < 0.419441031` (`< 0.420` with zero slack!)**, **`λ₁ < 0.572927014`**, **`λ₃ > 0.093739652`** (`3.163496×` R7); implies 7 sharp corollaries (`7p+4s`, `5p+3s`, `3p+2s`, `4p+3s`, `exact31_noS`, `lam53`, `alt34`) |
| **Thm W6a & W6d** (`ℂ³`) | `exact` | `exact31_noS ≤ 0` (`ε = 0` sharp!); `exact31 = exact31_noS + 2 sab ≤ 69/100` (down from W1 `7/8 = 0.875`) | `W6a: Tr(G²) < 0.421541284, λ₃ > 0.090835291`; `W6d: Tr(G²) < 0.424634677, λ₃ > 0.086619810` |
| **Wave 1 `w19` refutation** | `exact` | Explicit integer `M₃ = 0` ONB-excluded tuple `[[0,-4,-9],[7,0,-7],[-9,4,0],[-6,5,6]]` (norm² `[97,98,97,97]`) | Strictly violates Wave 1's unproved `[numerical]` `w19` hyperplane: **`+0.011256447438 > 0`** (vs Cabello `+0.002693718252`); frozen W1 untouched |
| **Hardened deg-6 separator** | `numerical` | 18-round adversarial cutting-plane `w_hard` (pool `9,631`, seed `20260893`) + fixed-`u` Heron non-convexity (`600/1000`, max gap `0.030527684691`) | Cabello margin `+0.001285803482` vs deep 60-start max `+2.70129e-5` (`R3_m3_0`), `+2.641e-7` (`R3_r1111`), `+2.639e-7` (`R3_r2222`); kills `497/500` random `SO(3)³` 4-bases |
| **Open conjectures** | `numerical` | Sharp `pure28 ≤ 0` (`⇒ Tr(G²) ≤ 5/12`), sharp `exact31 ≤ 0`, sharp `5 sp2 + 2 sab + 2 sr2 ≤ 9`, universal complex rank-`≤(1,1,1,1)` sufficiency | Explicitly **unproved**; sharp `pure28 ≤ 0` cannot be proved by water-filling alone (`Thm W5b`) |

**Footprint & replay speed:** **12** new gzip-compressed (`mtime=0`) certificates total **`1,294,619 B` (`1.234645 MiB`, `40.5×` under the `50 MiB` budget)**. Combined with **6** read-only SHA-256-pinned prior certificates, both standalone stock macOS `/usr/bin/python3 -B` (3.9.6, stdlib-only, zero shared imports) verifiers replay all **`631,969` exact `ℤ` equations** end-to-end well within the **`90 s`** wall-clock cap.

---

## 2. Scope Separation & All-Stratum Soundness (`exact`)

**Explicit scope distinction (`Tr(G²)` vs `ℂ³` simplex eigenvalues):**
- **Dimension-free `Tr(G²)` bound (`Thm A1` only):** `2 sp2 + sr2 ≤ 4` holds for **all** antidistinguishable pure 4-tuples in **every** finite dimension `ℂ^d`, yielding `3 x² + 3 x − 2 ≤ 0` (`x := Tr(G²)`) across all `4×B` games on `ℂ^{d_A} ⊗ ℂ^{d_B}` (all pure/mixed states, all finite complex Alice & Bob POVMs).
- **`ℂ³`-specific `Tr(G²)` bounds (`Cor A4'`, `Cor W3a`, `Cor W3b`, `Thm W6a–W6d`, `R6 Thm C2`):** hold for all Alice states supported on `rank(G) ≤ 3` (`ℂ³ ⊗ ℂ^{d_B}`, arbitrary finite `d_B`, arbitrary pure or mixed states including rank-deficient, arbitrary finite complex POVMs). They rely explicitly on `dim = 3` (each is violated in `ℂ⁴`: `f_{C2} = 32/27`, `asym_120 = 17/16`, `pure28 = +10` on `ℂ⁴` ONB).
- **Eigenvalue & Schmidt-ratio brackets (`λ₁, s₁, λ₃, s₃, s₃/s₁`):** in **all** rows (including `Thm A1`), mapping `Tr(G²) ≤ x` to `λ₁ ≤ (1 + √(2(3x−1)))/3`, `λ₃ ≥ (1 − √(2(3x−1)))/3`, and `r = λ₃/λ₁` via `2(1+r+r²) x ≥ 1 + r²` is evaluated on the **`ℂ³` probability simplex** `λ₁ ≥ λ₂ ≥ λ₃ ≥ 0, ∑_{i=1}^3 λ_i = 1`.

**Notation:** For four unit vectors `{ψ_0, ψ_1, ψ_2, ψ_3}` with Gram matrix `G_{ij} = ⟨ψ_i|ψ_j⟩` and `r_{ij}² = |G_{ij}|²`:
- `sr2 = ∑_{i<j} r_{ij}²`, `sp2 = a₁² + a₂² + a₃²` where `a_1 ≥ a_2 ≥ a_3 ≥ 0` are the sorted matching products `r_{01}r_{23}, r_{02}r_{13}, r_{03}r_{12}`.
- `sab = a₁a₂ + a₂a₃ + a₃a₁`, `c₁₂ = a₁(a₂ + a₃)`, `c₀ = a₁a₂`.
- `sadj = ∑_{12 wedges} r_{ij}² r_{ik}² = (sr2² − ∑ r_{ij}⁴ − 2 sp2)/2`.
- `t3_re = ∑_{4 triples} Re(G_{ij}G_{jk}G_{ki})`, `q4_re = ∑_{3 4-cycles} Re(G_{ab}G_{bc}G_{cd}G_{da}) ≤ sab`.
- Born-averaging identities (verified for arbitrary finite complex POVMs via rank-1 spectral refinement): `E[sr2] = 6 Tr(G²)`, `E[sp2] = 3 (Tr G²)²`, `E[sadj] ≥ 12 (Tr G²)²` (Jensen on `t ↦ t²`), `E[t3_re] = 4 Tr(G³) ≥ 4 (Tr G²)²`, `E[q4_re] = 3 Tr(G⁴) ≥ 3 (Tr G²)³`.

**Exact all-stratum closure verified for ALL 16 SOS targets (`fc2`, `4` W1 `d4`, `4` W2 `S₄ d5`, `6` W2 `D₄ d4`, `1` W2 `D₄ d5`):**
1. **Outcome merging (`|B| → 4`):** any finite complex excluding POVM `{F_b}` reduces to `{M_0, M_1, M_2, M_3}` (`M_k ∈ PSD(ψ_k^⊥), ∑ M_k = I_3`) by assigning each outcome `b` to `min{k : ⟨ψ_k|F_b|ψ_k⟩ = 0}` (witnessed over `ℚ` on a 6-outcome POVM with tie-break `{1,3} ↦ 1`, partition `[0,0,1,1,2,3]`).
2. **`Thm U2` quadratic Hessian PSD (`∂²/∂b_k² ≥ 0`):** **NEVER** applied to inequalities with negative `−sr2`. Every certified SOS target has `c_sp, c_cyc, c_sr ≥ 0` and exact PSD Hessian:
   - `S₄` (`sym`): `c_sp ≥ c_sab ≥ 0`, `c_sp(x²+y²+z²) − c_sab(xy+yz+zx) ≥ 0`.
   - `D₄` `c₀` (`asym_120`): `2 c_sp ≥ c_cyc ≥ 0`, `x²+y²+z² − 2xy = (x−y)² + z² ≥ 0`.
   - `D₄` `c₁₂` (`asym_{211,432,522,944,532}`, `d5_asym_522`): `c_sp ≥ c_cyc ≥ 0`, `(c_sp−c_cyc)x² + (c_sp−c_cyc/2)(y²+z²) + (c_cyc/2)[(x−y)²+(x−z)²] ≥ 0`.
3. **Boundary strata:**
   - `M_3 = 0`: closes into the interior `v > 0` rank-`(1,1,1,1)` frame `H_k(v)` via 3-state CFS SOS.
   - `u_3 = 0` (`rank(Ψ) = 3`, coplanar triple): for each `k ∈ {0,1,2}`, **exactly 1** of the 3 4-cycles contains both `{i,3}` and `{j,3}`, so the `b_k` subharmonic Laplacian is `c_sp(p²+q²) − c_cyc pq ≥ 0` (or `c_sp(p²+q²) ≥ 0`).
   - `u_2 = u_3 = 0` (double zero): exact degree-2 Bernstein non-positivity on `z ∈ [0, 1]` for both endpoints `p = 0` and `p = (1−z)/2` across **all 3** matching relabelings (critical for `D₄` asymmetric targets!).
   - `rank(Ψ) ≤ 2`: exact Naimark lift to `v^⊥ ≅ ℂ³` preserving `G` entrywise (witnessed over `ℚ` on a Pythagorean square).
4. **`S₄` relabeling symmetry:** since `D₄` fixes the 4-cycle `C₀ = (0,1,3,2)` (with `|C₀| = a₀a₁`, omitting matching `2 = {(0,3),(1,2)}` whose product is `a₂`), applying the `D₄`-certified bound to the `S₄` relabeling that puts the omitted matching in slot `2` (so `a₀a₁` captures the two largest matching products `a₁a₂` for `c₀`, and `c₁₂ = |C₁|+|C₂| = a₂(a₀+a₁)` captures the largest times the sum of the other two `a₁(a₂+a₃)` when the largest is placed in slot `2`!) certifies the inequality for sorted `a₁ ≥ a₂ ≥ a₃ ≥ 0`.

---

## 3. Exact Certificate Manifest (`exact`, `631,969` `ℤ` Equations)

### 3.1 Twelve New Wave 2 Certificates (`round8/c2_sharp/certs/`, `1,294,619 B` = `1.234645 MiB`)

| File | Thm | Grp / Deg | Target `≤ rhs` | `scale_D` | Blks | `n_corr` | `lcm` bits | `max_sh` | `ℤ` eqs | Gzip B | SHA-256 (prefix 16) |
| :--- | :---: | :---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [cert_d4_asym_120.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d4_asym_120.json.gz) | W1 | `D₄` d4 | `sp2 + 2 a₁a₂ ≤ 10001/10000` | `10⁹` | `60` | `80` | `69` | `2` | `17,920` | `15,782` | `41d1c6ef7a6d4700` |
| [cert_d4_asym_211.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d4_asym_211.json.gz) | W2a | `D₄` d4 | `2 sp2 + c₁₂ + sr2 ≤ 4251/1000` | `10⁸` | `97` | `137` | `104` | `2` | `26,880` | `26,620` | `97a1f986f2035451` |
| [cert_d4_asym_432.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d4_asym_432.json.gz) | W2b | `D₄` d4 | `4 sp2 + 3 c₁₂ + 2 sr2 ≤ 8751/1000` | `10⁸` | `97` | `145` | `105` | `2` | `26,880` | `27,949` | `ad363f59f27d882e` |
| [cert_d4_asym_522.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d4_asym_522.json.gz) | W2c | `D₄` d4 | `5 sp2 + 2 c₁₂ + 2 sr2 ≤ 9087/1000` | `10⁸` | `97` | `151` | `105` | `3` | `26,880` | `27,295` | `6de0a9a50ef8107b` |
| [cert_d4_asym_944.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d4_asym_944.json.gz) | W2d | `D₄` d4 | `9 sp2 + 4 c₁₂ + 4 sr2 ≤ 438/25` | `10⁸` | `97` | `148` | `105` | `3` | `26,880` | `28,240` | `141e86c6b555b9b2` |
| [cert_d4_asym_532.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d4_asym_532.json.gz) | W2e | `D₄` d4 | `5 sp2 + 3 c₁₂ + 2 sr2 ≤ 9271/1000` | `10⁸` | `97` | `124` | `105` | `2` | `26,880` | `26,899` | `3db805992b864214` |
| [cert_d5_asym_522.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d5_asym_522.json.gz) | W2' | `D₄` d5 | `5 sp2 + 2 c₁₂ + 2 sr2 ≤ 451/50` | `10¹¹` | `144` | `289` | `21` | `8` | `43,008` | `317,962` | `d1c453d6393c73f3` |
| [cert_d5_522.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d5_522.json.gz) | W3a | `S₄` d5 | `5 sp2 + 2 sab + 2 sr2 ≤ 913/100` | `10¹⁰` | `88` | `144` | `20` | `7` | `57,344` | `198,278` | `a92436d97b2d1f24` |
| [cert_d5_211.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d5_211.json.gz) | W3b | `S₄` d5 | `2 sp2 + sab + sr2 ≤ 427/100` | `10¹¹` | `88` | `143` | `20` | `7` | `57,344` | `212,248` | `62b18e7116554a4b` |
| [cert_d5_11_4_4.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d5_11_4_4.json.gz) | W3c | `S₄` d5 | `11 sp2 + 4 sab + 4 sr2 ≤ 9501/500` | `10¹¹` | `88` | `141` | `21` | `8` | `57,344` | `209,682` | `381d58dcd4d390f8` |
| [cert_d5_512.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_d5_512.json.gz) | W3d | `S₄` d5 | `5 sp2 + sab + 2 sr2 ≤ 4501/500` | `10¹¹` | `88` | `142` | `21` | `6` | `57,344` | `202,832` | `27ddbd854df049a0` |
| [cert_ppt_be_522_nogo.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/certs/cert_ppt_be_522_nogo.json.gz) | W4 | `16×16` | Strictly-PPT witness `R_BE`, `16/16` PT PD | `10⁵` | `16 PT` | — | — | — | `—` | `832` | `179369b8f9b6f026` |

*(Full 64-hex SHA-256 digests are pinned in [SHA256SUMS](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/SHA256SUMS), [results/c2_sharp_summary_r8.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/results/c2_sharp_summary_r8.json), and both verifiers.)*

**Three exact `det(G) = 0` corollaries** (using `det(G) = 1 − sr2 + 2 t3_re − 2 q4_re + sp2 = 0` in `ℂ³` and `q4_re ≤ sab`):
- **`Cor A4'`** (from `W3a`): `6 sp2 + sr2 + 2 t3_re ≤ 913/100 − 1 = 813/100` (tightens Wave 1 `8201/1000`).
- **`Cor W3a`** (from `W3c`): `13 sp2 + 2 sr2 + 4 t3_re ≤ 9501/500 − 2 = 8501/500`.
- **`Cor W3b`** (from `W3d`): `11 sp2 + 3 sr2 + 2 t3_re ≤ 2·(4501/500) − 1 = 4251/250`.

### 3.2 Six Read-Only SHA-256-Pinned Baseline Certificates (`207,265` `ℤ` Equations)

Both verifiers fully replay (never trust!) all 6 read-only prior certificates (`6,561 + 57,344 + 4×35,840 = 207,265` `ℤ` eqs; combined total `207,265 + 152,320 + 43,008 + 229,376 = 631,969` `ℤ` eqs):
- `../c2_sos/certs/cert_allcd_2sp2_sr2.json.gz` (`422 B`, `cb28fadeefbd2aca`, `Thm A1`: all-`ℂ^d` `2 sp2 + sr2 ≤ 4`, `scale_D = 12000`, `6,561` eqs).
- `../../round6/rigidity_c2/certs/cert_c2_exact_t1.json.gz` (`63,394 B`, `e8b98c0500597600`, `R6 Thm C2`: sharp `f_{C2} ≤ 1`, `scale_D = 10⁹`, `40` blocks, `57,344` eqs).
- `../c2_sos/certs/cert_d4_{111,432,321,221}.json.gz` (`21,650 / 24,216 / 23,090 / 23,677 B`; `c52a904e1b11c7c7`, `5ec5fffcb0422d8d`, `28a22c47e8c65790`, `27c5568f7d5e3f3a`; `scale_D = 10⁸`, `50` blocks, `35,840` eqs each; `rhs = 3751/1000, 9001/1000, 5251/1000, 4751/1000`).

---

## 4. Exact No-Go Barriers (`exact`)

### 4.1 Theorem W4: 4-Qubit Bound-Entanglement PPT Obstruction
In `cert_ppt_be_522_nogo.json.gz` (`832 B`), at `w = (1000, 1000, 1000, 1)` (`scale_int = 100,000`), the explicit integer `16×16` symmetric matrix `R_BE` satisfies:
- **Strict PPT across all 16 bipartitions:** `R_BE^{T_S} ≻ 0` for all `S ⊆ {0,1,2,3}` (forward `LDLᵀ` min pivot `41.699044`; independent reverse `UDUᵀ == M` min pivot `4.393`).
- **Strict violations on `R_BE`:**
  - `5 sp2 + 2 sab + 2 sr2`: `5613584880743986 / 622304209029581 ≈ 9.020644243 > 902/100 > 9`.
  - `17 sp2 + 6 sab + 7 sr2`: `19301222314078201 / 622304209029581 ≈ 31.015734803 > 31`.
- **Clean escapes on `R_BE`:** `f_{C2} ≈ 0.906820324 < 1`, `11_4_4 ≈ 18.741889037 < 19`, `512 ≈ 8.814424470 < 9`, `asym_522 ≈ 8.883156891 < 9`, `asym_120 ≈ 0.838087903 < 1`.
- **Consequence:** For **any** polynomial `w`-degree `d ≥ 4`, **no** `16×16` 4-qubit PPT matrix-SOS certificate can prove `5 sp2 + 2 sab + 2 sr2 ≤ 9` (or even `≤ 902/100`) or `17 sp2 + 6 sab + 7 sr2 ≤ 31`. This explains why our deg-5 `S₄` cert `d5_522` stalls at `913/100` while `d5_11_4_4` (`9501/500`), `d5_512` (`4501/500`), and asymmetric `d5_asym_522` (`451/50 = 9.02`) push right up against `19, 9, 9`!

### 4.2 Theorem W5a & W5b: Dual Water-Filling Barriers + `ℂ⁴` `17/16` Witness
- **`ℂ⁴` witness for `Thm W1` (`exact`, `ℚ(√2)`):** `ψ_0 = (0, 1/√2, 1/2, 1/2)`, `ψ_1 = (1/√2, 0, 1/2, 1/2)`, `ψ_2 = (1/2, 1/2, 0, 1/√2)`, `ψ_3 = (1/2, 1/2, 1/√2, 0)` (excluded by standard ONB `M_k = |e_k⟩⟨e_k|`) gives `(a₁, a₂, a₃) = (1/2, 1/2, 1/4)` and `(a₁+a₂)² + a₃² = 17/16 = 1.0625 > 10001/10000`.
- **`Thm W5a` (symmetric `(sp2, sab, sr2)` chord barrier):** `(3/25)·twin(1,0,2) + (22/25)·fc2_int(1/2,1/2,11/4) = (14/25, 11/25, 133/50)` is achieved by `(a₁,a₂,a₃,sr2) = (3/5, 2/5, 1/5, 133/50)`, where `wf_pure28 = +11/50 = +0.22`, `wf_simple = −9/25`, `λ = 11/18`. **Shattered by `Thm W1`:** `(3/5 + 2/5)² + (1/5)² = 26/25 = 1.04 > 10001/10000`.
- **`Thm W5b` (absolute `ℝ²` qubit water-filling floor):** over `ℚ(√3)`, `((√3/2, 1/2, 0), (1, 0, 0), (0, 1, 0), (1/2, √3/2, 0))` excluded by `M_1 = |e_1⟩⟨e_1|, M_2 = |e_0⟩⟨e_0| + |e_2⟩⟨e_2|, M_0 = M_3 = 0` gives **realizable** `(a₁,a₂,a₃,sr2) = (3/4, 1/4, 0, 11/4)`, `sp2 = 5/8`, true `sadj = 9/4` (so **true `pure28 = 0`**!), yet `wf_sadj = 145/64 ⇒ wf_pure28 = +11/64 = +0.171875`. Along the full `ℝ²` family `a₂ = 1−a₁, a₃ = 0, s = 2 + 4a₁(1−a₁)`, `wf_pure28 = 11(1−a₁)²(2a₁−1)²`, peaking at `11/64` (`a₁ = 3/4`) and giving `λ(4/5) = 99/191 ≈ 0.518325`. **No inequality in `(a₁,a₂,a₃,sr2)` of any degree or symmetry can certify `pure28 < 11/64` via water-filling.** Our `Thm W6c` (`7/40 = 0.175`) lands within **`1/320 = 0.003125`** of this absolute floor!

---

## 5. Exact 3D Lagrangian B&B (`Thm W6a–W6d`) & Universal `4×B` State Brackets (`exact`)

- On `s ∈ [2/3, 2]`: exact sharp `pure28 ≤ 0` and `exact31 ≤ 0` hold for **all** 4 unit vectors in `ℂ³` via exact Bernstein polynomials split at `t₀(s) = 1/3 − (s − 2/3)/4`.
- Near the twin corner `a₁ ∈ [1 − ε₀, 1]` (`s ∈ [2, 3]`): for `q·pure28 + p·simple`, setting `ε = 1 − a₁` and `δ = s − 2 ∈ [0, 4ε]` (`Thm A1`), convexity in `δ` (`c_sa/4 > 0`) plus `sp2 ≤ 1 − 2ε + 3ε²` (`Thm U1a`) yields `f|_{δ=0} = −(12q+2p)ε + 3(17q+2p)ε²` and `f|_{δ=4ε} = −2pε + 3(17q+2p)ε²`, both `≤ 0` identically on `[0, 2p/(3(17q+2p))]` (`ε₀ = 2/57` for `W6a`, `ε₀ = 4/199` for `W6b`).
- On `s ∈ [2, 3]`, active-cut splitting with nonnegative Lagrange multiplier `μ ≥ 0` on the split sub-interval `[max(ea, lb_s), min(eb, ub_s)]` (using the **same** `μ` at both endpoints by convexity of `s ↦ L_μ(a, s)`, plus optional `s`-independent `ν₁, ν₂, ν₃ ≥ 0` on `f_{C2} ≤ 1`, `asym_120 ≤ 10001/10000`, `a₁+a₂ ≤ 1`) closes all 4 theorems over exact `Fraction` arithmetic:
  - **`W6a`** (`exact31_noS ≤ 0`, `a₁ ≤ 55/57`): primary DFS **`369` boxes** (`185` leaves) / independent FIFO-BFS **`457` boxes**.
  - **`W6b`** (`11 pure28 + 6 simple ≤ 0`, `a₁ ≤ 195/199`): primary DFS **`983` boxes** (`492` leaves) / independent FIFO-BFS **`1,319` boxes**. Directly implies 7 sharp (`ε = 0`) corollaries via `Thm A3` (`simple ≤ 0`): `7p+4s`, `5p+3s`, `3p+2s`, `4p+3s`, `exact31_noS`, `lam53`, `alt34`.
  - **`W6c`** (`pure28 ≤ 7/40`, `a₁ ≤ 1`): primary DFS **`2,031` boxes** (`1,016` leaves) / independent FIFO-BFS **`3,169` boxes**.
  - **`W6d`** (`exact31 ≤ 69/100`, `a₁ ≤ 1`): primary DFS **`1,059` boxes** (`530` leaves) / independent FIFO-BFS **`1,553` boxes**.

### Exact Width-`10⁻⁹` Universal `4×B` Brackets (`results/c2_sharp_summary_r8.json`)

| Theorem | `Tr(G²)` Scope | Polynomial (`x = Tr G²`) | `Tr(G²) ≤` | `λ₁ ≤` (`ℂ³`) | `s₁ ≤` (`ℂ³`) | `λ₃ ≥` (`ℂ³`) | `s₃ ≥` (`ℂ³`) | `s₃/s₁ ≥` (`ℂ³`) | `×` R7 `T5(4)` | `%` R5 `S2` |
| :--- | :---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Thm W6c** (`pure28 ≤ 7/40`) | `ℂ³` | `2880x² − 1520x + 131 ≤ 0` | **`0.419295564`** | **`0.572724549`** | **`0.756785670`** | **`0.093942118`** | **`0.306499784`** | **`0.447425887`** | **`3.170329×`** | **`35.9650%`** |
| **Thm W6b** (`11p+6s ≤ 0, ε=0`) | `ℂ³` | `1251x² − 663x + 58 ≤ 0` | **`0.419441031`** | **`0.572927014`** | **`0.756919424`** | **`0.093739652`** | **`0.306169319`** | **`0.446904910`** | **`3.163496×`** | **`35.8875%`** |
| **Thm W6a** (`exact31_noS ≤ 0`) | `ℂ³` | `237x² − 126x + 11 ≤ 0` | `0.421541284` | `0.575831376` | `0.758835540` | `0.090835291` | `0.301388936` | `0.439386754` | `3.065481×` | `34.7756%` |
| *W1 Thm A5* (`pure28 ≤ 2/5`) | `ℂ³` | `180x² − 95x + 8 ≤ 0` | `0.422611607` | `0.577298186` | `0.759801413` | `0.089368481` | `0.298945615` | `0.435556951` | `3.015979×` | `34.2141%` |
| **Thm W6d** (`exact31 ≤ 69/100`) | `ℂ³` | `600x³+23700x²−12600x+1031≤0` | `0.424634677` | `0.580046857` | — | `0.086619810` | — | — | `2.923218×` | — |
| **Cor A4'** (`d5_522`) | `ℂ³` | `2600x² + 600x − 813 ≤ 0` | `0.455584664` | `0.618816936` | `0.786649183` | `0.047849731` | `0.218745813` | `0.313744309` | `1.614818×` | `18.3189%` |
| *Thm A1* (`2sp2+sr2 ≤ 4`) | **all `ℂ^d`** | `3x² + 3x − 2 ≤ 0` | `0.457427108` | `0.620960146` | `0.788010245` | `0.045706521` | `0.213790834` | `0.306416040` | `1.542489×` | `17.4984%` |
| **Cor W3a** (`d5_11_4_4`) | `ℂ³` | `27500x² + 6000x − 8501 ≤ 0` | `0.457502508` | `0.621047515` | `0.788065680` | `0.045619152` | `0.213586404` | `0.306114083` | `1.539541×` | `17.4650%` |
| **Cor W3b** (`d5_512`) | `ℂ³` | `10250x² + 4500x − 4251 ≤ 0` | `0.460868075` | `0.624920647` | `0.790519227` | `0.041746020` | `0.204318427` | `0.292455664` | `1.408832×` | `15.9822%` |

- **Exact rational endpoints for headline `W6c`:** `Tr(G²) ∈ [419295563/1000000000, 104823891/250000000]`, `λ₁ ≤ 572724549/1000000000`, `λ₃ ≥ 46971059/500000000`, `s₃/s₁ ≥ 447425887/1000000000`. (For Wave 1 `Thm A5`, the exact quadratic root satisfies `422611606/1000000000 < x < 422611607/1000000000`; gap-to-`5/12` closed vs published `52826451/125000000 = 0.422611608` is **`55.78%`**.)
- **Strict subsumption chain (`exact`):** `W6c < W6b < 0.42 < W6a < W1 Thm A5 < R6 Thm C2 < R7 T5(4) < (i)`.
- **Explicit rational separating witnesses (`exact`):**
  - `G_sep1 = diag(287/500, 213/1000, 213/1000)` (`Tr(G²) = 210107/500000 = 0.420214000`): passes W1 `Thm A5` and `W6a`, **excluded by BOTH `W6b` (zero slack!) and `W6c`**.
  - `G_sep2 = diag(72/125, 53/250, 53/250)` (`Tr(G²) = 13177/31250 = 0.421664000`): passes W1 `Thm A5`, **excluded by `W6a`**.

---

## 6. Target B: Degree-6 Real Cabello Separation Audit (`results/cabello_deg6_probe_r8.json`)

- **Exact refutation of Wave 1's unproved `[numerical]` `w19` hyperplane (`exact`):** the integer `ℝ³` tuple `[[0,-4,-9], [7,0,-7], [-9,4,0], [-6,5,6]]` (squared norms `[97, 98, 97, 97]`, excluded by the standard ONB `M_k = |e_k⟩⟨e_k|` for `k = 0,1,2` and `M_3 = 0`) achieves **`w19 = +0.011256447438 > 0`** over exact `ℚ` (exceeding Cabello's margin `+0.002693718252` by `> 4×`). Deep L-BFGS-B maxima (`numerical`, seed `20260891`): `+0.011434038631` (`R3_m3_0`), `+0.011427881210` (`R3_r1111`), `+0.011414175071` (`R3_r2222`), `+0.011818403460` (`C3_r1111`), `+0.075870647984` (`R4_onb`), `-3.0215434e-5` (`R3_u3_0`). *(Frozen Wave 1 `round8/c2_sos/` was NOT modified.)*
- **Hardened 18-round adversarial cutting-plane separator (`numerical`, seed `20260893`):** final pool `9,631` separates `Cabello_real` with margin **`+0.001285803482`** vs deep 60-start adversarial maxima `+2.70129e-5` (`R3_m3_0`), `+2.641e-7` (`R3_r1111`), `+2.639e-7` (`R3_r2222`), net margin `+0.001258790582`, killing **`497/500` (`99.4%`)** random `SO(3)³` 4-bases.
- **Exact & numerical barriers to certifying deg-6 SOS:**
  - *Exact combinatorial dimensions (`exact`):* `Sym³(ℝ²)⊗⁴ = ℝ²⁵⁶` (`32,896` symmetric entries/monom), `84 = C(9,3)` deg-6 `w`-monomials → **`2,763,264`** raw matrix entries (`12`-var Heron level-3 Gram `455 = C(15,3)`, deg-6 monoms `18,564 = C(18,6)`).
  - *Fixed-`u` `ℝ³` Heron-cone midpoint non-convexity (`numerical`):* `b_k = 0` identically in `ℝ³`, yet **`600/1000`** random cone midpoints exceed `max` endpoint (`max_midpoint_gap = 0.030527684691`), blocking naive `Thm U2`-style rank-`(1,1,1,1)` reduction.

---

## 7. Independent Dual Verification & Negative Controls

Two **completely standalone, zero-shared-import** Python 3.9.6 stdlib verifiers run under [verify_all.sh](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/verify_all.sh):

| Check | Primary (`verify_c2_sharp_r8.py`) | Independent (`verify_c2_sharp_r8_indep.py`) |
| :--- | :--- | :--- |
| Imports (AST-checked, `0` unused defs) | `copy, fractions, gzip, hashlib, itertools, json, math, os, random, sys, time` | `collections, copy, fractions, gzip, hashlib, itertools, json, math, os, sys, time` |
| Fail-closed guards | Rejects `-O`, `PYTHONOPTIMIZE`, unknown CLI args, dup keys, `NaN`/`Inf`, `bool`-as-`int`, neg/lower/dup/unreduced/`>1/2` corr | Same + strict canonical int strings (`-0`, leading zero) + exact `gzip_bytes` + SHA-256 + `scale_D` + `rhs` + `n_blocks` + family pinning on all 18 certs & 2 receipts |
| PD algorithm | Forward integer Bareiss (`rem == 0`) + forward `Fraction LDLᵀ` on `A1`, all 6 `D₄` d4 certs, all 16 PT of `R_BE` | **Reverse-order `Fraction UDUᵀ == M` entrywise reconstruction** on all `dim ≤ 24` (**`1,099` SOS blocks** incl. all `545` `D₄` d4 blocks + **`16/16` PT of `R_BE`**); **reverse-order integer Bareiss + Sylvester exact minor recon** on `dim > 24` |
| Group averaging | Pull `U_πᵀ M U_π` (`631,969` `ℤ` eqs) | **Forward-scatter `U_π M U_πᵀ` onto `π(m)`** (`631,969` `ℤ` eqs; direct `1,296`-monomial `ℤ[s]` check on `A1`) |
| Direct `ℚ(i)` check | Single-point `LHS > 0` (`d4_asym_120`, `0.751135068`) | **Full block-by-block `LHS == RHS` in `ℚ(i)` + every block `≥ 0`** on `d4_asym_120` (`(5-12i)/13`, `0.912539`) and `d4_asym_211` (`(8+15i)/17, (-7+24i)/25`, `1.487700`) |
| 3D B&B algorithm | LIFO DFS, axis tie-break `(1,2,3)`, `den=8` (`369 / 983 / 2,031 / 1,059` boxes) | **FIFO BFS (`deque`)**, full `h₃ = 1/2` domain, reverse tie-break `(3,2,1)`, `den=16` (`457 / 1,319 / 3,169 / 1,553` boxes) |
| Hostile negative controls | **`36/36`** rejected | **`21/21`** independent tampers rejected (incl. `fc2_int` `a₃ > 1/3` domain guard) |
| Non-load-bearing fuzz (`numerical`) | `2,000` random complex rank-`(1,1,1,1)` `ℂ³` tuples (`0` violations; max `pure28 = -0.36915377`) | — |

**Exact replay command (sandboxed, stock macOS Python 3.9.6):**
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp && bash verify_all.sh
```
*(Also enforces `shasum -a 256 -c SHA256SUMS`, zero `__pycache__`/Mach-O/binaries, `≤ 50 MiB` cert budget, `6/6` `-O`/`PYTHONOPTIMIZE=1`/`--bogus` rejections, and `≤ 90 s` total wall time.)*

## 8. File Index
- [verify_c2_sharp_r8.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/verify_c2_sharp_r8.py) — Primary standalone exact verifier (`36/36` hostile controls).
- [verify_c2_sharp_r8_indep.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/verify_c2_sharp_r8_indep.py) — Zero-shared-import independent exact verifier (`21/21` hostile controls).
- [verify_all.sh](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/verify_all.sh) — End-to-end replay, AST, flag-rejection, clean-tree, and SHA-256 runner.
- [SHA256SUMS](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/SHA256SUMS) — Complete SHA-256 manifest for all 18 files in `round8/c2_sharp/` (excluding itself).
- [results/c2_sharp_summary_r8.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/results/c2_sharp_summary_r8.json) — Deterministic exact summary receipt (`exact`).
- [results/cabello_deg6_probe_r8.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/c2_sharp/results/cabello_deg6_probe_r8.json) — Target B degree-6 Cabello audit receipt (`numerical` + exact `w19` counterexample & combinatorial dims).
- `certs/*.json.gz` — 12 gzipped exact certificates (`1,294,619 B` = `1.234645 MiB`).
