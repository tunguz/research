# PC-1816 — Round 8 Wave 2 Independent Skeptic Audit (`round8/verify/AUDIT_WAVE2.md`)

**Historical prefix receipts.** The original replay hashes below identify the round as recorded. After the round 12 amendments, the `RESULTS.md` prefix is `[:48567]` = `d6987170924d7085ab4858b67cc065bbea7d5c30de60668a8b891a5ea508b84c`. [Amendment record](../../round12/amendments.json)

**Auditor:** `verifier` (independent skeptic; read-only on all author tracks & frozen baselines; zero shared/repo imports across all audit scripts)  
**Environment:** Stock sandboxed macOS `/usr/bin/python3 -B` (`Python 3.9.6`, stdlib only, assertions enabled, no `-O`, concurrency `≤ 2` cores)  
**Scope:** Independent adversarial verification of all **4 Round 8 Wave 2 tracks** (`peres_deform`, `peres33_p7_exact`, `mubf6_exact`, `c2_sharp`), plus combined **8-track Round 8** rollup (see [AUDIT.md](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/AUDIT.md) for full Wave 1 detail).  
**Global PC-1816 Status (`literature`):** Global minimum unrestricted zero-error question product remains **OPEN** at Cabello's **`5 × 9 = 45`**. Repository records: all-real **`Peres-33 7 × 7 = 49`** (`exact`, Wave 1 `hunt_alg_povm`) and genuinely-complex **`P7(i) 7 × 7 = 49`** over `ℚ(i√2)` (`exact`, Wave 2 `peres_deform`).

---

## 1. Verdict Summary — Round 8 Wave 2 (`4 / 4` PASS, `0` Open Defects)

| Track (`author`, `#seq`) | Verdict | Defects Found → Fixed | Minor Notes | Author `verify_all.sh` | Indep `audit_*.py` | `SHA256SUMS` | Disk (`du` / exact B) | `certs/` Bytes (cap `50 MiB`) | Neg Ctrls (built-in + indep) | Flag Rej (`-O`/`PYOPT`) |
| :--- | :---: | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `round8/peres_deform/` (`proj13`, `#97→#98`) | **PASS** | `0 → 0` | `1` | `2.29 s` | `9.44 s` | `10/10` | `440K` / `429,063 B` | `9,436 B` (`1` `.json`) | `32 + 14 = 46` | `2/2` |
| `round8/peres33_p7_exact/` (`rigidity4`, `#99→#100`) | **PASS** | `0 → 0` | `4` | `2.61 s` | `59.46 s` | `9/9` | `280K` / `266,809 B` | `37,492 B` (`2` `.json.gz`) | `52 + 40 = 92` | `4/4` |
| `round8/mubf6_exact/` (`lib8to11`, `#101→#102`) | **PASS** | `0 → 0` | `3` | `9.25 s` | `42.88 s` | `17/17` | `956K` / `938,866 B` | `660,972 B` (`2` `.json.gz`) | `62 + 40 = 102` | `4/4` |
| `round8/c2_sharp/` (`rigidity_c2`, `#103→#105→#106`) | **PASS** | **`2 → 2`** | `2` | `49.60 s` | `93.24 s` | `18/18` | `1.6M` / `1,592,507 B` | `1,294,619 B` (`12` `.json.gz`) | `57 + 48 = 105` | `6/6` |
| **Wave 2 Total (4 tracks)** | **4/4 PASS** | **`2 → 2`** | **`10`** | **`63.75 s`** | **`205.02 s`** | **`54/54`** | **`3.28M` / `3,227,245 B`** | **`2,002,519 B` (`1.910 MiB`)** | **`203 + 142 = 345`** | **`16/16`** |
| *Wave 1 Total (4 tracks, `AUDIT.md`)* | *4/4 PASS* | *`3 → 3`* | *`10`* | *`113.99 s`* | *`215.13 s`* | *`71/71`* | *`9.9M` / `9,101,965 B`* | *`1,134,446 B` (`1.082 MiB`)* | *`307 + 94 = 401`* | *`20/20`* |
| **Combined Round 8 (8 tracks)** | **8/8 PASS** | **`5 → 5`** | **`20`** | **`177.74 s`** | **`420.15 s`** | **`125/125`** | **`14M` (incl. `verify/`)** | **`3,136,965 B` (`2.992 MiB`)** | **`510 + 236 = 746`** | **`36/36`** |

*(Wave 2 `.json.gz` only: `1,993,083 B` = `1.901 MiB` across `16` files; combined Round 8 `.json.gz` only: `3,117,170 B` = `2.973 MiB`. Every single Wave 2 track is far under the `≤ 50 MiB` cert cap and `≤ 90 s` stdlib replay cap.)*

---

## 2. Frozen Baseline & Protected-Path Integrity (`573 / 573` SHA-256 OK)

- **All `24` manifests verified exact (`573 / 573`):** `448` prior (`followup/`, `round3/`–`round7/`, `16` manifests) + `71` Round 8 Wave 1 (`4` manifests) = **`519 / 519` frozen baseline untouched**, plus **`54 / 54` Round 8 Wave 2** (`4` manifests).
- **`RESULTS.md`:** `48,567 B`, prefix `[:48567]` SHA-256 `d2e2281b596294f51ac25995079dc8fe69e1695a71b654c51791adf8c8121b80` (untouched).
- **`HANDOFF.md`:** `27,349 B`, SHA-256 `bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7` (untouched).
- **`nonmax/results/cegar_B8_state.json`:** `ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c` (untouched).
- **`nonmax/results/cegar_P4B11_state.json`:** `4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4` (untouched).
- **Hygiene:** Zero `__pycache__`, `.pyc`, `.pyo`, `.so`, `.dylib`, `.tmp`, `.DS_Store`, or Mach-O binaries anywhere under `round8/`.
- **AST checks:** All trusted verifiers are pure Python 3.9 stdlib with zero shared/repo imports and zero unused top-level defs; `peres33_p7_exact` & `mubf6_exact` exact verifiers have zero float literals/`float()` calls in AST.

---

## 3. Track-by-Track Independent Audit Notes

### 3.1 `round8/peres_deform/` (`proj13`, `#97 → #98`) — PASS (`0` defects)
- **Script:** [audit_peres_deform.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_peres_deform.py) (`9.44 s`, exit `0`).
- **Independently verified:**
  - **New-in-repo genuinely-complex `P7(i) 7 × 7 = 49` exact zero-error game over `ℚ(i√2)`** (`certs/p7_imag_7x7_game_r8.json`, `9,436 B`, SHA `db7042cf...`): physical `F_{y,b} = w (r r^\dagger)^T / ‖r‖²`, `49/49` exact Born win probabilities `= 1`, `72` zeros, `0/2,187` fwd uncovered, `0/2,916` rev uncovered, `drop1 = [36]*6 + [48]`, exact classical max **`48/49`** over all `6,377,292` deterministic strategies (`252` optimal Alice words), `max |Im B|² = 25/512` across all `C(21,3) = 1,330` triples (`B = 23/64 + (5/32)i√2` in `(1,3,5)`), `7` rational squared overlaps `{0,1/16,1/4,3/8,1/2,9/16,1}` vs `9` in `ℚ(√2)` for real `P7(0)`, `Peres-33(i)` (`33v/72e/16b`) exact KS UNSAT (+ `15`-base colorable positive control).
  - **Thm P1** (reverse-column `ℚ(√2)` RREF): `p7 = (76, 18, 33 [v_P7 in ker, rk 6 outside su(3)/so(3)])`, `b6 = (180, 9, 18)`, `b6+tet = (204, 15, 27)`.
  - **Thm P2** (`ℚ(√2)[z, z⁻¹]`): `7` ONBs, `210` distinct pairs (both `+k`/`-k`), `30` orth, `76` triples (`0` extra across `17` unit-circle angles), `v_+^\dagger w_± = √2(1 ± z⁻²)`, `4` universal POVMs complete, `1,611/2,187` (`576` uncovered, `0` accidental zeros).
  - `18/18` core polyhedral tight-frame POVMs exact completeness; `43/43` `REPORT.md` table rows + `62` Engine A + soft breakdown reconciled (`0` diffs, `0` alarms across `13,328` polyhedral + `202` synth runs); `14/14` hostile CLI subprocess controls rejected.
- **Minor non-blocking note (`1`):** `verify_peres_deform_r8.py:834` checks `p[-k] == p[k]` for `k > 0` only (harmless since `p = ip * conj(ip)`). All 3 Wave-1 minor notes proactively resolved.

### 3.2 `round8/peres33_p7_exact/` (`rigidity4`, `#99 → #100`) — PASS (`0` defects)
- **Script:** [audit_peres33_p7_exact.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_peres33_p7_exact.py) (`59.46 s`, exit `0`).
- **Independently verified:**
  - **Complete `Peres-33` `m = 5, 6, 7` closure (`exact`):** Cross-checked directly against frozen Wave-1 `peres33_emptyw_zsqrt2_r8.json.gz` (`1,273` orbits, `23,804` configs) + `flagships_zsqrt2_r8.json.gz` (`4` live `b6`-family orbits identically matching `Thm B1`, `11` configs) + `p7` (`1` orbit, `1` config) = **`1,278 / 1,278` disjoint `O(3,ℤ)` orbits = `23,816 / 23,816` configs = `C(16,5)+C(16,6)+C(16,7)` (`100.0000%`)**.
  - **3rd distinct PD algorithm:** Cyclic-`(1, 2, 0)` exact `Fraction` `LDLᵀ` with full `Pᵀ L D Lᵀ P == M` reconstruction on all `90/90` separators (vs primary forward Bareiss & secondary reverse `(2, 1, 0)` `LDLᵀ`) + swapped-basis `(u₂, u₁+u₂)` `ℤ[√2]` plane PSD on `10/10` base word cuts (`8` unique words, `max_bits = 21`) & `90/90` separators (`max_h = 30, max_wt = 14`).
  - **Thms P1, P2, P3 (`exact`):** Zero-symmetry concrete cyclic-`LDLᵀ` replay on all `96` pairs + `440` triangles + `18` rank-`2` line pairs (`6` disjoint quads `== b6`, `0` quints, `48` tet-unique words `== bob6_unique`, `25`-word pigeonhole `min(p7) = 7`); middle-first `ℚ(√2)` RREF Thm P3 (`rk = 5 + 3 = 8`); BFS-queue replay of `2,859`-node Thm P2 tree (`B=1429, C=1227, W=203`, explicit `H`-invariance at every node, `90/90` seps used, **`f_cov(p7, G) = 168/24 = 7`**, exact CS `[24]*7`).
  - **Thms B1, B2, B3, W1 (`exact`):** `4/4` live `b6` orbits (`W_ℂ = {I₃/3}`, both `Re G = I₃/3` & `Im G = 0`, explicit `3×3` `ℤ[√2, i]` coplanar `(±i[e_k]_×)|_{v^⊥} = 0_{2×2}` check, `3`-word napkin `rk = 4`); `G_im = (8I₃ + i(E₀₁ − E₁₀))/24 ∈ W_ℂ(p7)` (`291/291` `D₄` orbits = `2,187/2,187` words, explicit `D₄` conjugation pushforward, **plus independent exact strict-interior proof of `dim W_ℂ(p7) = 8`**: all `2,037/2,037` blocks strictly Hermitian PD & `291/291` `span_ℝ {ℍ(v_x^⊥)}` rank `6 + 3 = 9`!); `b6` `13`-clique (`78/78`, `max_bits = 8`); `W₁` `6/6` pinned exact facets, exhaustive `12/32` extreme points of `{s ∈ [−c, b]⁴ : ∑ s_k = 0}`, `Fro² ≤ 20097/1000000` (`≤ 0.1417639`), `λ_min ≥ 92/625` (`≥ 0.1472000`).
  - Hostile CLI subprocess controls on unmodified verifiers: `20/20` primary + `20/20` indep (`40/40`) rejected.
- **Minor non-blocking notes (`4`):** `independent_verify` does not pin `W1` `ub_num` against loosening (primary rejects + summary diff locks) or `len == 3` on `b1` `bases_z2[x]` (primary rejects); benign `config_name` is type-checked only; author verifiers check `B2` PSD vs strict H-PD+`span=9` (now closed by our audit above).

### 3.3 `round8/mubf6_exact/` (`lib8to11`, `#101 → #102`) — PASS (`0` defects)
- **Script:** [audit_mubf6_exact.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_mubf6_exact.py) (`42.88 s`, exit `0`).
- **Independently verified:**
  - **`mubf6_75_m7` (`E57 [0,10,11,12,14,16,19]`, `exact`):** **`13 / 13` canonical `Stab(Titov-12)` orbits (`126` configs = `123` Wave-1 + `3`) = `50 / 50` (`100.00%`) `ℤ[√−3]` flagship specs** directly checked against pinned Wave-1 `flagships_zsqrt3_r8.json.gz`. Replayed via 3rd distinct PD method (**cyclic-`(1, 2, 0)` exact `Fraction` Hermitian `LDL^\dagger` directly in `ℚ(√−3)` + full `Pᵀ L D L^\dagger P == M` recon**) on all `212/212` separators (`212` distinct `M`, `6,347` line checks, `166` plane checks, `156,669` comb terms, `max h9=46 / wt=38`), swapped `(u+v, u−v)` planes on `740/740` cuts (`115` words, `5,180` planes, `max=16`), recursive DFS over `2,508`-node tree (`W=170, C=0, X=2169, B=169`, `d=67/bd=59`, explicit `H`-invariance of `(I, U, E)`), **`f_cov ≥ 108/16 = 27/4 = 6.75 > 6`**, plus **explicit `T H T^\dagger` / `T Hᵀ T^\dagger` matrix pushforward verified on all `18` unitary + `18` antiunitary = `36/36` `G₃₆` elements directly sampled from the tree**.
  - **Reversed `Peres-33 7 × 7 = 49` (`b6 + tet`, `exact`):** Cross-track `b6` rays identically match `#99`; `49/49` exact Born win=`1`; `500` exact minimal raysets out of `2,916` raw words; **cyclic-`(2, 0, 1)` exact `Fraction` `LDLᵀ` + full recon** on `21/21` pairs (`21` distinct `M`, `182/182` cuts, `3,822` comb terms); `12`-matrix `self_test_W_C_z2` (**exact formula, `84/84` UNIQUE PSD outcomes**, mid-first `ℚ(√2)` `rk = 5`, `det = −8`, `rank ≥ 1 ⇒ W_ℂ(b6+tet) = W_ℂ(b6) = {I₃/3}`, `A₁..A₆` kernel-basis rigidity hit `2×` each); `2,916/2,916` rev cover; CS bijection `[0, 5, 6, 3, 4, 1, 2]`.
  - All `5` receipts + `56` bonus sweep rows (`49` `comp=True`, `7` `comp=False`, `48` `Peres-33` 4-outcome POVMs) + `2` escalated raw alarms (`0` unresolved) reconciled; `20/20` primary + `20/20` indep (`40/40`) hostile CLI subprocess controls rejected.
- **Minor non-blocking notes (`3`):** `REPORT.md:79,115` attributes `A₁..A₆` kernel-ray check to both verifiers (checked by primary + our audit; `independent_verify` proves `W_ℂ={I₃/3}` via `13×6` Gauss + `det=−8` without extracting `ker_vecs`); `independent_verify:556,696` skips `settings_z2 == wg["bob_z2"]` (primary checks) & allows `True == 1` in benign `plane_ranks` (`SHA256SUMS` + primary lock); tiny stale docstring counts (`40→44`, `F→X`, `16→18`).

### 3.4 `round8/c2_sharp/` (`rigidity_c2`, `#103 → #105 → #106`) — PASS (`2` defects caught & resolved; `0` `.json.gz` rebuilds)
- **Script:** [audit_c2_sharp.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_c2_sharp.py) (`93.24 s`, exit `0`).
- **Resolved defects (`#105 → #106`, all 12 `.json.gz` certs, both `.json` receipts, `verify_c2_sharp_r8.py`, and `verify_all.sh` byte-identical/untouched):**
  1. **`verify_c2_sharp_r8_indep.py:1325` (B&B domain truncation):** Initial box had `h3 = Frac(1, 3)` instead of `Frac(1, 2)`, omitting realizable `a₃ ∈ (1/3, 1/√6 ≈ 0.408248]` (incl. `ℝ³` ONB-excluded `fc2_int = ((0,1,1),(1,0,1),(1,1,0),(1,1,1))` with `a = (1/√6)³, sp2 = sab = 1/2, sr2 = 11/4`). Pre-patch `bfs_bnb_3d` falsely certified `2 sab − sp2 ≤ 49/100` in `63` boxes (`fc2_int` hits `1/2 = 0.50`). **Fixed** to `Frac(1, 2)` (updated FIFO-BFS box counts: `W6a:457, W6b:1,319, W6c:3,169, W6d:1,553`), and pinned as the 21st built-in hostile negative control `bnb_fc2_int_a3_gt_1_3` (`21/21` rejected; also regression-tested in `audit_c2_sharp.py`).
  2. **`verify_c2_sharp_r8_indep.py:1502` (`u₂ = u₃ = 0, p = 0` boundary):** Used `sr2 = 3 − 2z + z²` instead of exact 3-state CFS `sr2 = 3 − z²` (underestimating `sr2` by `2z(1−z) = 1/2` at `z = 1/2`, witnessed by ONB-excluded `((1,0,0),(1,0,0),(√3/2,1/2,0),(0,1,0))`). **Fixed** to `[3*csr − rhs, Z0, csp − csr]` (matching primary `:594`; all 16 targets pass).
  - Author also applied both optional minor polishes (`:1495` all 7 principal minors on `3×3` PSD Hessian; `REPORT.md:53` clarifying `D₄` fixes `C₀ = (0,1,3,2)` / matching `2` omitted).
- **Independently verified:**
  - All `16` SOS targets strictly obey `c_sp, c_cyc, c_sr ≥ 0`, `Thm U2` Hessian PSD across all sign flips (all 7 principal minors), `u₃ = 0` Laplacian, and exact `u₂ = u₃ = 0` (`3 − z²` at `p = 0`, `3 − 2z + z²` at `p = (1−z)/2`).
  - All `11` new SOS certs replayed via 3rd distinct PD order (**even-odd interleaved `(0,2,4,…,1,3,5,…)` exact `Fraction` `LDLᵀ` + full `Pᵀ L D Lᵀ P == M` recon** on `787` blocks + even-odd Bareiss `rem == 0` on `256` blocks): **`424,704` exact `ℤ` equations** (`+ 207,265` pinned baseline = **`631,969`**).
  - **Direct exact `ℚ(i)` block-by-block `LHS == RHS` + every individual block `≥ 0`** across **`4,520` Hermitian forms** on BOTH deg-4 (`d4_asym_120`, `d4_asym_522`) AND deg-5 (`d5_asym_522`, `d5_522`).
  - **Thm W4** (`R_BE`, `16/16` PT even-odd `LDLᵀ`+recon `min_piv = 31.049`, all `tc > 0`, `522 = 5613584880743986/622304209029581 ≈ 9.020644243 > 9`, `17_6_7 ≈ 31.015734803 > 31`, all `3` perms of `asym522 < 9` & `asym120 < 1`); `ℂ⁴` `17/16` over `ℚ(√2)`; `W5a` chord `11/50`; `W5b` `ℝ²` qubit floor `11/64`; exact `ℚ` refutation of Wave 1's unproved `[numerical]` `w19` (`+0.011256447438 > 0`, frozen W1 untouched).
  - **3rd distinct 3D `Fraction` B&B** (max-volume best-first priority queue, `den = 12`, **full `h3 = 1/2` domain**): `W6a: 419bx`, `W6b: 1,279bx`, `W6c: 3,409bx`, `W6d: 1,617bx` (`Tr(G²) ≤ 0.419295564`, `λ₃ ≥ 0.093942118` [`3.170329×` R7 `T5(4)`]; zero-slack `W6b: Tr(G²) ≤ 0.419441031`); `W6d` cubic strictly increasing (`p₃'(1/3) = 3,400 > 0`); `ℂ^d` vs `ℂ³` vs `ℂ³`-simplex scope cleanly separated.
  - Hostile controls: `12/12` CLI disk tampers + `36/36` behind-SHA-gate parser/math tampers rejected (`48/48`) + `fc2_int` regression check `ind=False/pri=False`.
- **Remaining minor notes (`2`):** `verify_c2_sharp_r8.py:1615-1623` states `ℂ⁴` `17/16` vectors in comments (explicitly verified over `ℚ(√2)` by `indep:1522-1553` & our audit); `verify_c2_sharp_r8.py:1832` (`a3_cap`) grows rational denominators on unprunable deep-DFS negative tests (benign on all passing theorems).

---

## 4. Independent Audit Artifacts (`round8/verify/`)

- Wave 1: [audit_synth_cont.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_synth_cont.py), [audit_m56_bounds.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_m56_bounds.py), [audit_hunt_alg_povm.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_hunt_alg_povm.py), [audit_c2_sos.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_c2_sos.py), [AUDIT.md](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/AUDIT.md).
- Wave 2: [audit_peres_deform.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_peres_deform.py), [audit_peres33_p7_exact.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_peres33_p7_exact.py), [audit_mubf6_exact.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_mubf6_exact.py), [audit_c2_sharp.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/audit_c2_sharp.py), [AUDIT_WAVE2.md](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round8/verify/AUDIT_WAVE2.md).
