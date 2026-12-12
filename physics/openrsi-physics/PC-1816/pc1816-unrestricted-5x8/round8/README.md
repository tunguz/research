# PC-1816 · Round 8 Index & Verified Summary (8 December 2026)

Round 8 executed **eight** parallel research tracks across **two waves** (`4` Wave 1 + `4` Wave 2), each audited by an independent zero-shared-import skeptic script in [`verify/`](verify/). **The global minimum unrestricted question product for PC-1816 remains OPEN** (best known record: Cabello's complex `5 × 9 = 45`, `literature`; zero games with product `≤ 44` were found). Round 8 establishes **two new repository `7 × 7 = 49` zero-error game records (`exact`)**: all-real **`Peres-33 7 × 7 = 49`** over `ℚ(√2)` (beating [`../followup/real-analogue-game.json`](../followup/real-analogue-game.json) `5 × 11 = 55` by `6`) and genuinely-complex **`P7(i) 7 × 7 = 49`** over `ℚ(i√2)`.

Labels follow [`../RESULTS.md`](../RESULTS.md): **`exact`** (proof or exact-arithmetic certificate verified in stock `/usr/bin/python3 -B` 3.9.6 stdlib with assertions enabled, no `-O`), **`numerical`** (floating-point LP/SDP/SOCP/BFGS/probe optimization), **`negative search`** (nothing found in a stated bounded family), **`literature`** (external published/preprint result or prior round).

---

## Directory Index & Budget Compliance

| Wave / Directory | Role (Owner) | Status | Checksums | Cert Size (`.json.gz` + `.json`) | `du -sh` (exact B) | Standalone Replay (Cap) | Primary Report |
|---|---|---|---:|---:|---:|---:|---|
| W1 [`synth_cont/`](synth_cont/) | Skew-orthogonality `Thm S1`, `F7(z)`/`Cab(z)` `Thm S2`, synth (`proj13`) | **PASS** | `12/12` | `0 B` | `656K` (`639,832 B`) | `0.44 s` (`≤ 180 s`) | [`synth_cont/REPORT.md`](synth_cont/REPORT.md) |
| W1 [`m56_bounds/`](m56_bounds/) | `m = 5, 6` & general-`m` all-`ℂᵈ` SOS, Farkas, `SR-1..8` (`rigidity4`) | **PASS** (after `#88`) | `10/10` | `68,613 B` (`2` `.json.gz`) | `360K` (`352,663 B`) | `14.19 s` (`≤ 180 s`) | [`m56_bounds/REPORT.md`](m56_bounds/REPORT.md) |
| W1 [`hunt_alg_povm/`](hunt_alg_povm/) | **All-real `Peres-33 7×7=49`**, `1,277/1,278` P33 & `49/50` flags (`lib8to11`) | **PASS** | `33/33` | `868,287 B` (`3` `.gz` + `1` `.json`) | `8.3M` (`7,582,928 B`) | `12.87 s` (`≤ 180 s`) | [`hunt_alg_povm/REPORT.md`](hunt_alg_povm/REPORT.md) |
| W1 [`c2_sos/`](c2_sos/) | All-`ℂᵈ` `A1`/`A2`, `ℂ³` `A3`–`A6` (`λ₃ > 0.089368`), Hesse `B0`–`B2` (`rigidity_c2`) | **PASS** | `16/16` | `197,546 B` (`9` `.json.gz`) | `552K` (`526,542 B`) | `86.49 s` (`≤ 180 s`) | [`c2_sos/REPORT.md`](c2_sos/REPORT.md) |
| W2 [`peres_deform/`](peres_deform/) | **Complex `P7(i) 7×7=49`**, `P1`/`P2`, polyhedral/synth (`proj13`) | **PASS** | `10/10` | `9,436 B` (`1` `.json`) | `440K` (`429,063 B`) | `2.29 s` (`≤ 90 s`) | [`peres_deform/REPORT.md`](peres_deform/REPORT.md) |
| W2 [`peres33_p7_exact/`](peres33_p7_exact/) | `p7` all-state **`min = f_cov = 7`** → **`1,278/1,278` (`100%`)** (`rigidity4`) | **PASS** | `9/9` | `37,492 B` (`2` `.json.gz`) | `280K` (`266,809 B`) | `2.61 s` (`≤ 90 s`) | [`peres33_p7_exact/REPORT.md`](peres33_p7_exact/REPORT.md) |
| W2 [`mubf6_exact/`](mubf6_exact/) | `mubf6_75_m7` (`50/50 = 100%` flags) + rev `b6+tet` rigidity (`lib8to11`) | **PASS** | `17/17` | `660,972 B` (`2` `.json.gz`) | `956K` (`938,866 B`) | `9.25 s` (`≤ 90 s`) | [`mubf6_exact/REPORT.md`](mubf6_exact/REPORT.md) |
| W2 [`c2_sharp/`](c2_sharp/) | Tighter `4×B` **`W6c` (`λ₃ ≥ 0.093942`)** & sharp `ε=0` **`W6b`**, `R_BE` (`rigidity_c2`) | **PASS** (after `#106`) | `18/18` | `1,294,619 B` (`12` `.json.gz`) | `1.6M` (`1,592,507 B`) | `49.60 s` (`≤ 90 s`) | [`c2_sharp/REPORT.md`](c2_sharp/REPORT.md) |
| [`verify/`](verify/) | `8` zero-shared-import skeptic scripts (`audit_*.py`) & audit reports | **PASS** | — | — | `572K` | `~420 s` (`215s + 205s`) | [`AUDIT.md`](verify/AUDIT.md) · [`AUDIT_WAVE2.md`](verify/AUDIT_WAVE2.md) |
| [`verify_all.sh`](verify_all.sh) | Unified 18-stage replay (`448` prior + `125` R8 sums, `8` suites, `8` audits) | **PASS** | **`573/573`** | **`3,136,965 B` = `2.992 MiB`** | **`14M`** | **`~178 s`** author / **`~10 min`** total | — |

- **Certificates:** `30` `.json.gz` shards (`3,117,170 B = 2.973 MiB`: `1,124,087 B` W1 + `1,993,083 B` W2) + `2` `.json` game records (`peres33_7x7_real_game_r8.json` `10,359 B` + `p7_imag_7x7_game_r8.json` `9,436 B`). Every track is far under its cert cap (`≤ 250 MiB` W1, `≤ 50 MiB` W2) and replay cap (`≤ 180 s` W1, `≤ 90 s` W2).
- **Adversarial controls:** **`510/510` built-in** (`307` W1 + `203` W2) + **`236/236` independent hostile controls** (`94` W1 + `142` W2 CLI & behind-SHA-gate) = **`746/746` rejected**, plus **`36/36`** `-O` / `PYTHONOPTIMIZE=1` (and `--bogus` on `c2_sharp`) flag guards. Zero `__pycache__`, `.pyc`, `.pyo`, `.so`, `.dylib`, `.tmp`, `.DS_Store`, or Mach-O binaries.
- **Defects caught & resolved (`5 / 5`, `0` `.json.gz` rebuilds):** `3` in Wave 1 `m56_bounds` (`#86 → #88`) and `2` in Wave 2 `c2_sharp` (`#105 → #106`), detailed below.

---

## Important Cross-Wave Caveats & Superseded Bounds

1. **Exact `ℚ` refutation of Wave 1 unproved `[numerical]` `w19` separator (`c2_sharp` vs frozen `c2_sos`):** Wave 2 (`c2_sharp`) finds an exact integer `M₃ = 0` ONB-excluded tuple **`[[0, -4, -9], [7, 0, -7], [-9, 4, 0], [-6, 5, 6]]`** (squared norms `[97, 98, 97, 97]`) evaluating to **`+0.011256447438 > 0`**, rigorously refuting the unproved `[numerical]` `w19` separator logged in frozen Wave 1 [`c2_sos/results/part_b_search_r8.json`](c2_sos/results/part_b_search_r8.json). Frozen Wave 1 files are intentionally left untouched.
2. **`Thm A1` dimension scope caveat in frozen [`c2_sos/REPORT.md`](c2_sos/REPORT.md) line 14:** The executive-table cell reads `` `λ₃ > 0.045706519` (`> 1.54×` R7 in **all `ℂ^d`**!) ``. Precisely, **`Thm A1`** (`2 sp2 + sr2 ≤ 4`) and **`Tr(G²) < 0.457427109`** (Wave 2 tighter `114356777/250000000 = 0.457427108`) hold in **all finite `ℂᵈ`**, whereas the eigenvalue deduction **`λ₃(G) > 0.045706519`** (Wave 2 tighter `45706521/10⁹ = 0.045706521`, `λ₁ ≤ 0.620960146`, `s₃/s₁ ≥ 0.306416040`) is evaluated on the **`ℂ³` probability simplex** (`diag(0.54, 0.40, 0.03, 0.03)` in `ℂ⁴` satisfies `6(Tr G²)² + 6 Tr G² < 4` with `λ₃ = 0.03 < 0.0457`). Same nuance applies to `Scope = all ℂ^d` tags in `c2_sos/REPORT.md` Table §4 (L131, L133).
3. **Wave 1 → Wave 2 tightenings:** Wave 2 closes the only two open Wave 1 exact certification targets (`Peres-33 p7` `1,277 → 1,278/1,278` and `mubf6_75_m7` `49 → 50/50`) and tightens Wave 1's `Thm A5` universal `4×B` `ℂ³` bound (`pure28 ≤ 2/5`, `Tr G² < 0.422611608`) to **`Thm W6c`** (`pure28 ≤ 7/40`, **`Tr G² < 0.419295564`**, **`λ₃ ≥ 0.093942118`**) and zero-slack **`Thm W6b`** (`11 pure28 + 6 simple ≤ 0`, **`Tr G² < 0.419441031`**, **`λ₃ ≥ 0.093739652`**).

---

## Verified Highlights, Audit Fixes & Minor Notes

### Wave 1 Tracks (full detail in [`verify/AUDIT.md`](verify/AUDIT.md))

1. **`synth_cont/` — Skew-Orthogonality & Continuous Phase Families (`proj13`, `0` defects):**
   - `exact`: Re-verifies `4` record games (`Cabello 5×9`, `F7 7×7`, `Real 5×11`, `Titov 4×12`); **`Thm S1`** (bipartite `C₄`-freeness holds for all `G ≻ 0`, yet `3×3` zero counts jump `{0,1,4,6} → {0,1,2,3,4,5,6}`, `15` invertible masks vs `4` unitary, `7` `ℚ` witnesses passing `G ≻ 0`, `(i)`, & `Thm C2`, `M₅(1/2)` passing `T5(k)` for all `k ≥ 2`, single-Bob max kills `90/243` skew vs `65/243` unitary at `z=4`); **`Thm S2`** over `ℚ(ω)[z, z⁻¹]` (`F7(z)`, `z³ ≠ 1`: `21` distinct rays, `5` trine POVMs covering `1,647/2,187` identically with `0` accidental zeros; `Cab(z)` interpolates `Cabello 5×9` at `z = −1` ↔ `Titov 4 MUBs` at `z = ω`).
   - `negative search` / `numerical`: `409` synthesis runs (`102` Engine A proj + `81` Engine A POVM + `226` Engine B SAT zero patterns [`210` strict, `16` soft]): `0` alarms. *4 minor notes* (Table §7 all-pattern vs strict-only min on 4 batches; `s3_min` omitted in JSON `strict_thresholds`; collapsed Engine A runs; offline `--procs 3` mention).

2. **`m56_bounds/` — `m = 5, 6` & General-`m` Zero-Slack SOS, Farkas, & Shared Rays (`rigidity4`, `3` resolved defects):**
   - `exact`: **`9` zero-slack all-`ℂᵈ` SOS certs** (`150` SPD blocks, `61,296 B`): `fC2_m4 ≤ 32/27`, `c4_m4 ≤ 16/27`, **`Q11_16_m4 ≤ 1`** (`λ₃ > 0.001946468` in `ℂ³`), `M2_m5 ≤ 135/16`, **`sp2_m5 ≤ 1215/256 ⇒ Tr G² ≤ 9/16`**, **`c4_m5 ≤ 1215/256 ⇒ Tr G⁴ ≤ 81/256`**, `M2_m6 ≤ 144/5`, **`sp2_m6 ≤ 2304/125 ⇒ Tr G² ≤ 16/25`**, **`c4_m6 ≤ 2304/125 ⇒ Tr G⁴ ≤ 256/625`**; **`Thms E1–E5`** (zero-calculus sharp `Spec-Odd` `W_{m, d₀}` for `p = 3,5,7,9`, `ℂ³` `c3_re ≤ C(m−1,3)+1/8`, all-`ℂᵈ` `λ₁ < (m−2)/(m−1)`); **`11` exact `ℚ³` Farkas barriers** (`72` Pythagorean witnesses, `7,317 B`); **`Thms SR-1–SR-8`** (`SR-4` qubit exclusion, `SR-7b` scoped to `m = 6`).
   - `numerical`: `results/m56_bfgs_audit_r8.json`.
   - *Resolved audit fixes (`#86 → #88`, zero `.json.gz` rebuilds):* **(1)** Closed `5` hostile CLI bypasses in `independent_verify_m56_ldl.py` (`fk_dummy_ray_povm`, `fk_bool_in_pmat`, `fk_empty_ub_mask`, `sos_9x_dup_cert`, `sos_swap_w_sp2_c4_m5`) + `5` regression controls (`10 → 15`); **(2)** closed `(w_sp2, w_c4)` swap in `verify_m56_bounds.py:1184–1203` + `4` regression controls (`38 → 42`); **(3)** fixed `REPORT.md:206–208` `Cor. SR-7b` quantifier to **`m = 6`** (`m ≥ 7` gives `(m−2) ≥ 5`-tuple). *2 minor notes* (BFGS printed crossing `0.001887` vs root `≈ 0.00188618`; `~11 s` vs `14.19 s` wall time).

3. **`hunt_alg_povm/` — All-Real `Peres-33 7 × 7 = 49` & Algebraic Closures (`lib8to11`, `0` defects):**
   - `exact`: **NEW repository all-real record `Peres-33 7 × 7 = 49`** over `ℚ(√2)` at `|Φ₃⟩` (`certs/peres33_7x7_real_game_r8.json`, `10,359 B`): `p7` (`7` real ONBs, `21` rays) vs `6` real ONBs + `1` four-outcome tetrahedron POVM (`22` Bob outcomes), `49/49` exact Born win `= 1`, `2,187/2,187` fwd & `2,916/2,916` rev excluded, `drop1 = [36]*6 + [48]`, exact classical max **`48/49`** across all `6,377,292` strategies (`252` optimal Alice words). Also `1,287` `ℤ[√2]` all-state certs (**`1,277/1,278`** `Peres-33` `m = 5, 6, 7` orbits = `23,815/23,816` [`99.9958%`], plus `sqrt2_real_ext m=6` `W = ∅` and `13` flagships) and **`12/13`** `ℤ[√-3]` flagship orbits (`123` configs, `49/50` specs, `0` `G`-splits).
   - `negative search` / `numerical`: `8,002` raw JSONL rows (`7,974` `comp=True`, `28` `comp=False` accounted for) + `27/27` exhaustive `p7+k` + `604` non-max probes; `0` unresolved alarms (tight hit maps to `F7` via `G432[216]`). *2 minor notes* (empty-entries parity on primary verifiers rejected by indep/`verify_receipts`; unreachable dead `tree` unpacking typo at `verify_receipts_r8.py:610`).

4. **`c2_sos/` — Universal `4×B` State Bounds & Part B Hesse / Farkas Barriers (`rigidity_c2`, `0` defects):**
   - `exact`: All-stratum closure with zero unproved `Thm U2` corner reductions (`U2` gated strictly to `c_sp ≥ c_sab ≥ 0, c_sr ≥ 0`). All-`ℂᵈ` sharp `ε = 0` SOS: **`Thm A1`** `2 sp2 + sr2 ≤ 4` (`Tr G² < 0.457427109`, `ℂ³`-simplex `λ₃ > 0.045706519`) & **`Thm A2`** `f_{C2} ≤ 32/27` (sharp in `ℂ⁴`). `6` `ℂ³` deg-4 `16×16` matrix-SOS certs (`215,040` `ℤ` eqs, `300` PD blocks) + pinned R6 `cert_c2_exact_t1` + **`Cor A4`** `6 sp2 + sr2 + 2 t3_re ≤ 8201/1000` + **`Thms A3/A5s/A5s2`** (sharp `ε = 0`) + **`Thm A5`** (`pure28 ≤ 2/5`: `Tr G² < 52826451/125000000 = 0.422611608`, `λ₁ < 0.577298187`, `λ₃ > 0.089368479`, `s₃/s₁ > 0.435556948`; superseded by Wave 2 `W6c`/`W6b`) + **`A5e`** (`≤ 3/20`) + **`A6`** (`≤ 7/8`). Part B **`Thms B0, B1a, B1b, B2`** (Hesse `81 = 9 + 72` orbits; `ℚ-SO(3)³` matching all `19` real `deg ≤ 6` & `33/33` real `deg ≤ 8 + np` invs; Eisenstein-perturbed Hesse matching all `20/20` complex `deg ≤ 6` Bargmann invs incl. `t3_im² = 470/9261`).
   - `numerical`: `part_a_audit_r8.json`, `part_b_search_r8.json` (**see Cross-Wave Caveat #1 above re: `w19` refutation!**). *2 minor notes* (`REPORT.md:14` scope caveat #2 above; benign metadata/index leniency in `indep` Farkas parser rejected by primary & `SHA256SUMS`).

### Wave 2 Tracks (full detail in [`verify/AUDIT_WAVE2.md`](verify/AUDIT_WAVE2.md))

5. **`peres_deform/` — Genuinely-Complex `P7(i) 7 × 7 = 49` & Polyhedral Sweep (`proj13`, `0` defects):**
   - `exact`: **NEW-in-repo genuinely-complex `P7(i) 7 × 7 = 49` zero-error game over `ℚ(i√2)`** (`certs/p7_imag_7x7_game_r8.json`, `9,436 B`, `49/49` exact Born win `= 1`, `72` zeros, `0/2,187` fwd & `0/2,916` rev uncovered, `drop1 = [36]*6 + [48]`, exact classical max **`48/49`** across `6,377,292` strategies, `max |Im B|² = 25/512`, `7` rational overlaps `{0,1/16,1/4,3/8,1/2,9/16,1}`, `Peres-33(i)` `33v/72e/16b` KS UNSAT); **`Thm P1`** (rigidity RREF ranks); **`Thm P2`** (`ℚ(√2)[z, z⁻¹]`, `4` universal POVMs covering `1,611/2,187`, `0` accidental zeros); `18/18` polyhedral tight frames.
   - `negative search` / `numerical`: `13,328` polyhedral + `202` synthesis runs (`0` alarms). *1 minor note* (`p[-k] == p[k]` checked for `k > 0` only, benign since `p = ip · conj(ip)`).

6. **`peres33_p7_exact/` — Complete `Peres-33` `m = 5, 6, 7` Closure (`1,278 / 1,278`, `rigidity4`, `0` defects):**
   - `exact`: Zero-gap two-sided all-state proof **`min(p7) = f_cov(p7, G) = 168/24 = 7`** (`2,859`-node tree, `90/90` separators, exact CS `[24]*7`), closing **`Peres-33` `m = 5, 6, 7`** to **`1,278 / 1,278` disjoint `O(3, ℤ)` orbits = `23,816 / 23,816` configs (`100.0000%`)** (`1,273` W1 `empty_W` + `4` live `b6` + `1` `p7`). Plus **`Thms B1–B3, W1`**: `4/4` `b6` orbits have `W_ℂ = {I₃/3}`; `G_im = (8I₃ + i(E₀₁ − E₁₀))/24 ∈ W_ℂ(p7)` (with independent strict **`8`-dim interior** proof in `audit_peres33_p7_exact.py`: `2,037/2,037` strict Hermitian PD blocks & `291/291` `span_ℝ` rank `9`); `b6` `13`-clique; `W₁` `Fro² ≤ 20097/1000000`, `λ_min ≥ 92/625`. *4 minor notes* (`indep` schema leniencies locked by primary & summary diff; `B2` strict interior checked by audit).

7. **`mubf6_exact/` — Complete `ℤ[√−3]` Flagships (`50 / 50`) & Reversed `b6 + tet` Rigidity (`lib8to11`, `0` defects):**
   - `exact`: Closes final `ℤ[√−3]` flagship **`mubf6_75_m7`** (`E57 [0,10,11,12,14,16,19]`: `2,508`-node `G₃₆`-orbital tree, `212/212` separators, **`f_cov ≥ 108/16 = 27/4 = 6.75 > 6`**), reaching **`13 / 13` `Stab(Titov-12)` orbits (`126` configs) = `50 / 50` (`100.00%`) specs**. Proves reversed **`Peres-33 7 × 7 = 49` (`b6 + tet`)** self-tests **`W_ℂ = {I₃/3}`** (`500` minimal raysets, `21/21` pair separations, `84/84` unique PSD outcomes, `det = −8`, `A₁..A₆` kernel-basis rigidity, CS bijection `[0,5,6,3,4,1,2]`).
   - `negative search` / `numerical`: `56` bonus sweep rows (`49` `comp=True`, `7` `comp=False`, `48` Peres-33 4-outcome POVMs); `2` escalated raw alarms, `0` unresolved. *3 minor notes* (kernel-ray attribution in `REPORT.md:79,115`, minor `indep` skips locked by primary/`SHA256SUMS`, tiny docstring counts).

8. **`c2_sharp/` — Sharpened Universal `4 × B` Bounds, Zero-Slack `W6b`, & `R_BE` No-Go (`rigidity_c2`, `2` resolved defects):**
   - `exact`: `11` new `16×16` matrix-SOS certs (`424,704` new `ℤ` eqs; `631,969` incl. baseline; `787` `LDLᵀ` + `256` Bareiss blocks) + **`Thm W4`** (`R_BE` exact PPT no-go: `522 ≈ 9.020644 > 9`, `17_6_7 ≈ 31.015735 > 31`) + `ℂ⁴` `17/16` (`ℚ(√2)`) + `W5a` chord `11/50` + `W5b` `ℝ²` qubit floor `11/64` + exact `ℚ` `w19` refutation (Caveat #1). Best universal `ℂ³` `4×B` bounds (3D `Fraction` B&B, full `h₃ = 1/2`):
     - **`Thm W6c`** (`pure28 ≤ 7/40`, headline, slack `1/320` above `11/64`): **`Tr(G²) < 104823891/250000000 = 0.419295564`** (root `∈ [0.419295563, 0.419295564]`), **`λ₁ ≤ 0.572724549`**, **`s₁ ≤ 0.756785670`**, **`λ₃ ≥ 46971059/500000000 = 0.093942118`** (`3.170329×` R7 `T5(4)`, trims `35.965%` of R5 `Thm S2`), **`s₃ ≥ 0.306499784`**, **`s₃/s₁ ≥ 0.447425887`** (`55.78%` of gap to `5/12` closed vs W1 `A5`).
     - **`Thm W6b`** (`11 pure28 + 6 simple ≤ 0`, sharp `ε = 0`): **`Tr(G²) < 419441031/1000000000 = 0.419441031`**, **`λ₁ ≤ 0.572927014`**, **`λ₃ ≥ 23434913/250000000 = 0.093739652`** (`3.163496×` R7), **`s₃/s₁ ≥ 0.446904910`**.
     - **`Thm W6a`** (`exact31_noS ≤ 0`, sharp `ε = 0`): **`Tr(G²) < 0.421541284`**, **`λ₃ ≥ 0.090835291`**; **`Thm W6d`** (`exact31 ≤ 69/100`): **`Tr(G²) < 0.424634677`**, **`λ₃ ≥ 0.086619810`**.
     - Separating witnesses: `G_sep1 = diag(287/500, 213/1000, 213/1000)` (`Tr G² = 0.420214`, passes `A5` & `W6a`, excluded by `W6b` & `W6c`); `G_sep2 = diag(72/125, 53/250, 53/250)` (`Tr G² = 0.421664`, passes `A5`, excluded by `W6a`).
   - *Resolved audit fixes (`#105 → #106`, zero `.json.gz` rebuilds):* **(1)** `verify_c2_sharp_r8_indep.py:1325` widened truncated `bfs_bnb_3d` initial box `h3 = Frac(1, 3) → Frac(1, 2)` (pre-patch omitted realizable `fc2_int` at `a₃ = 1/√6 ≈ 0.408248`, falsely certifying `2 sab − sp2 ≤ 49/100` in `63` boxes; pinned as 21st neg ctrl `bnb_fc2_int_a3_gt_1_3`; updated BFS counts `W6a:457, W6b:1,319, W6c:3,169, W6d:1,553`); **(2)** `verify_c2_sharp_r8_indep.py:1502` fixed `u₂ = u₃ = 0, p = 0` Bernstein `sr2` from `3 − 2z + z²` to exact 3-state CFS `3 − z²` (`[3*csr − rhs, Z0, csp − csr]`). Also applied 7 principal minors on `3×3` Hessian (`:1495`) & `REPORT.md:53` `D₄` clarification. *2 minor notes* (`ℂ⁴` `17/16` comment-only in primary [exact in `indep` + audit]; `a3_cap` denominator growth on unprunable deep-DFS neg tests).

---

## Exact Replay Command

Requires only stock macOS `/usr/bin/python3` (`3.9.6`, standard library only, run **without** `-O`; zero third-party imports):

```bash
bash round8/verify_all.sh
```

This checks all `448/448` frozen prior SHA-256 entries (`16` manifests) plus `RESULTS.md[:48567]`, `HANDOFF.md`, and `nonmax/results/cegar_*.json`, runs all **8** Round 8 track verifier suites (`125/125` SHA-256, `36/36` flag guards, `510/510` built-in negative controls), runs all **8** zero-shared-import independent skeptic audit scripts (`236/236` extra CLI/behind-gate hostile controls; `746/746` combined), re-verifies all **`573/573` SHA-256** checksums and clean tree hygiene under `round8/`, and prints per-stage and total wall times (`~10 min` total).
