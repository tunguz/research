# PC-1816 · Round 4 Independent Skeptic Audit (`round4/verify/AUDIT.md`)

**Overall verdict:** **PASS** across the `round3/` baseline and all three Round 4 tracks (`proj13`, `lib8to11`, `rigidity4`), after resolving two genuine defects caught in `rigidity4` (plus three minor `rigidity4/REPORT.md` documentation fixes). **The global PC-1816 minimum question product remains OPEN** (current record: Cabello's `5 × 9 = 45`, `literature`). All protected paths (`followup/`, `nonmax/results/cegar_*.json`, `round3/`, `RESULTS.md`, `HANDOFF.md`) are untouched and verified by SHA-256.

**Environment:** Every claimed `exact` verifier and all three independent skeptic audit scripts were executed inside the sandbox on stock system `python3` (`Python 3.9.6`, standard library only, assertions enabled, no `-O`, concurrency `≤ 2`). All `181/181` SHA-256 entries across `followup/` (`12`), `round3/` (`8`), `round4/proj13/` (`111`), `round4/lib8to11/` (`37`), and `round4/rigidity4/` (`13`) verified `OK`.

---

## 1. Summary Matrix

| Scope | Author Ref | Status | Exact Verifier Replay (`python3 -B`, 3.9.6 stdlib) | Independent Audit Script | SHA-256 | Defects Found |
|---|---:|---|---|---|---|---|
| `round3/` baseline | `#4` | **PASS** | `bash round3/verify_all.sh` (exit `0`, 36 neg ctrls, `2/2` `m=10` & `4/4` `m=11` orbits, SOS lemmas) | Logic audit of `verify_ext_all_states.py` & `verify_proj13_lemmas.py` | `8/8 OK` | `0` |
| `round4/proj13/` | `#6`, `#7` | **PASS** | `bash round4/proj13/verify_all.sh` (`0.63 s`, `65/65` certs, `426/426` neg ctrls, `-O` rejected) | [`audit_proj13.py`](audit_proj13.py) (`~6 s`, `17` extra hostile ctrls) | `111/111 OK` | `0` (3 minor notes) |
| `round4/lib8to11/` | `#11`, `#13` | **PASS** | `bash round4/lib8to11/verify_all.sh` (`~12 s`, `15/15` certs double-verified, `217/217` neg ctrls, `5/5` `-O` rejected) | [`audit_lib8to11.py`](audit_lib8to11.py) (`1.09 s`, `10` extra hostile ctrls) | `37/37 OK` | `0` (1 minor note) |
| `round4/rigidity4/` | `#9`, `#12`, `#14`, `#15`, `#16` | **PASS** (after fixes) | `bash round4/rigidity4/verify_all.sh` (`~22 s`, `5/5` verifiers) + re-verified hardened `verify_real_families.py` (`1.17 s`, `6/6` neg ctrls, `5/5` `-O` rejected) | [`audit_rigidity4.py`](audit_rigidity4.py) (`4.71 s`, forged-cert & hostile ctrls) | `13/13 OK` | **`2` resolved** (+3 report fixes) |

---

## 2. Baseline Audit (`round3/`)

- **Logic review:** Audited `round3/verify_ext_all_states.py` (`act_hermitian_inv4`, Voronoi stabilizer cuts, `F`/`B`/`P` tree semantics, `Z[√-3]` Sylvester PD, `G432` orbits, monotonicity) and `round3/verify_proj13_lemmas.py` (4-basis 10-ray SOS identity over `Z[i]`, degeneracy guards `y[1], y[2], x[0]`, 15v/27e core, 2-zero rule docstring). No genuine flaws found.
- **Replay:** `bash round3/verify_all.sh` exited `0`; all 5 extension certificates verified in both `Z[√-3]` (`--selftest`, `36` negative controls) and `Z[ω]` (`independent_skeptic_check.py`), covering `2/2` 10-basis orbits (`13/13`) and `4/4` 11-basis orbits (`78/78`); `verify_proj13_lemmas.py` passed.

---

## 3. Track Audits & Verified Claim Labels

### 3.1 Track `proj13` (`round4/proj13/`) — **PASS**

- **Verified claim labels:**
  - **`exact`:** 5-tier automated pure-orthogonality core certifier & `65/65` certificates (`59 M_lp`, `5 regamma_sdp`, `1 pole_4basis`; closing all `7/7` Round 3 cores + `58` new Round 4 minimal `M_lp` cores, down to `15v/26e`, `5` triangles); 4-basis 10-ray `Z[i]` SOS lemma (17 monomials); strengthened `5×8` shared-ray necessity `∑ E(a,b) ≥ 2` (`max₀ = 25, max₁ = 65 ⇒ 240 < 243`); Reiman `C₄`-free lower bounds for `k` distinct ONBs (`k=7 ⇒ R≥12`, `k=8 ⇒ R≥13`, `k=13 ⇒ R≥18`; see wording note below); reduced lex-leader symmetry breaking (`symbreak_proj.py`); E57/Cabello `Z[ω]` positive controls; exact per-model blocking of all `547/547` SAT proposals (`226` for `5×8`, `321` for `6×7`).
  - **`numerical` / `negative search`:** Levenberg–Marquardt recovery of Cabello `5×9`; bounded CEGAR & sub-family sweeps (`5×8` and `6×7` remain globally **OPEN**; runs hit wall-time limits without `UNSAT`).
- **Independent checks ([`audit_proj13.py`](audit_proj13.py)):**
  - From-scratch monomial dictionary replay + exact `Fraction` `LDLᵀ` across all `65/65` certs (`0.34 s`).
  - Exact edge-for-edge source match of all `7/7` Round 3 cores against `round3/track2_{5x8,6x7}.json` and triangle counts (`9,8,7,8,7,7,6`).
  - Exact backtracking confirmation that all `65/65` certs are pairwise non-isomorphic (`R` counts `{15:6, 16:6, 17:17, 18:12, 19:10, 20:4, 21:3, 22:2, 23:2, 25:1, 27:1, 28:1}`).
  - Smallest core `r4_5x8_sym_mlp_m7.json`: verified `15v/26e`, `5` triangles, `14 μ + 3 ν + 57 α`, `rhs = -331`, non-3-colorable, KS 01-colorable, and dropping every single one of its `26` edges causes `verify_cert` to reject.
  - Cabello `5×9` positive control: exact `Fraction` `LDLᵀ` confirms `3M - J ⪰ 0` (rank `8 ≤ 8`) and all `33` moment blocks `B_u ⪰ 0` (max rank `5 ≤ 6`, `6,696` nonzero `Im` triples).
  - Non-injective homomorphism test: `0/65` certified cores admit even a non-injective graph homomorphism into `E57` (`5.00 s`).
  - `17` additional hostile negative controls rejected (last-minor-0/negative `Z_u` with positive leading minors, positive-diag/positive-det mid-minor-negative, `rhs == 0`, `bool` injection, reversed duplicate edge, self-loop, duplicate vertex in `Z_u.S`, `Z_u` inside `M_lp`, `pole_4basis` swapped `e0/e1` / unmerged `contra_edge` / `split_2zero x1==x2`, `mu=None`, `alpha=dict`).
  - Exhaustive ordered assignment verification (`4⁵` / `4⁴`) of `5×8` shared-ray bounds (`max₀ = 25, max₁ = 65`); truth-table match of `lex_leq_reduced` on `100` random permutations × `64` assignments.
  - Full JSON reconciliation of `REPORT.md` §3 (`5×8`: `226 = 132 + 31 + 63`; `6×7`: `321 = 187 + 45 + 89`; `547/547` exact, `0` numerical/unresolved/found; `cegar_5x8_sym.json` has `force_shared_ab=True, min_shared_ab_eq=2, sym_clauses=12274`; `cegar_6x7_sym.json` has `force_shared_ab=False, sym_clauses=12274`).
- **Minor wording / receipt notes (no label invalidation):**
  1. `proj13/REPORT.md` (Exec. Summary / §1.1) and `verify_proj13_certs.py:248-249` describe `R ≥ 13` (`5×8`) and `R ≥ 12` (`6×7`) as "unconditional (`k ≥ 8` / `k ≥ 7` distinct Bob bases)". Strictly, `k ≥ 8` / `7` assumes pairwise distinct bases within each party (WLOG for *game existence* by §1.1, not unconditional on `R` if a party repeats a basis); the Reiman bound itself is exact for any `k` distinct ONBs in `ℂ³`.
  2. `proj13/REPORT.md` §2.3 L94 extra numerical positive controls (`Peres-33`, real Cabello closure, `50/50` Haar `ℂ³` graphs, dropping edge 0 of `r3_5x8_core2`) lack archived JSON receipts (unlike `control_5x9.json` and the exact `Z[ω]` E57/Cabello checks inside `verify_proj13_certs.py`). Also `certs/` byte sum is `277,207 B` (`416 KB` in report is APFS block `du`).
  3. In `verify_proj13_certs.py`, setting optional list fields (`mu`, `alpha`, etc.) explicitly to `None` raises `TypeError` instead of `CertError` (still rejected with nonzero exit, never accepted).

### 3.2 Track `lib8to11` (`round4/lib8to11/`) — **PASS**

- **Verified claim labels:**
  - **`exact` (all pure/mixed states incl. rank-deficient marginals, all arbitrary finite complex opposing POVMs):** All `15/15` new standalone certificates — reversed real `5×11` (`followup/real-analogue-game.json`, exact `min = 5`), `REAL9` (`min ≥ 6`, covering `9/9` `8`-basis subsets), all `11/11` `O(3, ℤ)` orbits of `REAL9 + [b₁, b₂]` (`136/136` configs, `min ≥ 5`, plus monotonicity over `17/17` `REAL9 + [b]` and `6,273` `real2` `m = 9, 10` sub-configs), and `9/9` `E57` `8of9` subsets of Cabello's nine (`min ≥ 6` over `ℤ[√-3]`). Total `173` direct target-family configs / `6,446` distinct configs (exact disjointness verified), plus `3,627` `round3/` monotonicity corollary configs (`exact` via `round3/`). All 15 certs pass independent Sylvester and `Fraction` `LDLᵀ` verifiers (`217/217` neg ctrls).
  - **`numerical` / `negative search`:** Exhaustive `E57` `m ∈ {8,9,10,11}` screen at `G = I/3` (`6,874/6,874` `G432` orbits = `2,169,268` configs, `0` unresolved), `80/80` `real2` orbits (`1,253` configs), `30/30` `u12` `cab9`-extension orbits (`6,844` disjoint extensions across 4 conjugate copies), `75` `u12` + `104` `gauss2` targeted seeds, and non-maximal `G ∈ W` probes (`dead_at_I ≠ (W = ∅)` witness `[1,3,5,7,10,11,14,16]`).
- **Independent checks ([`audit_lib8to11.py`](audit_lib8to11.py)):**
  - Independent De Morgan check (`243` Alice tuples) confirming `0 / 1,259,712` uncovered words of reversed `followup/real-analogue-game.json`, all 5 Alice bases essential, and exact completeness.
  - **Third-ring** verification over `ℤ[ω]` of `cert_e57_8of9_clique6.json` (antiunitary `swap_g: (r₀, r₁, r₂) ↦ (r₀*, r₂*, r₁*)`, all 17 cuts, 6 distinct words, 15 PD pairs).
  - **Third-method** exact fraction-free Bareiss PD verification across all `14` real `ℤ` certificates' prune matrices, plus exact `cert_rev_real5x11.json` 5-clique traces `[-2, -6, -2, -3, -4, -2, -132, -2, -7, -86]`.
  - Exact ray/basis ordering match against `search/e57_search.py` and `followup/real-analogue-game.json` (`Bob 0..8 == [1,2,3,4,5,6,7,12,13]`, `Alice 0..4 == [0,22,23,24,25]`).
  - Independent exact Burnside `G432` orbit count verification: `{8: 1089, 9: 1599, 10: 2014, 11: 2172}` (`6,874` orbits = `2,169,268` configs).
  - `10` extra hostile controls rejected (root `P` node, non-injective `match_subseteq`, reused word in `B` node, out-of-range mask bit `1 << 500`, duplicate/OOB `idx`, `bool` `sym_coeff`, non-diagonal complex `det == 0` in `ℤ[√-3]`, self-pair `i == j`, verified `K = 5` on `real9_k5` and `K = 4` on all `11` `real11_*`).
  - Full table & JSON reconciliation (`min_lb`: `m=8: 5.014706`, `m=11: 4.013841`; `m=11` `n_S ∈ [7, 52]`, `max nodes = 18,279`; `m=9,10` monotonicity breakdowns; `real2_orbits`, `u12_gauss2_final`, `nonmax_kpart_checks`, `nonmax_kpart_extra`, `e57_m11_pass3`; exact disjointness of `6,446` and `3,627`).
- **Minor numerical precision note (properly labeled `numerical`):**
  1. In `round4/lib8to11/engine.py:819,899`, `price_best_first` drops tiny dual entries `0 < μ[i] ≤ 1e-9` while `run_cg` sums full `μ` for the Farley lower bound; truncation error is `≤ n_w · 10⁻⁹ ≤ 10⁻⁴`, over two orders of magnitude below the `≥ 0.0138` margins above `T(m)`.

### 3.3 Track `rigidity4` (`round4/rigidity4/`) — **PASS** (after 2 defect fixes)

- **Defects caught and verified resolved (no certificate rebuild needed):**
  1. **Invalid `R2` chart symmetry argument (`#12` → fixed in `#14`):** `verify_real_families.py:35-36` originally claimed `S_02`/`S_12` conjugation sorts `0 ≤ x ≤ y ≤ z ≤ 1`. False because odd signed permutations in `SO(3)` flip the sign of `xyz` (missing `258/500 ≈ 50%` of `SO(3)`). The chart `w = 1, 0 ≤ x ≤ y ≤ z ≤ 1` *is* valid via full two-sided signed-permutation symmetry `O ↦ S O T` (`S, T ∈ SO(3)` signed perms). Fixed with cyclic `C_1` + exact 2-case reduction (`x+y+z ≤ 1` via `p_A=(1,0,-1,0)` → `(1+y, x-z, x+z, 1-y)`; `x+y+z ≥ 1` via `p_C=(1,-1,-1,1)` → `(1+x+y-z, x+y+z-1, 1-x+y+z, 1+x-y+z)`; redundant Case B also verified), plus exact polynomial-grid proofs in `ℤ[w,x,y,z]` inside `verify_quaternion_identities()` (`625` pts for deg-`≤4` orthogonality, `81` pts for deg-`≤2` symmetry identities).
  2. **Unchecked chart key vs. inner `(fam, chart)` tag (`#15` → fixed in `#16`):** `verify_real_families.py:486-488` passed `data[k]` to `verify_chart` without checking `entry["fam"]`/`entry["chart"]` against `k` (and `L329` used `else:` for `"z1"`), so a forged certificate with `data["R2_w1"] = data["R1_w1"]` exited `0` (`PASS`). *(The pinned `cert_real_families.json.gz` itself already matched all 4 `(fam, chart)` keys.)* Hardened `verify_chart(entry, exp_fam, exp_chart)` with dict/key/tree/node checks, explicit `elif chart == "z1": ... else: raise ValueError("unknown chart")`, explicit `fam == "R2" and chart == "w1"`, and 2 new negative controls (`6/6` total).
  3. **`rigidity4/REPORT.md` precision fixes (`#12` → fixed in `#14`):**
     - §6 completeness error updated `≤ 2e-15` → `≤ 3.2e-15` (exact max in `povm_subgrad_results.json`).
     - Row `ℂ³ [3,3,3,4] (0.20, 0.65)` (`4/4` runs), the 6-point fixed-Hesse split-ray curve, and §1.3 / Exec. Summary row 9 (`600+` restarts) explicitly flagged as separate unlogged ad-hoc runs outside `povm_subgrad_results.json` (`11` rows, `106` runs); documented the `±0.01` soft-hinge validity slack (`povm_subgrad.py:276`).
     - §4.1 Thm C3 proof tightened with exact `d = 1/8` slice `P(a,b,c,1/8) = 36(v − 7/64)² + 1/64 ≥ 1/64 > 0`, sign of `54(8d − 1)`, `d = 0` reduction `(1−6c)²(1−3c)²`, and exact `c = d` SOS identity `16 P(a,b,c,c) = 9(8p+24c²+4c−1)² + (12c−1)²(7−48c)` (all independently verified exact over `ℚ`).
- **Verified claim labels:**
  - **`exact` (all pure/mixed states incl. rank-deficient marginals, all arbitrary finite complex opposing POVMs unless noted):**
    - `verify_hesse_radius.py` (`Q(√3)`): Thm A (`‖Δ‖_F ≤ 159/10000`, single-basis `≤ 9/1000`, aligned projector `≤ 749/100000`, **unaligned projector `≤ 1/1000`**), Thm B (Haagerup 4-torus ball `0 < ‖θ‖_2 ≤ 7/100` rad, contraction ratio `0.88987`), `6/6` neg ctrls.
    - `verify_hadamard4_global.py` + `cert_hadamard4.json.gz`: complete 4-parameter Haagerup family global rigidity (`vol = 1`, `max_depth = 40`, `B = 40,669`, `S = 15,233`, `H = 214`, `D = 25,223`, `231,233` duals, `962` cached angles, all 4 boundary Hesse orbit minimizers in `H` leaves, `6/6` neg ctrls).
    - `verify_real_families.py` + `cert_real_families.json.gz`: global `W = ∅` over all `O ∈ O(3)` for `R1` (`D = 3,351`), `R2` (`D = 1,156, X = 379`), `R3_w1` (`D = 8,306, X = 1,219`), `R3_z1` (`D = 17,812, X = 1,007`), all `vol = 1`, `6/6` neg ctrls.
    - `verify_titov_reversed.py` (`ℤ[ω]`): complete classification of all `4,095` nonempty subsets of Titov's 12 Hesse POVMs (`k=12`: min `4`; `k=11`: `12` subsets, exact min `5`; `1 ≤ k ≤ 10`: `4,082` subsets, `W = ∅`), `9/9` neg ctrls.
    - `verify_born_theorems.py`: Thm C1 (`Q³` Farkas barriers, `10`-inv at `I/3` & `diag(1/2,1/4,1/4)` and `17`-inv on Cabello real 4-basis), Thm C2 (`a²+b²+c²+ab+bc+ca ≤ 1` for antidistinguishable triple ⇒ `3(Tr G²)² + 3 Tr(G⁴) ≤ 1`, valid for **`≤3`-outcome Bob POVMs** and rank-deficient `G`, giving `λ₁ ≤ 0.604459` on `s₂ = s₃`), Thm C3 (`min_{O∈O(3)} ∑ O_{ij}⁴ = 11/9` uniquely at Cabello signed perms; no real `1/√3` equiangular 4-tuple), `4/4` neg ctrls.
    - Elementary §4.1 real-marginal reduction and 3-bases-sharing-a-ray exclusion (note the latter uses `s₁ < s₂ + s₃ ⇒ rank G = 3`).
  - **`numerical` / `negative search`:** Unlogged conjectured 4-outcome extension of `a²+b²+c²+ab+bc+ca ≤ 1` (`max = 1.0000000000`, `600+` ad-hoc restarts); Stinespring Riemannian subgradient search (`106` logged runs in `povm_subgrad_results.json` + unlogged `ov_max = 0.65` and split-ray curve diagnostics).
- **Independent checks ([`audit_rigidity4.py`](audit_rigidity4.py)):**
  - `5/5` verifiers reject `python3 -O`.
  - Independent `ℤ[√-3]` replay of Titov `k = 11` 5-clique and both `k = 10` orbit certificates.
  - First-principles audit of every constant/bound in `verify_hesse_radius.py` + `200/200` perturbed dual stress tests at `r = 0.0159` (`min_eig = 9.494e-5`), Corollary A3 check, hostile `LDLᵀ` rejection.
  - Haagerup 4-torus: Machin `π`, `cis_int` reduced-angle check (`max_err = 7.02e-15 < 1e-14`), `72/72` `GL(4, ℤ)` invariants, `300 × 3` exact `ℚ(√3)[i]` Fourier plane cross-checks, `2,000` `tri_interval_exact` checks, `200` `S` and `100` `D` leaves verified at all `16` box corners, hostile `bool` in `k_shift` & last-minor-0 Sylvester rejected.
  - Real `O(3)` families: verified exact 2-case (`A` & `C`) and 3-case `R2` proofs (`10,000` & `20,000` random quaternions, `0` misses), `4 × 50` `D` leaves exact integer PSD at all `8` corners, boundary `X` skip `lo0 == hi1` rejected, pinned `cert_real_families.json.gz` key-match verified, and **CLI forged-cert subprocess test (`data["R2_w1"] = data["R1_w1"]`) rejected with `"chart key mismatch"`**.
  - Born theorems: C2 fuzz (`1,000` tuples, `max = 0.866593 ≤ 1`), both equality points exact, all updated C3 `ℚ`-polynomial identities verified on exact interpolation grids.

---

## 4. Protected-Path Integrity

All protected files match baseline digests and timestamps:
- `followup/SHA256SUMS`: `12/12 OK` (includes `../search/{e57_search,cover,zw}.py` and both `cegar_*.json` files).
- `nonmax/results/cegar_B8_state.json`: `ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c`
- `nonmax/results/cegar_P4B11_state.json`: `4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4`
- `round3/SHA256SUMS`: `8/8 OK`
- `RESULTS.md` (`16,066 B`, Dec 7 16:08) and `HANDOFF.md` (`27,349 B`, Dec 7 14:45): unchanged.
- `../private-bench/`: never read or touched. No packages installed, no git commits/pushes made.

---

## 5. Remaining Open Items (Global PC-1816 Status)

1. **Global shapes `5×8` (`40`), `6×7` (`42`), `6×6` (`36`), `5×7` (`35`), `4×10` (`40`), `4×11` (`44`):** Still globally **OPEN**; best known game remains `5×9 = 45`.
2. **Projective `5×8` / `6×7` at `|Φ₃⟩` (`proj13`):** CaDiCaL SAT time (`92–99%` of wall time) now dominates; exhaustive `UNSAT` not yet reached. Non-maximal states and non-projective POVMs at `5×8`/`6×7` remain open.
3. **Fixed-library `m = 8..11` (`lib8to11`):** `E57` full `G = I/3` screen (`6,874` orbits) and `u12`/`gauss2`/`real2` screens are `numerical` (mostly at `G = I/3`); upgrading remaining `E57`/`u12` orbits to all-state `exact` certificates remains open.
4. **Four-setting rigidity (`rigidity4`):** Complement of the 4D Haagerup torus, `R1`/`R2`/`R3`, and the `0.001` unaligned Hesse ball in 16D `SU(3)³` / 9D `SO(3)³` remains open; general non-projective 4-setting Alice POVMs remain open (`negative search`); extending Thm C2 (`a²+b²+c²+ab+bc+ca ≤ 1`) from `≤3`-outcome to arbitrary 4-outcome Bob POVMs in `ℂ³` remains an open conjecture.

---

## 6. Independent Audit Replay Commands

```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8
python3 -B round4/verify/audit_proj13.py
python3 -B round4/verify/audit_lib8to11.py
python3 -B round4/verify/audit_rigidity4.py
```
