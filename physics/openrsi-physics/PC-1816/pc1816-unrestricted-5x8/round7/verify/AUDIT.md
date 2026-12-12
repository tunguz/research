# PC-1816 · Round 7 Independent Skeptic Audit (`round7/verify/AUDIT.md`)

**Historical prefix receipts.** The original replay hashes below identify the round as recorded. After the round 12 amendments, the `RESULTS.md` prefix is `[:40683]` = `a427633d0e47d20755f091c245d20252819b084f6dec76691c246993b4641d65`. [Amendment record](../../round12/amendments.json)

**Overall verdict:** **PASS** across all **four** Round 7 tracks (`real2` / `proj13`, `hybrids` / `lib8to11`, `fourier7` / `rigidity4`, `t5_step6` / `rigidity_c2`), after resolving one minor dual-matrix wording inaccuracy in `round7/hybrids/REPORT.md:18, 43` (`#71` → `#72`, zero code or certificate rebuilds). **The global PC-1816 minimum question product remains OPEN** (current record: Cabello's `5 × 9 = 45`, `literature`; real `5 × 11 = 55` in `followup/`; zero `< 45` games found). All protected paths (`followup/`, `nonmax/results/cegar_*.json`, `round3/`, `round4/`, `round5/`, `round6/`, `RESULTS.md`, `HANDOFF.md`) are untouched and verified by SHA-256.

**Round 7 headline exact milestones (independently verified with zero floating-point proof steps):**
1. **`round7/real2/` (`proj13`) — Complete `80 / 80` (`100%`) `real2` All-State Closure (`exact`):** Closes the final `22` indexed `O(3, ℤ)` benchmark orbits (`375` direct configs; `22` `tree` proofs, `39,726` nodes, `15` `G`-splits, `max_g_depth = 2`, `2,089,731 B = 1.99 MiB`). Strictly disjoint union `R4 13 (138) + R6 45 (840) + R7 22 (375) = 80 / 80` (`1,353` direct configs, `15 / 15` tags `100%`), valid over **all** complex two-qutrit states and **all** arbitrary finite complex opposing POVMs via exact real-part projection `R_{y,b} = (F_{y,b} + F_{y,b}^T)/2 = Re(F_{y,b})`.
2. **`round7/hybrids/` (`lib8to11`) — Complete `279 / 279` (`100%`) `E57 + Titov-12` Hybrid All-State Closure (`exact`):** Closes the final `4` `Stab(Titov-12)` orbits (`114` direct configs; `4` `tree` proofs, `8,138` nodes, `1` root `G`-split with both sides active: `231 +L` + `3,289 -L` = `3,520`, `1,236,331 B = 1.18 MiB`). Strictly disjoint union `R5 132 (6,478) + R6 143 (6,205) + R7 4 (114) = 279 / 279` (`12,797` direct configs, `20 / 20` families `100%`). Downward mixed `min ≥ 5` (`m = 9..11`): `56,659` (`+2,220` vs Round 6's `54,439`: `+1,680` `m=9`, `+480` `m=10`, `+60` `m=11`), strictly separated from pure-E57 (`1`) and pure-Titov (`286`).
3. **`round7/fourier7/` (`rigidity4`) — Zero-Gap Two-Sided Exact All-State Optimum `min = f_cov = 7` for `F7` (`exact`):** Upgrades Round 2's partial local-ball proof (`‖3ρ_A − I‖_F ≤ 1/5`) for `mubF6_s6:000|001|002|003|004|005` (`{I₃, diag(1, 1, ζᵇ) F : b = 0..5}`, `E57` subset `[0, 16, 17, 18, 19, 20, 21]`) to a single all-state certificate (`116,639 B = 0.1112 MiB`, `459` single-word cuts, `898` strict `3×3` PD cone separators, `25,613` `G₇₂`-orbital proof-tree nodes) with **zero boundary gap** over all `G ⪰ 0, Tr G = 1` (including rank-1/2 marginals), proving `f_cov(G) ≥ 14,616 / 2,088 = 7` (`6 × 2,088 = 12,528 < 14,616`). Paired with an explicit exact `7`-setting transposed-POVM witness at `|Φ₃⟩` covering `2,187 / 2,187` words (`0` uncovered, sharp complementary slackness) and zero-trig exact `W(F7)` bounds `G₃₃ ∈ [1/3, 2/5]`, `G₁₁, G₂₂ ∈ [1/4, 4/11]`, `λ_min(G) ≥ 1/18`.
4. **`round7/t5_step6/` (`rigidity_c2`) — `T5` Step 6 Strict Boundary (`<` vs `≤`) Settled + Complete `RESULTS.md` §1 Exact Suite (`exact`):** Settles strict `<` in `s₁(2s₁ + s₃) < k(s₁ − s₂ + s₃)(s₁ + s₂ + s₃)` unconditionally across all regimes (`Δ > 0`, `Δ = 0 & s₃ > 0`, `Δ = 0 & s₃ = 0`; `T1`–`T6`; pure and mixed states on `ℂ³ × ℂᵈ` directly via steered-operator frames `u = G_A^{1/4} α, v = (G_A^+)^{1/4} r` for both `k = |X|` and `k = |Y|`), repairs `6` minor gaps in Round 2's notes, gives self-contained pure-`ℤ/ℚ/ℚ[vars]` proofs of `1×B`, `2×B`, condition `(i)` (`s₁ < s₂ + s₃`, constructive Vandermonde tie-break + BMT), condition `(ii)`, `3×B` arbitrary-POVM impossibility (`≥ 2/9` SOS), and `README` §2.3 shared-ray necessity. Bonus exact upgrades: closed-form `inf g₃ = 2 / (16k² − 16k + 7)`, two-way non-containment of Round 6 `Thm C2` vs `T5(4)` (incl. `W1 = diag(16/33, 16/33, 1/33)` ruled out specifically by Step 6 strictness!), `Thm C2` `min(s₃/s₁) > 0.246040201`, and **sharpened universal `4×B` bounds** (`Thm C2 ∩ T5(4)`): **`λ₃(G) > 29631661/10⁹ = 0.029631661`** (`+1.1905×10⁻⁵`) and **`Tr(G²) < 117923011/250000000 = 0.471692044`** (`−4.195×10⁻⁶`).

**Environment:** Every claimed `exact` verifier and all four zero-shared-import independent audit scripts ran inside the sandbox on stock system `python3 -B` (`Python 3.9.6`, standard library only, assertions enabled, no `-O`, concurrency `≤ 2`). All **`448 / 448` SHA-256** manifest entries verified `OK` (`414 / 414` frozen prior + `34 / 34` Round 7). Total negative controls rejected: **`219 / 219` built-in** + **`101 / 101` independent hostile CLI controls** = **`320 / 320`**.

---

## 1. Summary Matrix

| Track | Owner / Board Refs | Status | Author Exact Replay (`verify_all.sh`) | Independent Audit Script (zero shared imports) | SHA-256 | Built-in / Extra CLI Neg Ctrls | Defects Found |
|---|---|---|---|---|---|---|---|
| `round7/real2/` | `proj13` (`#62`, `#66`, `#70`) | **PASS** | `~3.1 s` (cap `≤ 120 s`) | [`audit_real2.py`](audit_real2.py) (`12.85 s`) | `11/11 OK` | `66/66` (`49+17`) + `26/26` (`13×2`) | `0` |
| `round7/hybrids/` | `lib8to11` (`#61`, `#67`, `#71`, `#72`) | **PASS** (after `#72`) | `10.53 s` (`10.07 s` pre-`#72`; cap `≤ 120 s`) | [`audit_hybrids.py`](audit_hybrids.py) (`87.11 s`) | `12/12 OK` | `93/93` + `32/32` (`16×2`) | **`1` prose wording resolved** |
| `round7/fourier7/` | `rigidity4` (`#63`, `#69`, `#73`) | **PASS** | `1.53 s` (cap `≤ 120 s`) | [`audit_fourier7.py`](audit_fourier7.py) (`14.52 s`) | `7/7 OK` | `30/30` + `34/34` (`17×2`) | `0` (2 minor notes) |
| `round7/t5_step6/` | `rigidity_c2` (`#64`, `#68`) | **PASS** | `0.027 s` (cap `≤ 120 s`) | [`audit_t5_step6.py`](audit_t5_step6.py) (`1.16 s`) | `4/4 OK` | `30/30` + `9/9` | `0` (2 minor notes) |
| **Total (4 tracks)** | — | **ALL PASS** | **`~15.19 s`** | **`115.64 s`** (combined `~130.83 s`) | **`34/34 OK`** (`+414` prior) | **`219/219` + `101/101`** | **`1` resolved, `0` open** |

---

## 2. Disk & Replay Budget Compliance

| Track | Cert Bytes (exact) | Cert MiB | Shard / Track Cap | `du -sh` | Author Replay | Track Time Cap |
|---|---:|---:|---:|---:|---:|---:|
| `round7/real2/` | `2,089,731 B` (`real2_r7_s01.json.gz`) | `1.99 MiB` | `≤ 10` / `≤ 100 MiB` | `2.2M` | `~3.1 s` | `≤ 120 s` |
| `round7/hybrids/` | `1,236,331 B` (`hybrid_e57_titov_r7_s01.json.gz`) | `1.18 MiB` | `≤ 10` / `≤ 100 MiB` | `1.4M` | `10.53 s` | `≤ 120 s` |
| `round7/fourier7/` | `116,639 B` (`cert_fourier7_allstate.json.gz`) | `0.11 MiB` | `≤ 10` / `≤ 100 MiB` | `268K` | `1.53 s` | `≤ 120 s` |
| `round7/t5_step6/` | — (analytic `ℤ/ℚ/ℚ[vars]` proof suite) | — | — | `144K` | `0.027 s` | `≤ 120 s` |
| `round7/verify/` | — (`4` audit scripts + `AUDIT.md`) | — | — | `148K` *(pre-`AUDIT.md`)* | `115.64 s` | — |
| **Total `round7/`** | **`3,442,701 B`** | **`3.28 MiB`** | **every shard `≤ 2.0 MiB`** | **`4.2M`** | **`~15.19 s`** (`~130.83 s` w/ audits) | **well under all caps** |

Zero `__pycache__`, `.pyc`, `.pyo`, `.so`, `.dylib`, `.tmp`, or Mach-O binaries exist anywhere under `round7/`. Every trusted standalone verifier is AST-verified stdlib-only, has clean Round 7 headers (zero stale Round 4/5/6 headers), rejects duplicate JSON keys and `NaN`/`Infinity`/`-Infinity`, enforces strict `type(x) is int`, and rejects both `python3 -O` and `PYTHONOPTIMIZE=1`.

---

## 3. Per-Track Audits & Verified Claim Labels

### 3.1 `round7/real2/` (`proj13`) — **PASS** (`#66`, `#70`)

- **Verified claim labels:**
  - **`exact` (all pure/mixed two-qutrit states incl. rank-deficient marginals, all arbitrary finite complex opposing POVMs, explicit `K == 44 // m`):**
    - `+22` indexed `O(3, ℤ)` benchmark orbits (`375` direct configs; all `22` `tree` proofs, `K = 4 == 44 // m`, `m ∈ {10, 11}`, proving `min ≥ 5`): `39,726` total tree nodes, `15` tautological Hermitian halfspace `G`-splits (`max_g_depth = 2`, across `11` orbits; `0` on all `11` trivial-stabilizer orbits), `666` words, `3,010` cuts, `5,339` prunes (`0` unreferenced).
    - Strict pairwise disjoint union: `R4 = 13 (138)` + `R6 = 45 (840)` + `R7 = 22 (375)` = **`80 / 80` (`1,353` direct configs, `15 / 15` tags `100%`)**, keeping non-indexed R4 `cert_rev_real5x11.json` separate. (All `13` indexed R4 `cert_*real*.json` are `tree` proofs; `cert_real9_k5.json` proves stronger `K = 5`.)
    - Downward monotonicity across full `C(26, m)` (`A ⊆ B ⇒ W(A) ⊆ W(B)` and `min(A) ≥ min(B)`, verified from first principles): `8/12` lower-`m` benchmark orbits also implied by `m = 11` certs; strict separation of `empty_W` vs live-only (`m=7: 3,649/0`, `m=8: 2,097/6`, `m=9: 800/16,435`, `m=10: 190/5,846`, `m=11: 24/1,243`).
    - Exact real-part projection soundness: for real Alice rays `a ∈ ℝ³`, `aᵀ F_{y,b} a = 0 ⇔ aᵀ R_{y,b} a = 0` where `R_{y,b} = (F_{y,b} + F_{y,b}ᵀ)/2 = Re(F_{y,b})` is real symmetric PSD (`∑_b R_{y,b} = Re(G) ⪰ 0, Tr Re(G) = 1`). Involution cloning in untrusted `sweep_real2_r7.py` adds zero verifier trust surface.
  - **`numerical`:** Pre-cert probe `results/nonmax_probe_real2_r7.json` (`22` orbits, `0` `w_empty_num`, `330` verified `G`, `314` non-max, `327` tested, `323` refuted, `4` unrefuted, `3` alarms, `87.02 s`; `ck_m10_rot4_6` had only `I₃/3` verified in `W`, giving `max‖3G−I‖_F = 0.0000` — all superseded by unconditional `exact` proofs).
  - **`literature`:** Global PC-1816 minimum remains open at `5×9 = 45`.
- **Author replay (`bash round7/real2/verify_all.sh`, `~3.1 s`):** `11/11` SHA-256 OK, `3/3` `-O`/`PYTHONOPTIMIZE=1` rejected, `verify_real2_z_r7.py` (`1.21 s`, `49/49` neg ctrls), `independent_verify_real2_bareiss_r7.py` (`1.38 s`, `17/17` neg ctrls), `reconcile_real2_r7.py` (`0.37 s`).
- **Independent audit ([`audit_real2.py`](audit_real2.py), `12.85 s`, zero shared imports):**
  - `11/11` R7 + `414/414` frozen prior SHA-256 OK; clean tree; AST stdlib-only & clean Round-7 headers & `-O`/`PYTHONOPTIMIZE=1` rejected; shard `2,089,731 B` (`1.99 MiB`).
  - Full independent replay of all `22` R7 + `45` R6 = `67` orbits with a **4th PD method** (reverse-ordered `(2,1,0)` `3×3` exact `Fraction` `LDLᵀ`, middle-first plane axis `(e₁, e₂, e₀)`): `4,215` base + `17,042` `G`-leaf `M` matrices strictly PD; all `15/15` `G`-splits nonzero with exact `-L` right branch and **both** `+L` & `-L` active.
  - `500/500` random complex rank-1/2 real-part projection fuzz checks OK; exact disjoint union `13+45+22 = 80/80` & `C(26, m)` downward closure OK; cross-round R6+R7 CLI replay (`67` orbs, `1,215` cfgs) OK; **`13×2 = 26` extra hostile CLI controls** (targeting a real depth-2 `G`-split cert + raw dup key/`NaN`/`Inf`) rejected on both verifiers; full row-by-row JSON/`p1` (`21/22`)+`p2` (`1/1`) reconciliation exact.
- **Defects:** `0`.

### 3.2 `round7/hybrids/` (`lib8to11`) — **PASS** (`#67`, `#71`, `#72`)

- **Verified claim labels:**
  - **`exact` (all pure/mixed two-qutrit states incl. rank-deficient marginals, all arbitrary finite complex opposing POVMs, explicit `K == 44 // m`):**
    - `+4` final `Stab(Titov-12)` (`|H| = 108` in `G432`) orbits (`114` direct configs), all sharing `bases = [0, 10, 13, 18, 21]`: `cab5_plus_2T [6,9]` (`sz=27, m=7, K=6, 909n, nG=0`), `cab5_plus_5T [0,1,2,6,9]` (`sz=27, m=10, K=4, 1,627n, nG=0`), `cab5_plus_6T [0,1,2,6,7,8]` (`sz=6, m=11, K=4, 820n, nG=0`), `cab5_plus_6T [0,1,2,6,7,9]` (`sz=54, m=11, K=4, 4,782n, nG=1, max_gd=1`). Totals: `8,138` nodes (`1,935 B / 142 F / 6,060 P / 1 G`), `0` empty-mask `P`, `861` cuts, `2,880` prunes (`0` unreferenced), `2,880` globally distinct dual `M` matrices (`4,586` verifier PD evaluations = `1,066` cached base + `3,520` uncached `G`-split leaf checks), `max_entry_bits = 15`.
    - Exact root `G`-split `L = [3, 3, -12, -5, -1, -10, -3, -17, 0]` on `cab5_plus_6T [0,1,2,6,7,9]` with exact `-L` right branch and both sides actively referenced (`231 +L` + `3,289 -L` = `3,520 = nP_gp = nP`). Exact Voronoi `F` vectors and unitary/antiunitary `G432` conjugation verified (zero ambiguous `F*`).
    - Strict pairwise disjoint union: `R5 = 132 (6,478)` + `R6 = 143 (6,205)` + `R7 = 4 (114)` = **`279 / 279` (`12,797 / 12,797`, `20 / 20` families `100%`)**, exact match to frozen Round 6 `hybrid_e57_titov_r6_p2.jsonl`'s `4` unresolved targets.
    - Downward monotonicity (strictly separated): mixed `min ≥ 5` (`m = 9..11`) = **`56,659`** (`m=9: 39,195 [+1,680]`, `m=10: 14,443 [+480]`, `m=11: 3,021 [+60]`, total `+2,220` vs `54,439`); pure-E57 = `1`; pure-Titov = `286`; mixed `empty_W` = `{7: 22,512, 8: 17,886, 9: 10,881, 10: 4,800, 11: 1,269}`; mixed direct+`empty_W`: `m=7` (`min ≥ 7`) `22,930`, `m=8` (`min ≥ 6`) `18,849`.
  - **`numerical`:** `results/nonmax_probes_4_r7.json` (`52/52` verified states, `48` non-max, exact complete `MC`, `0` alarms, `89.619 s`).
  - **`negative search` / engineering:** Explanation of why Round 6 `p2` timed out (`REPORT.md:42`).
  - **`literature`:** Global PC-1816 minimum remains open at `5×9 = 45`.
- **Author replay (`bash round7/hybrids/verify_all.sh`, `10.53 s` post-`#72`, `10.07 s` initial):** `12/12` SHA-256 OK, `3/3` `-O`/`PYTHONOPTIMIZE=1` rejected, `verify_hybrids_zsqrt3_r7.py` (`93/93` neg ctrls incl. depth-1 & depth-2 `G`-splits), `independent_verify_hybrids_zw_r7.py`, `reconcile_hybrids_r7.py`.
- **Independent audit ([`audit_hybrids.py`](audit_hybrids.py), `87.11 s`, zero shared imports):**
  - `12/12` R7 + `414/414` frozen prior SHA-256 OK; clean tree; AST stdlib-only & clean Round-7 headers & zero `F*` & `-O`/`PYTHONOPTIMIZE=1` rejected; shard `1,236,331 B` (`1.18 MiB`).
  - **3rd independent PD method (`6×6` real symmetric exact integer Bareiss on `[[A, -3B], [3B, 3A]]` with zero-remainder check):** verified **all `6,060` leaf `M` matrices** (`2,880` unique `M` tuples, `max_bits = 15`), middle-first plane bases, exact `ℚ(√-3)` `I₃` completeness for `22` bases & `12` Titov POVMs, `Stab(Titov-12)` closure/inverses, explicit `3×3` Voronoi `(2U)† F (2U)`, Kuhn augmenting-path bipartite matching.
  - Exact disjoint union `279/279` (`12,797`) + downward monotonicity deltas (`+1,680/+480/+60` vs `54,439`) verified.
  - Positive depth-2 `G`-split control OK + **`16×2 = 32` extra hostile CLI controls** (flip/swap/perturb/zero/bool root `L`, drop `gp`, neg `gc`, dup `gi`, depth-2 sibling scope leak, `K=5`, bad `orbit_size`, unreferenced prune, bad Voronoi `H`, raw dup key/`NaN`/`Inf`) rejected on both verifiers.
  - Row-by-row JSON reconciliation (`reconciliation_hybrids_r7.json`, `52`-state probes, `p1` `1/4` + `p2` `6/6` arms incl. `p2:deep` `nG=0` nodes `[1029, 3051, 7580]`).
- **Defect found & resolved (`#71` → `#72`, zero soundness impact):**
  - `REPORT.md:18, 43` initially called `4,586` `"unique dual matrices M checked"`. Exact count is **`2,880`** globally distinct `M` matrices (`1,066` base + `1,814` unique `(pid, gp)` pairs), whereas `4,586 = 1,066 + 3,520` is the count of verifier PD evaluations (`1,066` cached base + `3,520` uncached `G`-split leaves). Fixed in `#72` (`REPORT.md` SHA-256 updated to `51d1606f...`; all other `11/12` manifest hashes byte-for-byte unchanged); `shasum -a 256 -c SHA256SUMS` and `bash verify_all.sh` (`10.53 s`) re-verified `OK`.

### 3.3 `round7/fourier7/` (`rigidity4`) — **PASS** (`#69`, `#73`)

- **Verified claim labels:**
  - **`exact` (two-sided, zero boundary gap over ALL pure/mixed states `ρ ⪰ 0, Tr ρ = 1` on `ℂ³_A ⊗ ℋ_B` incl. rank-1/2 marginals `G = Tr_B(ρ)`, ALL arbitrary finite complex Bob POVMs):**
    - Exact configuration `F7 = mubF6_s6:000|001|002|003|004|005` (`{I₃, diag(1, 1, ζᵇ) F : b = 0..5}`), matching `round2/README.md` §1, `RESULTS.md` L62 & L141, and `E57` subset `[0, 16, 17, 18, 19, 20, 21]`. `21` distinct rays, `90` special lines (`75` inc-2, `12` inc-4, `3` inc-7; double-count `= 210 = C(21, 2)`) + `21` planes = `111` complete generators; `|G₇₂| = 72` (`36U + 36A`, unitary & antiunitary equivariance verified).
    - **Sharp fractional lower bound `f_cov(G) ≥ 7` (`min ≥ 7`):** `4`-orbit `G₇₂`-invariant weights `(93, 124, 29, 38) / 2,088` = `(31/696, 31/522, 1/72, 19/1044)` on `216` words (orbit sizes `72, 36, 72, 36`; total `14,616 = 7 × 2,088`). `459 / 459` exact `ℤ[√-3]` single-word cuts (`28` unique words, `≤ 21` bits) + `898 / 898` maximal `G₇₂`-orbit cone separators (`68` with planes, `≤ 40`/`≤ 27` bits; strict `3×3` PD `-(H + ∑ wt_i C_i) ≻ 0` excluding all nonzero `G ⪰ 0`, ranks `1, 2, 3` with zero gap!) + `25,613`-node orbital proof tree (`W=11,548, C=51, F=2,416, B=11,598`, `max_d = 65`, `max_w = 2,088/2,088`). Zero shell/boundary gap (`6 × 2,088 = 12,528 < 14,616`).
    - **Sharp `7`-setting upper-bound witness at `|Φ₃⟩` (`G = I₃/3`):** explicit transposed Bob POVMs `F_{y,b} = (wt_b/den_y) |v_b*⟩⟨v_b*|`: 1 four-outcome trine+`e₂` (`1,080` words) + 6 three-outcome special-line ONBs (`722` words each); exact completeness, **`2,187 / 2,187` covered (`0` uncovered)**, every POVM weight `= 2,088`, all `216` support words covered with multiplicity `1`, overall multiplicity histogram `{1: 228, 2: 960, 3: 750, 4: 240, 6: 9}` (`∑ = 2,187`, weighted `∑ = 5,412`).
    - **Exact `W(F7)` geometry (`REPORT.md` §4 zero-trig proof checked line-by-line):** `6` `F2-2` traceless facets ⇒ `G₃₃ − G₁₁, G₃₃ − G₂₂ ≥ |G₁₂| ⇒ G₃₃ ≥ 1/3`; `12` `H_top` facets ⇒ `4G₁₁ − 3G₃₃ ≥ 6|G₂₃|`, `4G₂₂ − 3G₃₃ ≥ 6|G₁₃| ⇒ G₃₃ ≤ 2/5` (equality forces `G₁₁ = G₂₂ = 3/10, G₁₃ = G₂₃ = 0`), `G₁₁, G₂₂ ∈ [1/4, 4/11]`, Gershgorin `λ_min(G) ≥ 1/18`.
  - **`numerical`:** Overlap check vs `attack/povm/families/data/cfg_queue1.json` (`max |1 − |⟨u|v⟩|| = 2.220446049250313×10⁻¹⁶`) and Round 2 `F1-3` reference for non-maximal `W`-membership (cut evaluations themselves are `exact`).
- **Author replay (`bash round7/fourier7/verify_all.sh`, `1.53 s`):** `7/7` SHA-256 OK, `2/2` `-O`/`PYTHONOPTIMIZE=1` rejected, `verify_fourier7_allstate.py` (`0.43 s`, `30/30` neg ctrls), `independent_verify_fourier7_zw.py` (`0.82 s`, `ℚ(ω)` `2×2` + fwd & rev `3×3` `LDL†` w/ reconstruction).
- **Independent audit ([`audit_fourier7.py`](audit_fourier7.py), `14.52 s`, zero shared imports):**
  - `7/7` R7 + `414/414` frozen prior SHA-256 OK; clean tree; AST stdlib-only & clean Round-7 headers & `-O`/`PYTHONOPTIMIZE=1` rejected; cert `116,639 B` (`0.1112 MiB`, SHA-256 `500b204b...`).
  - Exact `E57` index match `[0, 16, 17, 18, 19, 20, 21]`, `cfg_queue1.json` overlap err `2.220×10⁻¹⁶`, `90` lines (`{2:75, 4:12, 7:3}`, double-count `210`), full `72×72` `G₇₂` closure/inverses/identity/equivariance.
  - **3rd independent PD method (`6×6` int Bareiss on `[[A, -3B], [3B, 3A]]`):** all `898/898` separators strictly PD; all `459/459` word cuts + `68` plane-bearing separators verified using independent reverse-pivot plane bases; full `25,613`-node orbital tree replay checking **`1,018` nontrivial setwise `H`-invariance checks** of `K` and `X` plus exact orbit-stabilizer.
  - Explicit transposed-POVM `7`-setting witness verified via Born matrix `<ψ|Fᵀ|ψ>` (`2,187/2,187`, hist exact); `6` `F2-2` + `12` `H_top` facets verified + `500` random PSD states (`200/200` rank-`≤ 2` excluded, `18` feasible rank-3 all obey bounds); **`17×2 = 34` full-cert hostile CLI controls** (incl. pure plane-only sep `[[90], ...]`, tree `W`/swap tampers, raw dup key/float/`NaN`/`Inf`) rejected on both verifiers; `fourier7_summary_r7.json` exact.
- **Minor cosmetic notes (zero soundness defects):**
  1. In `verify_fourier7_allstate.py`, `NC4–NC22` use `mini_with_sep` with `"tree": ["W"]` (though steps 1–2 run before step 3), and `NC19` (`h_cone` plane tamper on `plane_sid`) triggers line negativity first because lines precede planes in sorted `glist`. Both are independently exercised on the full valid cert (including a pure plane-only separator `[[90], ...]`) in `audit_fourier7.py`.
  2. `REPORT.md:32` uses `^*` for both conjugate-transpose (`U^*`, `(PD)^*`) and entrywise conjugation (`G^*`), immediately disambiguated inline by `= (PD) G^T (PD)^*`.

### 3.4 `round7/t5_step6/` (`rigidity_c2`) — **PASS** (`#68`)

- **Adversarial prose & logic audit (every step of `REPORT.md` §§2–6 verified from first principles):**
  - **Pure/mixed reduction & steered frames (§3):** Direct construction `u_{x,a,m} = G_A^{1/4}|α⟩`, `v_{y,b,r} = (G_A^+)^{1/4}|r⟩` (`ker G_A ⊆ ker R_{y,b}`) holds for all **complex** pure/mixed states on `ℂ³ × ℂᵈ` (incl. rank-deficient `G_A`, asymmetric `eig(ρ_A) ≠ eig(ρ_B)`, and partial question support `Q ⊆ X × Y`), without needing convexity of `T5`, giving `k = |X|` AND `k = |Y|` on `s(A) = √(eig ρ_A)`. Self-contained `1×B` & `2×B` impossibility in every finite `ℂᵈ` (`Tr(G²) ≥ 1/d > 0`, handling rank-deficient `G_A` via `G_A^+` + `P_{ker G_A}`) checked cleanly.
  - **Condition `(i)` strict `s₁ < s₂ + s₃` (§4.1):** Exact two-vector lemma, strict excess, and constructive Vandermonde moment-curve tie-break `g(t) = (1, t, t², t³)` (`t ∈ {0..3N}`) at `s₁ = s₂ + s₃` (yielding `s₃ > 0` / self-contained BMT, `g₁ < 2/3`, `g₁ < 4g₂`, Heron equivalence `Tr(G²) < 1/2`) are airtight.
  - **`T5` Steps 1–6 & strict boundary `<` vs `≤` (§4.2):** Direct `B \ Z` bathtub subtraction (with explicit `κ > 0, b ≤ 1, A > 0` side conditions, handling `b > 1` strict excess and `κ = 0` separately), **3-point zone-axis uniqueness** (verified all 3 boundary cases of `int(Z_j)` on `S²`, `L < 2 ⇒ WLOG -1 < b₁ < 1`), split-sign `κ_i ≥ 1 + β_i h_{iz}`, `p_i = 0 < q_i` deficit, and **every single Step 6 case** (`Δ = 0 & s₃ = 0`; `Δ > 0` south-cap/zone overlap + single-frame `+z` cutoff remark carefully tested for `k ≥ 2` vs `k < 2` [e.g. `s = (3, 2, 1)` has `s₂² = s₃(s₁+s₃)` but `bound = 4/7 > 1/2`]; `Δ = 0 & s₃ > 0` open spherical cap `U` of area `π/(2k+1)² > 0` for `T4/T5`, `H`-escape for `T2/T6` & `T1` (`m ≥ 2`), and open-wedge/pigeonhole for `T3` (`m ≥ 3` vs explicit `m = 2` hemisphere counterexample)) are **100% airtight**. All `6` Round 2 gaps genuinely identified and cleanly repaired.
  - **Exact infima (§4.3):** Concave quadratic `(Δ + y)(2 − Δ + y) = (y + 1)² − (Δ − 1)²` (`Δ < y ≤ 1 ⇒ Δ < 1`, strictly increasing) yields `s₃/s₁ > 2/(4k − 1)`; 1-line factorization `Q_k(y) = ((4k−1)y−2)(k(4k−3)y+2(k−1)) > 0` yields **`inf g₃ = 2/(16k² − 16k + 7)`** for all `k ≥ 2` (`2/199, 2/327, 2/487, 2/679` for `k = 4..7`).
  - **`3×B` arbitrary-POVM impossibility & `README` §2.3 (§5):** Zero-probability outcomes dropped (`p_{x,m} > 0`), rank-deficient `G_A` handled via `(G_A^+)^{1/2} R_{y,b} (G_A^+)^{1/2} + (1/|B_y|) P_{ker G_A}`, `5→3` merge tie-break, `ℚ[s]` CFS SOS, `E[r₀₁r₀₂r₁₂] ≥ Tr(G³)`, and `3 Tr G² + 2 Tr G³ − 1 ≥ 2/9` SOS (`ℂ⁴` `-1/8` control) are airtight. All `512` `3×3` binary patterns yield `{0, 1, 4, 6}` and every pattern with `≥ 2` zeros forces a row/col with `2` zeros (shared ray).
  - **`Thm C2` vs `T5(4)` & sharpened `4×B` bounds (§6):** Joint strict monotonicity of `T5(l₃, d)` in `(l₃, d)` verified (`d/dl₃ [l₃(q+d)] = (1 − 2l₃ + 2d)/2 ≥ 1/3 > 0` on `0 < l₃ ≤ 1/3, d ≥ 0`), `F_{C2}(l₃, d)` monotonicities verified, `F_{C2}(t₂, y₃)` polynomial derivative `dF/dt₂ = 9t₂ + 1 − 6y₃ > 0` & `h(y₃) ≥ 0 > h(y_{3,lo})` on `[−R/√6, 0]` verified, and `g(u, r)` Bernstein + strict-convexity tangent proof verified.
  - **Verified claim labels:** `exact` on Secs 1–6 & 8; `numerical` (non-load-bearing) on Sec 7 fuzz. Parity with `RESULTS.md` §1 and `round2/README.md` §7 confirmed.
- **Author replay (`bash round7/t5_step6/verify_all.sh`, `0.027 s`):** `4/4` SHA-256 OK, `-O` & `PYTHONOPTIMIZE=1` rejected, `30/30` neg ctrls, archived receipt match, hygiene OK.
- **Independent audit ([`audit_t5_step6.py`](audit_t5_step6.py), `1.16 s`, zero shared imports):**
  - `4/4` R7 + `414/414` frozen prior SHA-256 OK; clean tree; AST stdlib-only & `-O`/`PYTHONOPTIMIZE=1` rejected.
  - All `14` load-bearing polynomial identities verified independently over `ℚ` via complete Combinatorial Nullstellensatz grids (zero shared `QPoly` code).
  - **`300` random COMPLEX mixed-state steered-frame trials** (`ℂ³×ℂ³` & `ℂ³×ℂ⁴`, ranks `1, 2, 3`, non-projective complex POVMs): `max_err = 2.50×10⁻¹⁵`.
  - Adversarial Step 6 checks (`κ = 0` frame full matrix check, `900` random spherical-cap overlap pairs, `Δ > 0` `k ≥ 2` check, `512` unitary patterns with forced shared-ray assertion for `≥ 2` zeros, `m = 4..7` unshared bounds).
  - Independent exact `ℚ` verification of `W1/W2/W3`, `Thm C2` `min(s₃/s₁)` (independent symbolic `u`-expansion + Bernstein reconstruction + convexity tangent), sharpened `C2 ∩ T5(4)` brackets (`λ₃ > 29631661/10⁹`, `Tr G² < 117923011/250000000`), and `5,000` random simplex states (`3,549` feasible, `0` violations).
  - **`9/9` hostile CLI `--receipt` controls** rejected (raw dup key, `NaN`, `Infinity`, `-Infinity`, bad schema, extra key, missing key, bad fraction value, `bool` for `int`). Row-by-row JSON & `k = 2..8` table reconciliation OK.
- **Minor cosmetic notes (zero soundness defects):**
  1. `verify_universal_section1.py:1624` docstring reads `"Run 28 adversarial negative controls"` while actually executing `30/30` (lines 36 & 1619 say `>= 28`).
  2. `REPORT.md:58` writes `G^{1/2}|α^*⟩ = 0` (matching the real-diagonal Schmidt-basis convention `G_B = G_Aᵀ`), while L59–60 give the explicit basis-consistent steered-frame equations `u = G_A^{1/4}|α⟩, v = (G_A^+)^{1/4}|r⟩` verified over arbitrary complex states in `audit_t5_step6.py`.

---

## 4. Protected-Path Integrity & Cross-Round Status

Verified across all four independent audit scripts (`RESULTS.md` pinned by its exact `40,683`-byte Round 6 prefix SHA-256 so an append-only `## 9. Round 7 update` preserves compatibility):
- `followup/SHA256SUMS`: `12 / 12 OK`
- `round3/SHA256SUMS`: `8 / 8 OK`
- `round4/{proj13,lib8to11,rigidity4}/SHA256SUMS`: `111 + 37 + 13 = 161 / 161 OK`
- `round5/{proj13,lib8to11,rigidity4}/SHA256SUMS`: `49 + 46 + 16 = 111 / 111 OK`
- `round6/{proj13,lib8to11,rigidity4,rigidity_c2}/SHA256SUMS`: `51 + 35 + 17 + 19 = 122 / 122 OK`
- `round7/{real2,hybrids,fourier7,t5_step6}/SHA256SUMS`: `11 + 12 + 7 + 4 = 34 / 34 OK`
- **Total checksummed files:** **`448 / 448 OK`** (`414` frozen prior + `34` Round 7).
- `RESULTS.md`: `40,683 B` (untouched), SHA-256 `400bfb2e2a9cf202c80ae5ad34ad804e72a06c4799da42113102c067f12e11f3`.
- `HANDOFF.md`: `27,349 B` (untouched), SHA-256 `bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7`.
- `nonmax/results/cegar_B8_state.json`: `ba5c1bd4...` (`OK`), `cegar_P4B11_state.json`: `4cef8b12...` (`OK`).

---

## 5. Remaining Open Items (Unchanged)

1. **Global PC-1816 minimum (`literature`):** Still **OPEN** at `5 × 9 = 45` (Cabello); global shapes `5×8`, `6×7`, `4×10`, `4×11`, `6×6`, `5×7` remain open over unrestricted states and arbitrary finite complex POVMs.
2. **Still-partial exact library sweeps (from prior rounds):** `E57 m=8` (`346/1,089` orbits remain `numerical`), `E57 m=9..11` unrelated tails beyond R6 coverage, `77` `E57 m=7` non-max orbits, `23` `Z6c` classes, `23` Fourier phase-copy orbits, `68` Round 2 §5.1 library configs, and `5` other numerical `W = {I₃/3}` configs (now that `F7` is 100% closed!).
3. **Unconditional projective `R = 18` (`D = 2`):** Only `D = 2` remains open at `R = 18` from Round 6 `proj13`.
4. **Global Hesse 4-basis uniqueness conjecture:** Local isolation + full 6D MUB-triple completion `Thm C6-U3` are exact, while arbitrary non-MUB quadruples over all `U(3)⁴` remain open (now with narrowed `4×B` `λ₃ ∈ (0.029631661, 0.261204)` Thm S2 window).
5. **Round 7 integration (awaiting coordinator assignment):** Top-level `round7/verify_all.sh`, `round7/README.md`, and append-only `## 9. Round 7 update` to `RESULTS.md`.
