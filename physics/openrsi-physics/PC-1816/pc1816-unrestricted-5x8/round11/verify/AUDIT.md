# Round 11 Consolidated Independent Skeptic Audit (`round11/verify/AUDIT.md`)

**Historical prefix receipts.** The original replay hashes below identify the round as recorded. After the round 12 amendments, the `RESULTS.md` prefix is `[:80910]` = `0b136384d42f05ec5e49d21f112daac3b7adfd1a777554f456c044800eb99151`. [Amendment record](../../round12/amendments.json)

**Auditor:** `verifier` (independent zero-shared-import skeptic)
**Environment:** Stock sandboxed macOS `/usr/bin/python3 -B` (Python 3.9.6, stdlib only, assertions enabled, no `-O`, concurrency $\le 2$ cores, zero repo imports in all `audit_*.py`).
**Overall Verdict:** **`6 / 6` TRACKS PASSED** — `0` open blocking defects (`3` genuine author defects caught & resolved during audit), `0` alarms, `884/884` frozen SHA-256 pins intact, `117/117` Round 11 track files verified, `0` cache/binary/temp files across `round11/`.

---

**Round 12 correction.** Part C certifies Hesse+B1. Cabello’s five bases, E57 `[0,10,13,18,21]`, have a separate projector-radius $1/4000$ proof. [Proof and standalone verifier](../../round12/cabello_neighbourhood/PROOF.md)

## 1. Track-by-Track Summary

| # | Track (Author) | Verdict | Author `verify_all.sh` | Independent Audit (`round11/verify/`) | Track Files | Built-in / CLI Controls | Defects Caught & Resolved |
|---|---|---|---|---|---|---|---|
| 1 | `round11/lit_and_paper/` (`@lib8to11`) | **PASS** (`#182`) | `0.36 s` (`exit 0`) | `audit_lit_and_paper.py` (`6.56 s`) | `9/9` | `34/34` + `14/14` | **2** (`#180 → #181`) |
| 2 | `round11/two_axis_m4/` (`@rigidity4`) | **PASS** (`#187`) | `17.09 s` (`exit 0`) | `audit_two_axis_m4.py` (`76.14 s`) | `7/7` | `43/43` + `11/11` | **1** (`#185 → #186`) |
| 3 | `round11/proj13_pilot/` (`@proj13`) | **PASS** (`#188`) | `36.99 s` (`exit 0`) | `audit_proj13_pilot.py` (`197.25 s`) | `69/69` | `42/42` + `11/11` | `0` (clean `NO-GO`) |
| 4 | `round11/clique_margin/` (`@pattern_free`) | **PASS** (`#190`) | `0.74 s` (`exit 0`) | `audit_clique_margin.py` (`3.17 s`) | `11/11` | `32/32` + `12/12` | `0` (`k=10` FAIL `0/124`) |
| 5 | `round11/family_allstate/` (`@rigidity_c2`) | **PASS** (`#198`) | `72.25 s` (`exit 0`) | `audit_family_allstate.py` (`97.80 s`) | `10/10` | `36/36` + `10/10` | `0` (`2` minor doc notes) |
| 6 | `round11/order5_m6/` (`@sum14_pair`) | **PASS** (`#212`) | `22.61 s` (`exit 0`) | `audit_order5_m6.py` (`143.30 s`) | `11/11` | `39/39` + `10/10` | `0` (`1` minor scope note) |
| **Total** | **All 6 Round 11 Tracks** | **`6 / 6` PASS** | **`150.04 s`** | **`524.22 s`** | **`117/117`** | **`226/226` + `68/68` (+ `18/18` guards)** | **`3` caught & fixed** |

---

## 2. Genuine Defects Caught & Resolved During Audit

1. **`round11/lit_and_paper/` — Fragile exact `RESULTS.md` byte-length check (`#180 → #181`):**
   - `verify_lit_and_paper_r11.py:143–146` enforced exact `len(RESULTS.md) == 80910`, which would break upon appending Round 11 §13.
   - **Fix verified:** Relaxed to preserved prefix check (`len >= 80910` and `sha256(RESULTS.md[:80910]) == 364b40cf...`) plus `FROZEN_ROOTS` coverage; explicitly verified via an append-only `RESULTS.md` §13 positive control in `audit_lit_and_paper.py`.
2. **`round11/lit_and_paper/` — KS13 orbit counts and proof-file coverage (`#180 → #181`)**
   - The round-eleven audit refined KS13 counts and added the `followup/verify_real_analogue_witness.py` pin. Round 12 found that the earlier all-state upgrade for a configuration containing Hesse did not follow from the singleton result on its four-basis subset.
   - The corrected THM-L08 gives the five-setting lower bound on all 33 tails at $I_3/3$. Of the standout certificates, 128 prove all-state emptiness (58 five-basis and 70 six-basis KS13 orbits). The 14 cliques apply at $I_3/3$ (KS13 counts 1, 3, 4 for $m=5,6,7$ and seven `Val_70` five-basis orbits). One six-basis KS13 orbit is open. [Round 12 registry audit](../../round12/registry_audit/)
3. **`round11/two_axis_m4/` — Incorrect Theorem M2b formula & missed verifier coverage (`#185 → #186`):**
   - `REPORT.md:65` stated $r = \tan(\Delta_{01}/4)$ for Theorem M2b, yielding $\det M_2 < 0$ (non-PSD) for every $\Delta_{01} \ne \pi/2$ (e.g., $\det = -1$ at $0$ and $\pi$); `verify_two_axis_m4_r11.py:801–821` missed it by not substituting $(r, s)$ into the minor.
   - **Fix verified:** Corrected to $r = \tan(\pi/4 - \Delta_{01}/4) = \cos(\Delta_{01}/2)/(1 + \sin(\Delta_{01}/2))$, added cleared-denominator integer polynomial verification (`L823–845`), and added `NC43_M2b_wrong_r_formula` (`43/43` built-in controls).

---

## 3. Per-Track Independent Verification Details & Non-Blocking Notes

1. **`round11/lit_and_paper/` (`audit_lit_and_paper.py`, `6.56 s`):**
   - Checked all 35 registry records and their 141 frozen file references, exact rational chains, `16/16` literature bijection, and `14/14` hostile CLI disk controls (including append-only `RESULTS.md` §13 simulation).
2. **`round11/two_axis_m4/` (`audit_two_axis_m4.py`, `76.14 s`):**
   - Independently verified `6/6` mixed Farkas certificates (`70` duals) using `4×4`/`6×6` realified `LDL^T` over $\mathbb{Q}(\sqrt{3})$, replayed the 2D 1-axis $F_3$ box partition + Hesse ball certificate, verified Theorem M2b across exact Pythagorean-circle points, and rejected `11/11` hostile CLI disk tampers.
3. **`round11/proj13_pilot/` (`audit_proj13_pilot.py`, `197.25 s`):**
   - Independently verified `59/59` `M_lp` Farkas certificates, ran an **unbounded** Cabello $5 \times 9$ graph-homomorphism search (`0` homomorphisms; `max_nodes = 118,018`), verified Theorem R11-B1, cross-checked Burnside/Pólya orbit counts via direct brute force (`0/360` survivors — clean `NO-GO`), reconciled HT extrapolation & Part B, and rejected `11/11` hostile CLI disk tampers.
   - *Minor non-blocking note:* The author verifier uses `max_nodes=20000` in its Cabello $5 \times 9$ homomorphism routine; our independent unbounded search confirmed `0` homomorphisms across all candidates (`max_nodes=118,018`).
4. **`round11/clique_margin/` (`audit_clique_margin.py`, `3.17 s`):**
   - Independently replayed all `186` exact duals over Eisenstein $\mathbb{Z}[\omega]$ across Cabello $5 \times 9$, Real $5 \times 11$ (bases cross-checked against frozen `followup/real-analogue-game.json`, `322` $K_2$ POVMs, `48` $O(3,\mathbb{Z})$ automorphisms), and `E57 [0,10,11,16,21]` (`15` POVMs), verified exact Moreau duality & $\Phi_k = 0 \iff \omega \le k - 1$ (Stage 2 $k=10$ FAIL `0/124`, Stage 3 $k=9$ `0/72`), reconciled all `5` logs via `Decimal`, and rejected `12/12` hostile CLI disk tampers.
5. **`round11/family_allstate/` (`audit_family_allstate.py`, `97.80 s`):**
   - Independently verified the all-state `5×8` exclusion in Part C for Hesse+B1 (E57 `[0,1,10,12,14]`, aligned unit-vector radius `33/5000`) over $\mathbb{Z}[\omega]$ + `9×9` integer Bareiss S-procedure + `500` adversarial perturbations (`min_dual = +1.8568e-3`, `min_pair = +0.4622`); Part A via `6×6` integer Bareiss on $G$ and exact $d_F^2 = 195969043/15000000000$ ($d_F = 0.114300$, `+40.03%` vs Round 10); Part B1/B2 exact partitions (`25/432` per sign, `25/216` total, `0` overlaps) and `6×6` integer Bareiss on all `3,154` `EA` leaves + `9,468` `CA` pairs; rejected `10/10` hostile CLI disk tampers.
   - *Minor non-blocking doc notes:* `verify_family_allstate_r11.py:21–22` docstring is stale regarding `0` $I_3/3$ leaves; `REPORT.md:87,95` writes `25/216` per sign whereas `25/432` is per sign and `25/216` is the combined two-sign sum (code and exact certificates use `25/432` per sign, `25/216` total).
6. **`round11/order5_m6/` (`audit_order5_m6.py`, `143.30 s`):**
   - Independently verified $D = 10^{12}$ algebraic enclosures ($\sqrt{3}, \sqrt{5}, \zeta_5^k, \omega^k$), $G_{24}$ symmetry & `Thm S2` $\mathbb{Z}$-polynomial identity, exact $F_3$ containment inside the $\rho = 1/100000$ 4D box, pairwise non-collinearity of all $18$ rays across the entire 4D box (`min_pair_cov_in_noncop = 12` for $H_{5,0}$, `16` for $H_{5,1}$), independent **6×6 integer Bareiss** PD across exact $F_3$ and BOTH 4D box sheets ($sc \in \{+1, -1\}$) on all `435` $H_{5,0}$ triple bundles (`0` quads, `max_cov_by_7 = 21 < 25`) and all `451` $H_{5,1}$ triple bundles + `2` quad bundles (`max_cov_by_7 = 21 < 25`); independent $H_{5,0}(U_{\mathbb{Q}(i),2021})$ exact unitarity ($\mathrm{den}=4205$), `Thm S2` $\mathrm{Tr}(H^{(0,0)}) = -183{,}767 < 0$, and `12`-clique (`66/66` pairs) at $G_0 = \mathrm{diag}(3,3,4)/10$; independent $H_{5,0}$ 3D real $O(3)$ `100.000%` box closure (`776` boxes: `52 EA + 85 P + 639 EI`, `0 CI`, `0` pairwise overlaps by direct $O(n^2)$ check, exact `25/432` per sign, `25/216` total, `6×6` integer Bareiss on all `52 EA`); Phase A (`1,658` configs + `6` NM runs, `0` alarms) & summary reconciliation; rejected `10/10` hostile CLI disk tampers.
   - *Minor non-blocking scope note:* In `cert_h50_nonmax_witness_r11.json.gz`, exact zero-float verification covers $U_{\mathbb{Q}(i),2021}$ unitarity, $I_3/3 \notin W_{\mathbb{C}}$, and $\min_{\mathrm{POVM}}(G_0) \ge 12$ (matching `REPORT.md:22` Scope column), whereas $G_0 = \mathrm{diag}(3,3,4)/10 \in W_{\mathbb{C}}$ itself (`REPORT.md:56`) is numerical (`E.check_in_W(..., tol=1e-9)` in `build_order5_certs_r11.py`), not primal-certified inside the gzipped certificate.

---

## 4. Protected-Path Integrity & Tree Hygiene at the Round 11 Replay

- **Frozen prior rounds (`38` `SHA256SUMS` manifests across `followup/`, `round3/`–`round10/`):** `884 / 884` files SHA-256 verified untouched.
- **Preserved `RESULTS.md` prefix (`[:80910]`):** `364b40cfbbf0e6efe2088b7322e1fb1a241f395e89ac5685783e084ff6cc9191` intact.
- **`HANDOFF.md` (`27,349 B`):** `bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7` intact.
- **Protected CEGAR baselines:** `nonmax/results/cegar_B8_state.json` (`ba5c1bd4...`) and `nonmax/results/cegar_P4B11_state.json` (`4cef8b12...`) intact.
- **Hygiene across `round11/`:** `0` `__pycache__`, `.pyc`, `.pyo`, `.tmp`, `.bak`, or ELF/Mach-O binaries; `0` files modified outside `round11/verify/`.

All `6` Round 11 tracks are independently verified and ready for coordinator sign-off and final Round 11 integration (`round11/verify/SHA256SUMS`, `round11/verify_all.sh`, `round11/README.md`, and append-only `RESULTS.md` §13).
