# PC-1816 · Round 11 Index & Verified Summary (9 December 2026)

Round 11 executed **six** parallel tracks spanning partial all-state coverage of $\mathcal{F}(U)$ & $H_{5,0}/H_{5,1}$ ($m=6$), analytic $m=4$ two-axis uniqueness, projective `5×8` / `6×7` `NO-GO` feasibility pilot, clique-margin Moreau duality & $k=10/9$ Rediscovery Gate, and full theorem registry & literature synthesis, each independently audited by a zero-shared-import skeptic script in [`verify/`](verify/). **The global minimum unrestricted question product for PC-1816 remains OPEN** (best known complex record: Cabello's `5 × 9 = 45`, `literature`; best all-real in repo: `Peres-33 7 × 7 = 49`, `exact`; zero games with product `≤ 44`, zero all-real games `≤ 48`, and zero non-Hesse viable `m = 4` quadruples were found across all six Round 11 tracks).

**Round 12 correction.** Part C uses the 14-ray Hesse+B1 centre. The 15-ray Cabello configuration, E57 `[0,10,13,18,21]`, has a separate all-state neighbourhood proof with projector radius $1/4000$. [Proof and standalone verifier](../round12/cabello_neighbourhood/PROOF.md)

Labels follow [`../RESULTS.md`](../RESULTS.md): **`exact`** (proof or exact-arithmetic certificate verified in stock `/usr/bin/python3 -B` 3.9.6 stdlib with assertions enabled, no `-O`), **`numerical`** (floating-point LP/SDP/SOCP/Nelder–Mead optimization), **`negative search`** (nothing found in a stated bounded family), **`literature`** (external published/preprint result or prior round).

---

## Directory Index & Budget Compliance

| Directory | Line of Attack (Owner) | Status | Checksums | `du -sh` (exact B) | Author Replay | Independent Audit | Primary Report |
|---|---|---|---:|---:|---:|---:|---|
| [`lit_and_paper/`](lit_and_paper/) | Line 6: Theorem registry (`35` thms / `141` pins) & `16`-paper lit map (`lib8to11`) | **PASS** | `9/9` | `244K` (`228,997 B`) | `0.36 s` | `6.56 s` | [`lit_and_paper/REPORT.md`](lit_and_paper/REPORT.md) |
| [`two_axis_m4/`](two_axis_m4/) | Line 2: Analytic $m=4$ 1-axis/2-axis uniqueness & Thms M1–M2b (`rigidity4`) | **PASS** | `7/7` | `184K` (`171,456 B`) | `17.09 s` | `76.14 s` | [`two_axis_m4/REPORT.md`](two_axis_m4/REPORT.md) |
| [`proj13_pilot/`](proj13_pilot/) | Line 4: Projective `5×8` / `6×7` `0/360` pilot & `NO-GO` feasibility (`proj13`) | **PASS** | `69/69` | `4.1M` (`4,140,549 B`) | `36.99 s` | `197.25 s` | [`proj13_pilot/REPORT.md`](proj13_pilot/REPORT.md) |
| [`clique_margin/`](clique_margin/) | Line 5: Moreau clique-margin duality $\Phi_k$ & `k=10/9` Gate (`pattern_free`) | **PASS** | `11/11` | `356K` (`339,602 B`) | `0.74 s` | `3.17 s` | [`clique_margin/REPORT.md`](clique_margin/REPORT.md) |
| [`family_allstate/`](family_allstate/) | Line 1: Hesse+B1 all-state neighbourhood, `d_F = 0.114300`, & 3D `O(3)` closure (`rigidity_c2`) | **PASS** | `10/10` | `3.4M` (`2,655,013 B`) | `72.25 s` | `97.80 s` | [`family_allstate/REPORT.md`](family_allstate/REPORT.md) |
| [`order5_m6/`](order5_m6/) | Line 3: Order-5 $H_{5,0}, H_{5,1}$ ($m=6$) ALL-STATE `F_3` 4D boxes & 100% `O(3)` closure (`sum14_pair`) | **PASS** | `11/11` | `356K` (`339,352 B`) | `22.61 s` | `143.30 s` | [`order5_m6/REPORT.md`](order5_m6/REPORT.md) |
| [`verify/`](verify/) | `6` zero-shared-import skeptic scripts (`audit_*.py`) & consolidated audit | **PASS** | `7/7` | `184K` (`172,161 B`) | — | `524.22 s` | [`verify/AUDIT.md`](verify/AUDIT.md) |
| [`verify_all.sh`](verify_all.sh) | Unified 14-stage replay (`884` prior + `124` R11 sums, `6` suites, `6` audits) | **PASS** | **`1,008/1,008`** | **`8.8M`** | **`~150 s`** | **`~524 s`** | — |

- **Adversarial controls & audit rigor:** **`226/226` built-in** + **`68/68` independent hostile CLI disk tampers** = **`294/294` rejected** (+ **`18/18`** `-O`/`PYTHONOPTIMIZE=1`/`--bogus` guards). **`3/3` genuine defects across `2` tracks** (`lit_and_paper`: `2`, `two_axis_m4`: `1`) were caught and resolved during audit; `0` `__pycache__`, `.pyc`, `.pyo`, `.so`, `.dylib`, `.tmp`, `.bak`, `.DS_Store`, or Mach-O/ELF binaries across `round11/`.

---

## Verified Highlights across All 6 Lines of Attack

1. **Line 1 — Hesse+B1 Neighbourhood and Partial All-State Coverage of $\mathcal{F}(U)$ ([`family_allstate/`](family_allstate/), `rigidity_c2`):**
   - `exact`: **Part C** (`Z[ω]` + `9×9` integer Bareiss S-procedure, independently cross-checked on `500` adversarial perturbations: `min_dual = +1.8568e-3`, `min_pair = +0.4622`) excludes `5×8` at every state in the aligned unit-vector neighbourhood of radius $33/5000$ around Hesse+B1, E57 `[0,1,10,12,14]`. **Part A** (`6×6` integer Bareiss) upgrades the exact $m = 5$ non-maximal deviation record to $d_F^2 = 195{,}969{,}043 / 15{,}000{,}000{,}000$ ($d_F = 0.114300$, `+40.03%` over Round 10). **Parts B1/B2** establish exact disjoint 3D real $O(3)$ partitions (`25/432` per sign, `25/216` total, `0` overlaps) verified by `6×6` integer Bareiss across all `3,154` `EA` leaves + `9,468` `CA` pairs.
2. **Line 2 — Analytic $m = 4$ Two-Axis Uniqueness ([`two_axis_m4/`](two_axis_m4/), `rigidity4`):**
   - `exact`: Proves **Theorems M1, M2a, M2b** (with corrected Theorem M2b exact formula $r = \tan(\pi/4 - \Delta_{01}/4) = \cos(\Delta_{01}/2)/(1 + \sin(\Delta_{01}/2))$ verified by cleared-denominator integer polynomial identity + Pythagorean-circle audit), `6/6` mixed Farkas dual bundles (`70` duals, independently verified via `4×4`/`6×6` realified `LDL^T` over $\mathbb{Q}(\sqrt{3})$), and 2D 1-axis $F_3$ box partition + Hesse ball certificate (`0` non-Hesse viable $m = 4$ quadruples).
3. **Line 3 — Order-5 Diagonal Phase Families $H_{5,0}, H_{5,1}$ ($m = 6$, target `6 × 7 = 42 < 45`) ([`order5_m6/`](order5_m6/), `sum14_pair`):**
   - `exact`: Proves $G_{24}$ domains (`25/432`/sign, `25/216` total) + `Thm S2` $\mathbb{Z}$-poly necessity ($I_3/3 \in W_{\mathbb{C}}(H_{5,0}(U)) \implies U \sim F_3$, closing **100.000% of 4D $U(3)$ at $I_3/3$** for $H_{5,0}$). Certifies **ALL-STATE** $\min_{\mathrm{POVM}} \ge 8$ (`Q25`, `max_cov_by_7 = 21 < 25`) at exact $F_3$ **and** uniformly across the explicit $\rho = 1/100000$ 4D open box ($sc \in \{+1,-1\}$) for **both** $H_{5,0}$ (`435` triple bundles, `0` quads) and $H_{5,1}$ (`451` triple bundles + `2` quad bundles), independently verified via `6×6` integer Bareiss + pairwise non-collinearity (`min_pcov = 12, 16`). Certifies **100.000% 3D real $O(3)$ closure of $H_{5,0}$** (`776` boxes: `52 EA + 85 P + 639 EI`, `0 CI`, `0` overlaps, `45.6421%` ALL-STATE `P+EA`, `54.3579%` `EI`). Certifies exact $\mathbb{Z}[i]$ unitarity ($\mathrm{den}=4205$), $I_3/3 \notin W_{\mathbb{C}}$ ($\mathrm{Tr} = -183{,}767 < 0$), and a `12`-clique (`66/66` pairs) at $G_0 = \mathrm{diag}(3,3,4)/10$ for $H_{5,0}(U_{\mathbb{Q}(i),2021})$ *(minor scope note: $G_0 \in W_{\mathbb{C}}$ itself is `[numerical]`, `tol=1e-9` in builder)*.
   - `numerical` / `negative search`: `1,658` dense 4D/3D configs (`829`/family) + `6` Nelder–Mead runs: `0` alarms (`min ω = 13` for $H_{5,0}$, `8` for $H_{5,1}$).
4. **Line 4 — Projective `5×8` / `6×7` Feasibility Pilot (`NO-GO`) ([`proj13_pilot/`](proj13_pilot/), `proj13`):**
   - `exact`: Proves **Theorem R11-B1**, exact `59/59` `M_lp` Farkas certificates with `0` Cabello `5×9` homomorphisms (independently confirmed via **unbounded** search up to `118,018` nodes), exact Burnside/Pólya vs brute-force census (`0/360` survivors), and HT extrapolation yielding a clean **`NO-GO`** verdict on brute-force canonical $E$-matrix enumeration.
5. **Line 5 — Clique-Margin Moreau Duality & `k=10/9` Gate ([`clique_margin/`](clique_margin/), `pattern_free`):**
   - `exact`: Proves exact Moreau duality and $\Phi_k = 0 \iff \omega \le k - 1$, verified over Eisenstein $\mathbb{Z}[\omega]$ across `186` exact duals for `Cabello 5×9`, `Real 5×11` (cross-checked against frozen `followup/real-analogue-game.json`, `322` $K_2$ POVMs, `48` $O(3,\mathbb{Z})$ auts), and `E57 [0,10,11,16,21]` (`15` POVMs).
   - `negative search` / `numerical`: Stage 2 $k=10$ Rediscovery Gate **FAILED** (`0/124`); Stage 3 $k=9$ `0/72`; `5/5` logs reconciled via `Decimal`.
6. **Line 6 — Master Theorem Registry & Literature Synthesis ([`lit_and_paper/`](lit_and_paper/), `lib8to11`):**
   - `exact` / `literature`: The registry links 35 claims to 141 frozen file references across `followup/` and Rounds 3–10, exact rational bound chains, and a **`16/16` literature bijection** contextualizing PC-1816 within published KS/SI-C/nonlocal-game records.

---

## Resolved Defects (`3/3`) & Non-Blocking Minor Notes (`3`)

**Resolved genuine defects caught during independent audit:**
1. **`lit_and_paper/` (`#180 → #181`, 2 defects):** Relaxed fragile `len(RESULTS.md) == 80910` to preserved prefix `>= 80910` + `FROZEN_ROOTS`; clarified the KS13 orbit counts and pinned `followup/verify_real_analogue_witness.py`. Round 12 corrected the state scope for THM-L08. All 33 tail certificates establish the five-setting lower bound at $I_3/3$. A contained Hesse quadruple can gain viable marginals when enlarged.
2. **`two_axis_m4/` (`#185 → #186`, 1 mathematical defect):** Corrected Theorem M2b formula in `REPORT.md:65` from $r = \tan(\Delta_{01}/4)$ (which gave $\det M_2 < 0$ for all $\Delta_{01} \ne \pi/2$) to $r = \tan(\pi/4 - \Delta_{01}/4) = \cos(\Delta_{01}/2)/(1 + \sin(\Delta_{01}/2))$, adding cleared-denominator integer polynomial verification + `NC43_M2b_wrong_r_formula`.

**Non-blocking minor notes (`3`, zero soundness impact — details in [`verify/AUDIT.md`](verify/AUDIT.md)):**
1. **`proj13_pilot/`:** Author Cabello `5×9` homomorphism routine uses `max_nodes=20000` (unbounded audit confirmed `0` homomorphisms up to `118,018` nodes).
2. **`family_allstate/`:** `verify_family_allstate_r11.py:21–22` docstring stale on `0` $I_3/3$ leaves; `REPORT.md:87,95` writes `25/216` per sign instead of `25/432` per sign (`25/216` combined across both signs; code/certs are exact).
3. **`order5_m6/`:** `cert_h50_nonmax_witness_r11.json.gz` certifies $U$ unitarity, $I_3/3 \notin W_{\mathbb{C}}$, and $\min_{\mathrm{POVM}}(G_0) \ge 12$ `[exact]` (matching `REPORT.md:22`), whereas $G_0 = \mathrm{diag}(3,3,4)/10 \in W_{\mathbb{C}}$ itself (`REPORT.md:56`) is `[numerical]` (`tol=1e-9` in builder).

---

## Exact Replay Command

Requires only stock macOS `/usr/bin/python3` (`3.9.6`, standard library only, run **without** `-O`; zero third-party imports):

```bash
bash round11/verify_all.sh
```

This checks all `884/884` frozen prior SHA-256 entries (`38` manifests) plus `round11/verify/SHA256SUMS` (`7/7`), `RESULTS.md[:80910]`, `RESULTS.md[:69770]`, `RESULTS.md[:60774]`, `HANDOFF.md`, and `nonmax/results/cegar_*.json`, runs all **6** Round 11 author verifier suites (`117/117` SHA-256, `226/226` built-in controls), runs all **6** zero-shared-import independent skeptic audits (`68/68` hostile CLI tampers; `294/294` + `18/18` guards), re-verifies all **`1,008/1,008` SHA-256** checksums and clean tree hygiene (`BAD_COUNT=0`), and prints per-stage and total wall times (`~11 min` total).
