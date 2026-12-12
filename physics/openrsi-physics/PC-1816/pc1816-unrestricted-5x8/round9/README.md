# PC-1816 · Round 9 Index & Verified Summary (9 December 2026)

Round 9 executed **six** parallel tracks targeting six structurally new lines of attack on PC-1816 (twisted non-maximal lattices, exceptional 3D reflection groups Klein $G_{24}$ & Valentiner $G_{27}$, continuous non-unitary deformation strata, projective `5+8`/`6+7` skeleton-and-LRAT obstructions, general-POVM `sum = 14` families around `Cabello 5×9`, `F7`, and `Peres-33`, and exact pair-incidence / triangle-free bounds), each independently audited by a zero-shared-import skeptic script in [`verify/`](verify/). **The global minimum unrestricted question product for PC-1816 remains OPEN** (best known complex record: Cabello's `5 × 9 = 45`, `literature`; best all-real in repo: `Peres-33 7 × 7 = 49`, `exact`; zero games with product `≤ 44` and zero non-Hesse viable `m = 4` quadruples were found across all six Round 9 tracks).

Labels follow [`../RESULTS.md`](../RESULTS.md): **`exact`** (proof or exact-arithmetic certificate verified in stock `/usr/bin/python3 -B` 3.9.6 stdlib with assertions enabled, no `-O`), **`numerical`** (floating-point LP/SDP/SOCP/CG/probe optimization), **`negative search`** (nothing found in a stated bounded family), **`literature`** (external published/preprint result or prior round).

---

## Directory Index & Budget Compliance

| Directory | Line of Attack (Owner) | Status | Checksums | Certs / Proofs | `du -sh` (exact B) | Author Replay | Independent Audit | Primary Report |
|---|---|---|---:|---:|---:|---:|---:|---|
| [`nonmax_lattice/`](nonmax_lattice/) | Line 1: Non-maximal `G ≠ I/3` twisted lattices & `gauss2` certs (`lib8to11`) | **PASS** | `18/18` | `2` (`110,703 B`) | `944K` (`836,054 B`) | `1.37 s` | `4.44 s` | [`nonmax_lattice/REPORT.md`](nonmax_lattice/REPORT.md) |
| [`exceptional/`](exceptional/) | Line 2: Klein $G_{24}$ ($\mathbb{Q}(\sqrt{-7})$) & Valentiner $G_{27}$ ($\mathbb{Q}(\omega,\sqrt{5})$) (`rigidity4`) | **PASS** | `13/13` | `3` `.gz` (`62,818 B`) | `2.1M` (`2,217,620 B`) | `12.0 s` | `20.13 s` | [`exceptional/REPORT.md`](exceptional/REPORT.md) |
| [`deform_strata/`](deform_strata/) | Line 3: Continuous `F(U)` deformation strata, Jarlskog `-4J`, `P7(z*)` (`rigidity_c2`) | **PASS** | `13/13` | `8` `.gz` (`7,487 B`) | `156K` (`122,296 B`) | `12.75 s` | `121.48 s` | [`deform_strata/REPORT.md`](deform_strata/REPORT.md) |
| [`proj13_skel/`](proj13_skel/) | Line 4: Fixed-skeleton `5×8` & `6×7` projective obstructions, `T1–T3`, LRAT (`proj13`) | **PASS** | `47/47` | `27` `.gz` (`29,779,131 B`) | `30M` (`30,204,369 B`) | `20.92 s` | `177.83 s` | [`proj13_skel/REPORT.md`](proj13_skel/REPORT.md) |
| [`sum14/`](sum14/) | Line 5: `m + n = 14` general-POVM closures (`8of9`, `4MUB+2T`, `F7±`, `p7+1`) (`sum14_pair`) | **PASS** | `14/14` | `4` `.gz` (`242,093 B`) | `480K` (`456,578 B`) | `3.45 s` | `23.27 s` | [`sum14/REPORT.md`](sum14/REPORT.md) |
| [`pair_bound/`](pair_bound/) | Line 6: Pair-incidence / triangle-free POVM bounds (`Hesse-4`, `Cabello-5`, `Real-5`) (`sum14_pair`) | **PASS** | `14/14` | `3` `.gz` (`159,220 B`) | `384K` (`358,273 B`) | `2.08 s` | `16.92 s` | [`pair_bound/REPORT.md`](pair_bound/REPORT.md) |
| [`verify/`](verify/) | `6` zero-shared-import skeptic scripts (`audit_*.py`) & consolidated audit | **PASS** | `7/7` | — | `288K` (`278,793 B`) | — | `364.07 s` | [`verify/AUDIT.md`](verify/AUDIT.md) |
| [`verify_all.sh`](verify_all.sh) | Unified 14-stage replay (`573` prior + `126` R9 sums, `6` suites, `6` audits) | **PASS** | **`699/699`** | **`47` (`30,361,452 B`)** | **`35M`** | **`~52.6 s`** | **`~364 s`** | — |

- **Adversarial controls:** **`207/207` built-in** + **`90/90` independent hostile CLI disk tampers** = **`297/297` rejected**, plus all `-O` / `PYTHONOPTIMIZE=1` / `--bogus` CLI flag guards across every verifier. Zero blocking defects found (`0/6` tracks needed rework); `0` `__pycache__`, `.pyc`, `.pyo`, `.so`, `.dylib`, `.tmp`, `.DS_Store`, or Mach-O/ELF binaries across `round9/`.

---

## Verified Highlights across All 6 Lines of Attack

1. **Line 1 — Non-Maximal `G ≠ I/3` Twisted Lattices & `gauss2` Certs ([`nonmax_lattice/`](nonmax_lattice/), `lib8to11`):**
   - `exact`: Certifies `3` twisted-coordinate controls (`cert_twisted_controls_r9.json`, `6,354 B`: `diag(4,3,2)/9` and non-diagonal `M5(1/2)` achieving `90/243`, plus `137/243` bonus; all `5/5` Alice bases pairwise distinct and confirmed by analytical `G^{1/2}` physical-coordinate checks to `2.22e-16`) and `4` `gauss2` `ℤ[i]` all-state certificates (`cert_gauss2_nonmax_r9.json.gz`, `104,349 B`): `g2_near5_ext_m10` (`m=10`, `I₃/3 ∉ W_ℂ`, explicit `3×3` `ℚ(i)` `G_rat = diag(5,8,7)/20 ∈ W_ℂ` across all `463` minimal raysets, exact all-state `5`-clique ⇒ `min ≥ 5`), `g2_near5_ext_m11` (`m=11`, `I₃/3 ∉ W_ℂ`, `G_rat ∈ W_ℂ` across all `731` minimal raysets, exact complementary halfspace-split `G₀₀ ≤ 1/4` vs `G₀₀ ≥ 1/4` `5`-cliques ⇒ `min ≥ 5`), plus `2` `W = ∅` controls (`g2_empty_m5`, `g2_axis_m8_empty`); all `32/32` dual `M ≻ 0` quadruple-verified (Sylvester, rev-`LDL^†`, `6×6` integer Bareiss, cyclic-`(1,2,0)` `LDL^†`).
   - `negative search` / `numerical`: Phase 1 (`333` `gauss2`/`u12` cfgs, `518` non-max probes, `0` alarms), Phase 2 (`60` ring×state pairs, `4,170` twisted bases, `5,423` `m=4` `0` viable, `0` alarms), Phase 2C (`60` pairs, `5,347` `m=4` `0` viable, `259` `m=5..11` viable, `79` missing `I₃`; all `58/58` raw `comp=False` timeout alarms escalated and resolved in `phase2c_alarm_resolution_r9.json`, `0` unresolved).

2. **Line 2 — Exceptional 3D Reflection Groups: Klein $G_{24}$ & Valentiner $G_{27}$ ([`exceptional/`](exceptional/), `rigidity4`):**
   - `exact`: First-principles structure cert (`cert_klein_val_structure_r9.json.gz`, `2,951 B`): Klein $|G_{24}|=336$ over $\mathbb{Z}[\alpha]$ ($\alpha=(1+\sqrt{-7})/2$, `21` rays, `14` ONBs = `7+7`, `0` uniform `4/5/7`-frames, `14` min `u6`, `28` inc-3 special lines hosting exact `14` `tet4` & `8` `7`-ETFs, $|PGL(2,7)|=336$, `Klein_49` KS coloring, `7×13` Bob cover of all `2,187` words of `part_A`); Valentiner $|G_{27}|=2,160$ over $\mathbb{Z}[\omega,\phi]$ (`45` rays, `30` ONBs with `0` MUB pairs, exact `10` Hesse `9`-SICs [$K_{10}$ `{1:45}`], `120` inc-3 lines = `10` disjoint Hesse `4`-MUB copies, `36` inc-5 lines = exact `12` icosahedral `6`-ETFs, `0` mixed ONBs in `201`, $|S_6|=720$, `Val_45`/`Val_120` KS colorings, and `39`-ray `13`-ONB `Val_165` KS-UNSAT proof). **Theorem E1 & E2** (`cert_klein_allstate_r9.json.gz`, `41,615 B`): `24`-matrix $G_{24}$-orbit of $H_0=[1,-3,2,3,-2,1,-1,-3,1]$ proves $W_{\mathbb{C}}(S)\subseteq\{I_3/3\}$ for **all `16,383` nonempty $S\subseteq\text{Klein}_{14}$** and universal `8`-clique; closes **100% of `131/131` `Klein_14` ONB orbits (`15,808` cfgs: `120` `W=∅` + `11` `{I_3/3}`+`8`-clique) and `291/291` `Klein_36` `m=4` pure/hybrid orbits (`58,905` cfgs: `W=∅`)**. **Theorem E3** (`cert_val_m4_exact_r9.json.gz`, `18,252 B`): closes **`247/248` non-Hesse Valentiner `m=4` ONB orbits (`118,785/118,795` cfgs: `W=∅`)**; unique viable orbit is the `10` Hesse `4`-MUB copies. All `646` `W=∅` duals quadruple-verified (Sylvester, rev-`LDL^†`, `6×6` Bareiss `S_d(2M)`, cyclic-`(1,2,0)` `LDL^†`).
   - `negative search` / `numerical`: `6/6` positive controls; Klein `1,362` orbits (`299,459` cfgs, `1,362/1,362` `comp=True`, `0` alarms; `11` live `LP∈[11.0,11.5], MILP=13`) + `8` `k7+1..2` hybrids (`0` alarms); Valentiner `1,091` orbits (`561,624` cfgs, `0` live non-Hesse `m=4`, `0` alarms on all `961` `m≤8` & all `422` `Val_45` orbits incl. `1` `Val_45 m=11` `dead_at_I_live_W` standout excluded by `5`-clique; **`33` sampled `m∈{9,10,11}` `hesse4_plus_v45ks`/`hesse8_plus_*` rows [`comp=False`, tested at `I_3/3`] hit `UNRESOLVED_TIGHT` timeout with `milp_val=None` and `lp_restricted∈[6.44,342.0]` vs `T(m)=4`**).

3. **Line 3 — Continuous Non-Unitary Deformation Strata & `P7(z*)` ([`deform_strata/`](deform_strata/), `rigidity_c2`):**
   - `exact`: Ray-for-ray `followup/real-analogue-game.json == F(H₀)`; `18` baseline coplanarities & collision-free symbolic factorization (`455` triples, `105` pairs); exact Jarlskog identity `Im(Q_π/det) = -4J` & all `9/9` `P_{rc} ⇒ J = 0`; `3` complex `H`-only orbits + `4` real `0D` `SO(3)` realizations (`0` missing `nb=5` strata); `8/8` `W = ∅` Farkas certs over `ℚ(√p, i√q)` (`348` distinct `H_w`, `1,713` `2×2` + `8` `3×3` blocks); `P7(z*)` over `ℚ(√2, i√7)` (`nr = 21, orth = 42, copl = 112, nl = 49`) & `Cab_real` over `ℚ(√3)`.
   - `negative search` / `numerical`: `20` strata (`345/345` `W = ∅`, `0` alarms); converged CG `LP* = 11.5`/`14.0` and `W = {I₃/3}` on `P7(z*)`/`Cab_real`.

4. **Line 4 — Fixed-Skeleton Projective `5×8` & `6×7` Obstructions & LRAT Proofs ([`proj13_skel/`](proj13_skel/), `proj13`):**
   - `exact`: All `23` `m=5,6` unitary kill-table rows + `4` repeated-Alice `m=4` bounds (`54, 68, 75, 62 < 81`); **Theorems T1** (`2,622` vecs, `8,633` leaves across all `7` exhaustive cases) & **T2** (`97` vecs, `302` leaves) exact Farkas proofs; full `C₄`-free `k=7, R=18..21` enumeration (`12` graphs) + **`25/25` pure-RUP `.lrat.gz` proofs (`T3: 34,522` + `Game: 439,525` = `474,047` steps, `0` orphans)**; **`6/6` new exact `M_lp` cores** pairwise non-isomorphic and `0/80` isomorphic to frozen R4+R5+R6 cores.
   - `negative search`: `1,044/1,044` exact-blocked, `0` LM, `0` `< 45` candidates across `6` `results/*.json`.

5. **Line 5 — `m + n = 14` General-POVM Closures ([`sum14/`](sum14/), `sum14_pair`):**
   - `exact`: Over `ℤ[√-3]`: `4MUB+2T` (`66/66`), `8-of-9` (`538` dual `M ≻ 0`, BFS `9,832 / 179 / 87,091` nodes, `6,561` rational & integral covers), neighbors (`F7-0`, `F7-1`, `17+12+153+220` cfgs), and `18` `W = {I₃/3}` rank-8 duals. Over `ℤ[√2]`: `Peres-33 p7+1` (`3/3` orbits == R8 `p7`, BFS `K=6` trees `82/929` nodes + `7`-clique + `2,187/2,187` cover).

6. **Line 6 — Pair-Incidence & Triangle-Free General-POVM Bounds ([`pair_bound/`](pair_bound/), `sum14_pair`):**
   - `exact`: Explicit `3×3` `ℚ(√-3)` & `ℚ` certifications for **Hesse-4** (`51` orbits, `17/81` killed, `α = 12`, `18,873` triangles), **Cabello-5** (`288` orbits, `3,449/6,561` killed, `α = 9`, `1,076,247` triangles), and **Real-5** (`1,332` orbits == `followup/real-analogue-game.json`, `15,259/19,683` killed, `α = χ_f = 10 < 10.5 < 11`, complex-POVM verified).

---

## Non-Blocking Minor Notes (11 Total across All 6 Tracks; Zero Soundness Impact)

1. **`deform_strata/` (4):** `REPORT.md:66-68` writes `dim_ℂ = 3,2,1` for real strata dims in 4D-real `F(U)`; `REPORT.md:31` `H00_P01_P10` has `M` over `ℚ(√2)` and `U` over `ℚ(2^{1/4}, √(2-√2))`; `LP* = 11.5`/`14.0` & `W={I₃/3}` on `P7(z*)`/`Cab_real` are `[numerical]` converged CG; `nr=21, nl=49` at `z*` & squarefree `(p,q)` closed by `audit_deform_strata.py`.
2. **`proj13_skel/` (2):** `REPORT.md:60` cites only `19+7*5=54 < 81` for repeated Alice bases (all subcases `68,75,62 < 81` exact-verified by audit); `verify_proj13_skel_r9.py:1625` compares previous loop iteration's `sz` for selftest #35 (harmless).
3. **`pair_bound/` (1):** `verify_pair_bound_r9.py:863` docstring says `26` neg ctrls while running `30/30`.
4. **`sum14/` (1):** `verify_sum14_r9.py:1195` docstring says `30` neg ctrls while running `32/32`.
5. **`nonmax_lattice/` (2):** `verify_nonmax_lattice_r9.py:209` omits an explicit pairwise-distinctness check on the `5` Alice bases in twisted controls (confirmed `5/5` distinct by audit); L868 checks `nonmax_lattice_summary_r9.json` only if present (enforced by `SHA256SUMS`).
6. **`exceptional/` (1):** `independent_verify_exceptional_r9.py:11` docstring mentions universal `24`-matrix Thm E1 for all `16,383` subsets while checking the `11` live `entries_onb14`; `audit_exceptional.py` directly verified `O(H_0)` from `G_24` across all `14` ONBs.

---

## Exact Replay Command

Requires only stock macOS `/usr/bin/python3` (`3.9.6`, standard library only, run **without** `-O`; zero third-party imports):

```bash
bash round9/verify_all.sh
```

This checks all `573/573` frozen prior SHA-256 entries (`24` manifests) plus `round9/verify/SHA256SUMS` (`7/7`), `RESULTS.md[:60774]`, `HANDOFF.md`, and `nonmax/results/cegar_*.json`, runs all **6** Round 9 author verifier suites (`119/119` SHA-256, `207/207` built-in negative controls), runs all **6** zero-shared-import independent skeptic audit scripts (`90/90` hostile CLI disk tampers; `297/297` combined), re-verifies all **`699/699` SHA-256** checksums and clean tree hygiene (`BAD_COUNT=0`), and prints per-stage and total wall times (`~7 min` total).
