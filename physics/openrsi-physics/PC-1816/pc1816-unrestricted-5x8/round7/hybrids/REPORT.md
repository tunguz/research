# PC-1816 Round 7 — Complete Exact All-State Closure of `E57 + Titov-12` Hybrids (`279 / 279`)

**Owner:** `lib8to11` (`round7/hybrids/`)  
**Scope:** Close the final 4 remaining `E57 + Titov-12` hybrid `Stab(Titov-12)` symmetry orbits (`114` direct configurations) left unresolved at the end of Round 6, completing the entire 20-family, 279-orbit (`12,797` direct configuration) benchmark against all arbitrary two-qutrit states and all arbitrary finite complex opposing POVMs.  
**Global status (`literature`):** The unrestricted two-qutrit KS / zero-error nonlocality product minimum remains **OPEN** at `5 × 9 = 45` (Cabello 2001, `d = 3`, maximally entangled state). No game with product `≤ 44` was found.

---

## 1. Headline Results

| Metric | Prior (`R5 + R6`, frozen) | Round 7 (`round7/hybrids/`) | Cumulative (`R5 + R6 + R7`) | Label |
| --- | ---: | ---: | ---: | --- |
| Direct `Stab(Titov-12)` orbits (`\|G\| = 108`) | `275 / 279` (`98.57%`) | **`+4`** (`132` R5 + `143` R6 + `4` R7) | **`279 / 279` (`100.0%`)** | `exact` |
| Direct `E57 + Titov-12` configurations | `12,683 / 12,797` (`99.11%`) | **`+114`** (`6,478` R5 + `6,205` R6 + `114` R7) | **`12,797 / 12,797` (`100.0%`)** | `exact` |
| Hybrid families at `100%` exact closure | `17 / 20` | **`+3`** (`cab5_plus_2T`, `cab5_plus_5T`, `cab5_plus_6T`) | **`20 / 20` (`100.0%`)** | `exact` |
| Downward `min ≥ 5` mixed (`m = 9..11`) | `54,439` | **`+2,220`** (`+1,680` m=9, `+480` m=10, `+60` m=11) | **`56,659`** | `exact` |
| Round 7 certificate shards / gzip size | — | **1 shard**, `1,236,331 B` (`1.18 MiB`) | caps: `≤ 10 MiB`/shard, `≤ 100 MiB` total | `exact` |
| Round 7 total tree nodes / `G`-splits | — | `8,138` nodes (`1` `G`-split, `max_g_depth = 1`, `0` empty-mask `P`) | all `2,880` distinct dual `M` (`6,060` `P`-leaves) PD | `exact` |
| Extreme non-maximal `G ∈ W(MC)` probe | — | `52 / 52` states (`48` non-max) excluded, **`0` alarms** | — | `numerical` |

- **Mathematical quantifier (`exact`):** Every certified entry enforces `K == floor(44 / m)` (`m = 7 → K = 6, min ≥ 7`; `m = 10, 11 → K = 4, min ≥ 5`, hence `m · (K + 1) ≥ 45`) over **all** shared two-qutrit states `rho` (pure or mixed, any Schmidt rank `≤ 3`, including rank-deficient reduced states `G = Tr_B(rho) ≥ 0, Tr(G) = 1`) and **all** arbitrary finite complex opposing POVMs `{E_{y,b}}`.
- **Symmetry action (`exact`):** Group elements in `G432` (order `432`) act on steered operators `F ≥ 0` via `F ↦ U F U^dag` (unitary) or `F ↦ U overline{F} U^dag` (antiunitary, where `overline{F} = F^T ≥ 0` for Hermitian `F ≥ 0`). Exact stabilizer Voronoi cuts use `(4 F - 4 g^{-1} · F) / div` checked against explicit `G432` elements preserving the setting list.
- **Disjointness (`exact`):** Verified pairwise disjoint across all three rounds: `|R5 ∩ R6| = |R5 ∩ R7| = |R6 ∩ R7| = 0`, zero duplicate orbits across or within shards, and exact match to the 4 unresolved entries of frozen `round6/lib8to11/results/hybrid_e57_titov_r6_p2.jsonl`.

---

## 2. The Four Newly Certified Orbits (`exact`)

All four orbits sit in `certs/hybrid_e57_titov_r7_s01.json.gz` (`1,236,331 B`, `kind = "e57_titov_hybrid_bundle_zsqrt3"`), sharing `bases = [0, 10, 13, 18, 21]` (Cabello-5 projective subset of `E57`):

| Family (`tag`) | `titov` indices | `m` | `K` (`min ≥`) | `orbit_size` | `nw` (`comp`) | `stab` (`n_sym`) | `type` | `n_words` | `n_cuts` | `n_prunes` | `nodes` (`nB / nF / nP / nG`) | `max_gd` | Pass / Arm | Solve `s` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | --- | ---: | --- | ---: |
| `cab5_plus_2T` | `[6, 9]` | 7 | 6 (`≥ 7`) | 27 | 2,430 (`True`) | 4 (`3`) | `tree` | 15 | 342 | 286 | **909** (`156 / 0 / 753 / 0`) | 0 | `p2:wide` | 32.640 |
| `cab5_plus_5T` | `[0, 1, 2, 6, 9]` | 10 | 4 (`≥ 5`) | 27 | 5,832 (`True`) | 4 (`3`) | `tree` | 16 | 116 | 485 | **1,627** (`398 / 42 / 1,187 / 0`) | 0 | `p1:std` | 28.916 |
| `cab5_plus_6T` | `[0, 1, 2, 6, 7, 8]` | 11 | 4 (`≥ 5`) | 6 | 9,072 (`True`) | 18 (`17`) | `tree` | 20 | 135 | 295 | **820** (`202 / 18 / 600 / 0`) | 0 | `p2:wide` | 48.511 |
| `cab5_plus_6T` | `[0, 1, 2, 6, 7, 9]` | 11 | 4 (`≥ 5`) | 54 | 8,829 (`True`) | 2 (`1`) | `tree` | 33 | 268 | 1,814 | **4,782** (`1,179 / 82 / 3,520 / 1`) | 1 | `p2:wide` | 100.820 |
| **Total** | **4 orbits** | — | `44 // m` | **114** | — | — | `4 tree` | — | **861** | **2,880** | **8,138** (`1,935 / 142 / 6,060 / 1`) | **1** | — | — |

Notes:
- **Serialized `voronoi_F` vectors (`exact`, in shard JSON):** `cab5_plus_5T` uses `[7, 3, -10, 2, 1, 5, -2, -3, 1]`; the three `p2:wide` entries use `[17, 5, -22, 13, 7, -11, 19, 3, -9]`.
- **Single real tautological `G`-split (`exact`, in shard JSON):** `cab5_plus_6T [0, 1, 2, 6, 7, 9]` splits at the root on nonzero `L = [3, 3, -12, -5, -1, -10, -3, -17, 0]` (`Tr(L G) ≥ 0` on the left child, `Tr((-L) G) ≥ 0` on the right child). Both branches genuinely use the split constraint (`231` left `+L` leaf references + `3,289` right `-L` leaf references = `3,520 = nP_gp = nP`). In `p2`, the parallel `p2:deep` arm also proved all three remaining orbits directly at `depth = 0` (`nG = 0`: `1,029`, `3,051`, and `7,580` nodes respectively); the portfolio selector retained the strictly smaller-node certificate for each orbit (`results/certify_4_r7_p2.jsonl`).
- **Why Round 6 `p2` missed them (`negative search` / engineering):** Round 6's driver used `--prefer-refute`, `t_budget = 85 s`, small `w_budget`, and single-seed `S`. Round 7's `certify_4_hybrids_r7.py` added 5-restart minimum-`(nodes, |S|)` seeding (`best_seed_at_G`), tighter `W` outer cuts (`w_budget = 24 s`, `max_wcuts = 160`), relaxed premature-split threshold (`early_s = 10..18` after Pass 1 revealed `s_added >= 5` was splitting prematurely at `depth = 0..9`), and a 6-core 2-arm portfolio. All 6/6 Pass 2 arms closed cleanly in `105.0 s` wall time.
- **Integer conditioning (`exact`):** Across all `6,060` `P`-leaves (`2,880` globally distinct dual matrices `M`: `286 + 485 + 295 = 1,066` from the three `nG = 0` orbits plus `1,814` distinct `(pid, gp)` combinations on `cab5_plus_6T [0, 1, 2, 6, 7, 9]`; `4,586 = 1,066 + 3,520` verifier PD evaluations counting cached base `M` plus uncached `G`-split leaf checks), every matrix passed exact integer `6×6` real symmetric Bareiss positive-definiteness (`[[A, -3B], [3B, 3A]] > 0` for `M = A + i sqrt(3) B`) with maximum entry bit-length **`15`** (`|entry| < 32,768`).

---

## 3. Non-Maximal State Probe Receipt (`numerical`)

Before certification, `probe_4_hybrids_r7.py` probed `I_3 / 3` plus `12` distinct verified extreme non-maximal vertices `G ∈ W(MC)` per orbit (`52` states total, `48` non-maximal) using exact complete `MC` (`comp = True`) on all 4 orbits (`results/nonmax_probes_4_r7.json`, `89.619 s`):

| Family (`tag`) | `titov` | `nr / nl` | `n_binding` | `msp_w` | `span_full` | `span_vor` | `max ‖G - I/3‖_F` | Cliques (`K+1`) | `\|S\|` range | `nodes` range | Excluded | Alarms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | ---: | ---: |
| `cab5_plus_2T` | `[6, 9]` | `22 / 103` | 53 | 0.12450 | 0.12523 | 0.12523 | 0.091416 | 2 | `[7, 13]` | `[0, 14]` | `13 / 13` | 0 |
| `cab5_plus_5T` | `[0, 1, 2, 6, 9]` | `26 / 111` | 42 | 0.15653 | 0.17801 | 0.17768 | 0.121180 | 0 | `[9, 12]` | `[5, 589]` | `13 / 13` | 0 |
| `cab5_plus_6T` | `[0, 1, 2, 6, 7, 8]` | `27 / 120` | 32 | 0.17125 | 0.19212 | 0.15244 | 0.117840 | 0 | `[9, 23]` | `[8, 150]` | `13 / 13` | 0 |
| `cab5_plus_6T` | `[0, 1, 2, 6, 7, 9]` | `27 / 120` | 34 | 0.19231 | 0.18361 | 0.18007 | 0.112895 | 0 | `[10, 22]` | `[5, 119]` | `13 / 13` | 0 |

All `52 / 52` verified states (`48 / 48` non-maximal) were excluded with `0` alarms (subsequently superseded by the unconditional `exact` all-state proofs in Section 2).

---

## 4. Cumulative 20-Family Reconciliation & Downward Monotonicity (`exact`)

Reconciled against frozen `round5/lib8to11/results/hybrid_e57_titov.jsonl` (`279` orbits, `12,797` direct configs, `20` families), frozen `round5/lib8to11/certs/hybrid_e57_titov_exact.json.gz` (`132` orbits, `6,478` configs), and frozen `round6/lib8to11/certs/hybrid_e57_titov_r6_s01.json.gz` (`143` orbits, `6,205` configs) by `reconcile_hybrids_r7.py` (`results/reconciliation_hybrids_r7.json`):

| Family | R5 orbs (cfgs) | R6 orbs (cfgs) | R7 orbs (cfgs) | Cumulative / Total | Status |
| --- | ---: | ---: | ---: | ---: | --- |
| `10T_plus_1E` | 35 (1,452) | 0 (0) | 0 (0) | `35/35` (`1,452/1,452`) | `100%` |
| `4MUB_plus_3T` | 0 (0) | 9 (220) | 0 (0) | `9/9` (`220/220`) | `100%` |
| `4MUB_plus_4T` | 0 (0) | 12 (414) | 0 (0) | `12/12` (`414/414`) | `100%` |
| `4MUB_plus_5T` | 0 (0) | 12 (531) | 0 (0) | `12/12` (`531/531`) | `100%` |
| `4MUB_plus_6T` | 0 (0) | 12 (516) | 0 (0) | `12/12` (`516/516`) | `100%` |
| `4MUB_plus_7T` | 0 (0) | 12 (513) | 0 (0) | `12/12` (`513/513`) | `100%` |
| `5of9_plus_2T_m7` | 0 (0) | 10 (594) | 0 (0) | `10/10` (`594/594`) | `100%` |
| `6of9_plus_2T_m8` | 0 (0) | 7 (198) | 0 (0) | `7/7` (`198/198`) | `100%` |
| `7of9_plus_1T_m8` | 0 (0) | 10 (432) | 0 (0) | `10/10` (`432/432`) | `100%` |
| `8of9_plus_1T` | 4 (108) | 0 (0) | 0 (0) | `4/4` (`108/108`) | `100%` |
| `8of9_plus_2T` | 0 (0) | 12 (594) | 0 (0) | `12/12` (`594/594`) | `100%` |
| `8of9_plus_3T` | 0 (0) | 12 (684) | 0 (0) | `12/12` (`684/684`) | `100%` |
| `9T_plus_1E` | 87 (4,840) | 0 (0) | 0 (0) | `87/87` (`4,840/4,840`) | `100%` |
| **`cab5_plus_2T`** | 0 (0) | 6 (171) | **1 (27)** | **`7/7` (`198/198`)** | **`100%`** |
| `cab5_plus_3T` | 0 (0) | 8 (381) | 0 (0) | `8/8` (`381/381`) | `100%` |
| `cab5_plus_4T` | 0 (0) | 8 (351) | 0 (0) | `8/8` (`351/351`) | `100%` |
| **`cab5_plus_5T`** | 0 (0) | 7 (360) | **1 (27)** | **`8/8` (`387/387`)** | **`100%`** |
| **`cab5_plus_6T`** | 0 (0) | 6 (246) | **2 (60)** | **`8/8` (`306/306`)** | **`100%`** |
| `nine_plus_1T` | 2 (12) | 0 (0) | 0 (0) | `2/2` (`12/12`) | `100%` |
| `nine_plus_2T` | 4 (66) | 0 (0) | 0 (0) | `4/4` (`66/66`) | `100%` |
| **Total (20 families)** | **132 (6,478)** | **143 (6,205)** | **4 (114)** | **`279/279` (`12,797/12,797`)** | **`20/20`** |

**Downward-monotonicity boundary counts (`exact`, strictly separated):**
- **Mixed hybrids (`bases` and `titov` both nonempty), `min ≥ 5` (`m = 11 → 10 → 9`):** `m = 9: 39,195` (`+1,680`), `m = 10: 14,443` (`+480`), `m = 11: 3,021` (`+60`); total **`56,659`** (`+2,220` vs `54,439` after Round 6).
- **Pure-E57 boundary (`titov = []`), `min ≥ 5`:** `1` (`m = 9: 1`, `m = 10: 0`, `m = 11: 0`; unchanged).
- **Pure-Titov boundary (`bases = []`), `min ≥ 5`:** `286` (`m = 9: 220`, `m = 10: 66`, `m = 11: 0`; unchanged).
- **Mixed `empty_W` downward counts:** `m = 7: 22,512`, `m = 8: 17,886`, `m = 9: 10,881`, `m = 10: 4,800`, `m = 11: 1,269`.
- **Direct + `empty_W` mixed configurations at `m = 7, 8`:** `m = 7` (`min ≥ 7`, `K = 6`): **`22,930`**; `m = 8` (`min ≥ 6`, `K = 5`): **`18,849`**.

---

## 5. Exact Independent Verification & Negative Controls

All verification runs inside the sandbox on stock macOS `python3 -B` (Python 3.9.6, stdlib only, zero repo/third-party imports, assertions enabled):

```bash
bash pc1816-unrestricted-5x8/round7/hybrids/verify_all.sh
```

`verify_all.sh` executes five sequential gates:
1. `shasum -a 256 -c SHA256SUMS` over every deliverable in `round7/hybrids/`.
2. Rejects both `python3 -O -B` and `PYTHONOPTIMIZE=1 python3 -B` on all `3/3` stdlib scripts (`verify_hybrids_zsqrt3_r7.py`, `independent_verify_hybrids_zw_r7.py`, `reconcile_hybrids_r7.py`).
3. Primary `Z[sqrt(-3)]` Sylvester verifier (`verify_hybrids_zsqrt3_r7.py --selftest`): independently constructs E57 (`57` rays, `22` bases with exact `I_3` check, `489` special lines), Titov-12 (`12` POVMs with exact `Q(sqrt(-3))` `I_3` check), `G432` (`432`), and `Stab(Titov-12)` (`108`); rejects duplicate JSON keys, `NaN`/`Infinity`, `bool`/`float`/`None`, unknown keys, unreferenced prunes, `K != floor(44 / m)`, and cross-shard duplicates; runs **`93 / 93` hostile & boundary negative controls** (including Sylvester boundary singular matrices, JSON parser hardening, `empty_W`, `clique`, `tree`, Voronoi, **depth-1 and depth-2 multi-level `G`-split** mutations & sibling scope leaks, and bundle/cross-shard checks).
4. Zero-shared-import `Z[omega]/Q(omega)` explicit `3×3` Hermitian `LDL^dag` verifier (`independent_verify_hybrids_zw_r7.py`): independently checks the entire shard in Eisenstein integers (`omega^2 + omega + 1 = 0`) with strict duplicate-key & `NaN`/`Infinity` rejection.
5. Standalone reconciler (`reconcile_hybrids_r7.py`): verifies size caps (`1,236,331 B ≤ 10,485,760 B`), explicit `K == 44 // m` on all `279` entries across R5/R6/R7, exact pairwise disjointness, `279/279` (`12,797/12,797`, `20/20`), downward monotonicity, and exact match to `results/reconciliation_hybrids_r7.json` and `results/nonmax_probes_4_r7.json`.

---

## 6. File Inventory (`round7/hybrids/`)

- `certs/hybrid_e57_titov_r7_s01.json.gz` (`1,236,331 B`) — Exact `Z[sqrt(-3)]` all-state certificate bundle for all 4 final orbits (`114` direct configs, `8,138` tree nodes, `1` `G`-split).
- `verify_hybrids_zsqrt3_r7.py` — Standalone stdlib `Z[sqrt(-3)]` Sylvester verifier + `93`-case `--selftest`.
- `independent_verify_hybrids_zw_r7.py` — Independent zero-shared-import stdlib `Z[omega]/Q(omega)` `LDL^dag` verifier.
- `reconcile_hybrids_r7.py` — Standalone stdlib cumulative R5+R6+R7 reconciler.
- `verify_all.sh` — Executable end-to-end replay harness (5 gates).
- `probe_4_hybrids_r7.py` — Pre-certification non-maximal `G ∈ W(MC)` probe script (imports frozen R4–R6 solvers read-only).
- `certify_4_hybrids_r7.py` — Dedicated Round 7 hybrid certifier with multi-restart seeding, curved-`W` subbox pruning, multi-level `G`-splitting, and portfolio mode (imports frozen R4–R6 solvers read-only).
- `results/nonmax_probes_4_r7.json` — Archived 52-state (`48` non-max) probe receipt (`0` alarms).
- `results/certify_4_r7_p1.jsonl`, `results/certify_4_r7_p2.jsonl` — Solver run logs (`p1` and 6-core `p2` portfolio).
- `results/reconciliation_hybrids_r7.json` — Exact machine-checked reconciliation receipt.
- `REPORT.md`, `SHA256SUMS` — This report and SHA-256 manifest of all `12` deliverable files.
