# PC-1816 Round 11 — Line 4 (`proj13_pilot`): 300-Pattern Interior Cost Pilot, Rigorous Extrapolation & Exact Alice $A$-$A$ Sharing Census

**Scope:** Projective-both-sides two-qutrit zero-error nonlocal games at $|\Phi_3\rangle$ for $5\times 8$ (product $40$) and $6\times 7$ (product $42$) vs. Cabello's record $5\times 9 = 45$ ($R = |A \cup B^*| = 33$, `[literature]`). Global existence of a `< 45` two-qutrit game remains **OPEN**.

**Verdict (`GO / NO-GO` Engineering Decision):** **UNAMBIGUOUS `NO-GO`** on brute-force pattern-by-pattern SAT+CEGAR enumeration of the full projective 13-basis universe:
1. Even on the $A$-$A$-disjoint ($k_{AA}=0$) slice alone ($46,364$ open canonical $E$-matrices across $5\times 8$ and $6\times 7$), **`71.1%` ($5\times 8$) and `75.0%` ($6\times 7$)** of the open population hit the `15 s` timeout, and **`20 / 20` (`100%`)** of tested timeouts remain open past **`60 s`** — putting the empirical floor at **`>= 574` CPU-hours** (`1,258–14,173` CPU-hours under heavy-tail sensitivity) and **`0.13–1.16+ TB`** of compressed LRAT proofs (`[numerical]`/`[negative search]`).
2. Relaxing Alice-Alice disjointness ($k_{AA} \ge 1$) inflates the exact canonical $C_4$-free shared-ray skeleton universe by **`396.7×`** for $5\times 8$ (**`8,424,193`** skeletons) and **`3,464.9×`** for $6\times 7$ (**`87,754,296`** skeletons) — **`96,178,489`** canonical $k_{AA}\ge 1$ skeletons total (`[exact]`). Although individual $k_{AA}\ge 1$ skeletons are ~15× easier per pattern (`95%` pure-combinatorial `UNSAT` in `0.66–1.04 s` mean), enumerating them pattern-by-pattern would still exceed `26,900+` CPU-hours; instead, $A$-$A$-sharing closures should be proved at the **hypergraph ($\mathcal{H}_A$) level** (only $19$ types for $m=5$, $49$ for $m=6$), as demonstrated by **Theorem R11-B1** (`73,853` skeletons closed in 3 lines!).
3. **Zero survivors (`0 / 300` Part A + `0 / 60` Part B = `0 / 360` patterns survived)** across all `152` collapse-safe pure-orthogonality $\mathbb{C}^3$ cores + in-loop `M_lp` / `M_sdp` / `regamma_sdp` (`[negative search]`).

---

## 1. Part A — Stratified 300-Pattern Interior Cost Pilot & Extrapolation (`[numerical]` / `[negative search]` + `[exact]` Artifacts)

**Sampling design (`seed = 2026120911`):** Every unclosed canonical $(d, S_{AB})$ stratum from Round 10 (`65` open strata totaling $N = 21,121$ in $5\times 8$; `70` open strata totaling $N = 25,243$ in $6\times 7$) received $n_h \ge 1$ (guaranteeing strictly positive inclusion probability $\pi_h = n_h / N_h > 0$ for unbiased Horvitz–Thompson estimation), with remaining draws allocated proportionally by Hamilton largest-remainder apportionment to total **`150` $5\times 8$ + `150` $6\times 7$ = `300` patterns**.

**Solver pool:** All **`152`** collapse-safe pure-orthogonality exact $\mathbb{C}^3$ cores in the repository (`65` R4 + `3` R5 + `6` R9 + `78` R10; the remaining `12` of the `164` total repo cores are Round 6 strict-distinctness `distinct_sos` cores, which are excluded to preserve unconditional soundness under arbitrary $B$-$B$ sharing outside $A$), plus in-loop exact `M_lp`, `M_sdp`, `regamma_sdp`, and complex LM survivor check. Main cap = `15.0 s`; right-tail sub-pilot on `20` timeouts (`10` $5\times 8$ + `10` $6\times 7$) at `60.0 s`. Empirical gzipped LRAT storage ratio calibrated directly from `67` compiled pilot proofs: **`86.17 B / conflict`**.

### 1.1. Horvitz–Thompson & 10,000-Replicate Stratified Bootstrap Extrapolation (`[numerical]`)

| Quantity | $5\times 8$ ($N_{\text{open}} = 21,121$, $n=150$) | $6\times 7$ ($N_{\text{open}} = 25,243$, $n=150$) | Combined ($N_{\text{open}} = 46,364$, $n=300$) |
|---|---:|---:|---:|
| Raw pilot verdicts (`pure / CEGAR / TO / surv`) | `28 / 15 / 107 / 0` | `24 / 15 / 111 / 0` | `52 / 30 / 218 / 0` |
| HT-weighted timeout fraction (`15 s` cap) | **`71.11%`** (`15,019` mats) | **`75.00%`** (`18,933` mats) | **`73.23%`** (`33,952` mats) |
| `60 s` sub-pilot closures (`15 s -> 60 s`) | **`0 / 10`** (`100%` still TO) | **`0 / 10`** (`100%` still TO) | **`0 / 20`** (`100%` still TO) |
| **Hard Lower Bound (`1×` at `15 s` cap):** CPU-hr (HT ± SE) | `67.38 ± 1.87` hr | `81.87 ± 1.38` hr | **`149.25` CPU-hr** |
| Hard Lower Bound Bootstrap `median / P90 / P99` | `67.4 / 69.6 / 71.2` hr | `81.9 / 83.4 / 84.6` hr | `149.3 / 153.0 / 155.8` hr |
| **Observed `60 s` Floor (`4×`, `20/20` still open past `60 s`):** CPU-hr | **`255.38` CPU-hr** (`63.9` 4-core wall-hr) | **`318.82` CPU-hr** (`79.7` 4-core wall-hr) | **`574.20` CPU-hr** (`143.6` 4-core wall-hr) |
| Heavy-tail `20×` (`300 s` mean on TO): CPU-hr (`P90 / P99`) | `1,258` (`1,298 / 1,331`) hr | `1,583` (`1,621 / 1,654`) hr | **`2,841` CPU-hr** (`710` 4-core wall-hr) |
| Heavy-tail Pareto `100×` (`1,500 s` mean on TO): CPU-hr | `6,271` (`P99: 6,627`) hr | `7,901` (`P99: 8,262`) hr | **`14,173` CPU-hr** (`3,543` 4-core wall-hr) |
| Estimated compressed LRAT storage (`1×` LB / `10×` TO) | `73.8 GB` / `666.2 GB` | `57.9 GB` / `496.2 GB` | **`131.8 GB` / `1,162.5 GB`** |

### 1.2. Difficulty Profile by Identical-Basis Count $d$ (`[numerical]`)

| $d$ | $5\times 8$ $N_{\text{open}}$ ($n$) | $5\times 8$ HT Timeout % | $5\times 8$ Mean Wall | $6\times 7$ $N_{\text{open}}$ ($n$) | $6\times 7$ HT Timeout % | $6\times 7$ Mean Wall |
|---:|---:|---:|---:|---:|---:|---:|
| `0` | `3,783` (`29`) | **`100.0%`** | `15.06 s` | `5,955` (`35`) | **`99.0%`** | `14.88 s` |
| `1` | `7,891` (`46`) | **`91.9%`** | `14.15 s` | `10,233` (`49`) | **`91.3%`** | `13.50 s` |
| `2` | `6,457` (`41`) | `54.8%` | `10.75 s` | `6,662` (`36`) | `48.8%` | `8.93 s` |
| `3` | `2,529` (`22`) | `17.4%` | `6.16 s` | `2,069` (`19`) | `19.7%` | `7.21 s` |
| `4` | `459` (`10`) | `2.0%` | `6.11 s` | `315` (`8`) | `10.2%` | `7.83 s` |
| `5` | `2` (`2`) | `0.0%` | `5.89 s` | `9` (`3`) | `33.3%` | `10.44 s` |

The computational wall is concentrated squarely in **`d = 0` and `d = 1`** (`11,674` matrices in $5\times 8$ and `16,188` in $6\times 7$, where `91%–100%` time out past `15 s` and `100%` of tested timeouts exceed `60 s`), while **`d >= 3`** is largely tractable (`0%–20%` timeout rate).

### 1.3. Exact Artifacts Harvested in Part A (`[exact]`)
- **`proofs/pilot_verified_subset.bundle.json.gz`** (`3.36 MB`): **`20`** newly closed interior pilot $E$-matrices (`10` $5\times 8$ + `10` $6\times 7$), verified end-to-end via **`65,059` pure-RUP LRAT steps + `534` verified lazy pure-orth core lemmas**.
- **`certs/r11_pilot_mlp_001..059_*.json`**: **`59`** newly harvested minimal exact zero-float `M_lp` pure-orthogonality $\mathbb{C}^3$ cores (every one independently Farkas-verified zero-float with `0` homomorphisms into Cabello $5\times 9$).

---

## 2. Part B — Exact Canonical Census & Pilot of Alice $A$-$A$ Ray-Sharing Patterns (`k_AA >= 1`)

### 2.1. Exact Structural Theorems (`[exact]`)
1. **$C_4$-Free Alice Hypergraph Classification:** Distinct Alice ONBs $\mathcal{H}_A = (V_A, \{A_0,\dots,A_{m-1}\})$ form a linear $3$-uniform hypergraph ($|A_x \cap A_{x'}| \le 1$, $R_A = |V_A| = 3m - k_{AA}$) whose collinearity graph $G(\mathcal{H}_A)$ is $C_4$-free (ruling out $3$-cycles and $4$-cycles of distinct shared rays, while permitting $5$-cycles / $6$-cycles). Up to $S_m \times S_{R_A}$, there are **exactly `20` canonical $C_4$-free Alice hypergraphs for $m = 5$ (`19` with $k_{AA} \ge 1$)** and **exactly `50` for $m = 6$ (`49` with $k_{AA} \ge 1$)**.
2. **Exact Bob-Skeleton Compatibility (`[exact]`):** If two distinct Alice bases $A_x, A_{x'}$ share ray $s$, then no private ray of $A_x$ can be orthogonal to any private ray of $A_{x'}$ (else $\{s, a_1, a_2\}$ is an ONB forcing $A_x = A_{x'}$). Thus a non-identical Bob basis $B_y$ ($y \ge d$) selects `0..3` pairwise-compatible Alice entities (shared rays $s \in S(\mathcal{H}_A)$ or private-ray slots `priv(x)`), with disjoint Alice-basis pairs occurring at most once across distinct Bob columns ($K_{2,2}$-freeness).
3. **Theorem R11-B1 (Universal $(m-1)$-Star No-Go, `[exact]`):** *In any projective two-qutrit zero-error game at $|\Phi_3\rangle$ with any $n \ge 1$, every ray $r_0 \in \mathbb{C}^3$ belongs to at most $m - 2$ Alice bases ($\max_r \deg_{\mathcal{H}_A}(r) \le m - 2$).* Proof: Any two rays $\{r_0, v\}$ cover all 3 rays of an ONB $B_y$ iff $r_0 \perp v$ (verified exhaustively over all $\{0..6\}^2$ orth-bitmasks); hence if $r_0 \in A_0 \cap \dots \cap A_{m-2}$, killing $(r_0,\dots,r_0, A_{m-1}[a])$ for $a=0,1,2$ forces $r_0 \perp A_{m-1}[0], A_{m-1}[1], A_{m-1}[2]$, contradicting $r_0 \neq 0$. This immediately eliminates **`3` of `19`** $m=5$ types (**`47,875`** skeletons) and **`3` of `49`** $m=6$ types (**`25,978`** skeletons) unconditionally!

### 2.2. Complete Exact Burnside/Pólya Canonical Census (`[exact]`, independently re-verified in stdlib Python!)

| $k_{AA}$ | $5\times 8$ #$H_A$ | $5\times 8$ Exact Canonical Skeletons | $6\times 7$ #$H_A$ | $6\times 7$ Exact Canonical Skeletons |
|---:|---:|---:|---:|---:|
| `0` (R10 disjoint) | `1` | `21,238` | `1` | `25,327` |
| `1` | `1` | `262,614` | `1` | `424,980` |
| `2` | `3` | `1,331,120` | `3` | `3,230,723` |
| `3` | `6` | `3,249,802` | `7` | `13,458,830` |
| `4` | `8` | `3,304,470` | `15` | `30,803,110` |
| `5` | `1` | `276,187` | `20` | `33,014,020` |
| `6` | — | — | `3` | `6,822,633` |
| **Subtotal $k_{AA} \ge 1$** | **`19`** | **`8,424,193`** (`396.7×` vs $k_{AA}=0$) | **`49`** | **`87,754,296`** (`3,464.9×` vs $k_{AA}=0$) |
| **Grand Total ($k_{AA} \ge 0$)** | **`20`** | **`8,445,431`** | **`50`** | **`87,779,623`** |
| **Closed by Thm R11-B1 (`[exact]`)** | **`3` $H_A$** | **`47,875`** (`H_A#10, 16, 18`) | **`3` $H_A$** | **`25,978`** (`H_A#26, 44, 46`) |

Full per-$H_A$ and per-$(d, R_{\text{noBB}})$ exact counts are in [`results/aa_sharing_census_r11.json`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/proj13_pilot/results/aa_sharing_census_r11.json).

### 2.3. 60-Pattern $A$-$A$-Sharing Pilot & Boundary LRAT Closures (`[negative search]` + `[exact]`)
Across `60` sampled non-trivial $k_{AA} \ge 1$ skeletons (`30` $5\times 8$ + `30` $6\times 7$, `15 s` cap, all `152` collapse-safe cores):
- **$5\times 8$ ($k_{AA} \ge 1$):** **`29 / 30` `UNSAT_pure_SAT`**, `1 / 30` `TIMEOUT` (**`3.33%` timeout**, mean **`0.66 s`**, mean `26,587` conflicts), **`0` survivors**!
- **$6\times 7$ ($k_{AA} \ge 1$):** **`28 / 30` `UNSAT_pure_SAT`**, `2 / 30` `TIMEOUT` (**`6.67%` timeout**, mean **`1.04 s`**, mean `38,336` conflicts), **`0` survivors**!
- **Exact LRAT boundary bundle (`proofs/aa_sharing_boundary.bundle.json.gz`, `147 KB`, `[exact]`):** `12` $A$-$A$-sharing skeletons verified pure-RUP UNSAT (`4,798` LRAT steps).
- **Takeaway:** Individual $k_{AA} \ge 1$ skeletons are ~15× easier per pattern than $k_{AA}=0$ (95% die pure-combinatorially from shared-ray word collapse + zero cross-orthogonality between ray-sharing Alice bases + plane lemma), confirming that $A$-$A$-sharing should be attacked via **19/49 hypergraph-level encodings**, never by enumerating `96.18M` individual Bob skeletons.

---

## 3. Exact Verification Commands & Manifest

Sandboxed verification (stock macOS `/usr/bin/python3 -B`, Python 3.9.6 stdlib only, AST 0-float & 0-`and False`, CLI `-O`/`PYTHONOPTIMIZE=1`/`--bogus` & tree hygiene guards, `42/42` non-vacuous hostile controls):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/proj13_pilot
bash verify_all.sh
```
Files: `REPORT.md`, `verify_proj13_pilot_r11.py`, `verify_all.sh`, `SHA256SUMS`, `run_pilot_partA_r11.py`, `run_partB_aa_census_and_pilot_r11.py`, `certs/r11_pilot_mlp_001..059_*.json` (`59` exact `M_lp` cores), `proofs/{pilot_verified_subset,aa_sharing_boundary}.bundle.json.gz`, `results/{pilot_partA_r11,aa_sharing_census_r11,aa_sharing_pilot_r11}.json`.
