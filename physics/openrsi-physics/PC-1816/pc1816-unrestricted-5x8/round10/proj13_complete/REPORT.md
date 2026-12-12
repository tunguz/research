# PC-1816 Round 10 — Track 2 (`proj13_complete`): Complete $5\times 8$ $A_0$-Star Closure & Stratified Canonical $E$-Matrix Enumeration

**Scope & Question:** Projective-both-sides two-qutrit zero-error nonlocal games at the maximally entangled state $|\Phi_3\rangle$ for question shapes $5\times 8$ (product $40$) and $6\times 7$ (product $42$), vs. Cabello's record $5\times 9 = 45$ with $R = |A \cup B^*| = 33$ distinct rays (`[literature]`). Global existence of a two-qutrit zero-error nonlocal game with $|X|\cdot|Y| < 45$ remains **OPEN**.

**Conventions:**
- $R = |A \cup B^*|$ is the number of distinct rays across Alice's $m$ orthonormal bases $A_0,\dots,A_{m-1}$ and Bob's $n$ distinct conjugated bases $B^*_0,\dots,B^*_{n-1}$.
- $d = |\{A_0,\dots,A_{m-1}\} \cap \{B^*_0,\dots,B^*_{n-1}\}|$ is the number of identical cross-party bases; $E_{x,y} = |A_x \cap B^*_y| \in \{0, 1, 3\}$ and $S_{AB} = \sum_{x,y} E_{x,y}$.
- Every claim below is explicitly tagged `[exact]`, `[negative search]`, or `[literature]`. All `[exact]` theorems are independently re-verified from scratch with **zero float arithmetic** and **zero external solver trust** by stock `/usr/bin/python3 -B` (Python 3.9.6, stdlib only) inside the sandbox via `bash verify_all.sh`.

---

## 1. Headline Results

1. **Theorem R10-T1 — Complete $10 / 10 = 100\%$ Unconditional Closure of the $5\times 8$ $A_0$-Star Family (`[exact]`):**
   There exists **no** projective two-qutrit zero-error nonlocal game at $|\Phi_3\rangle$ with $|X|=5$ Alice ONBs $A_0,\dots,A_4$ and $|Y|=8$ distinct Bob ONBs $B_0,\dots,B_7$ such that $E_{0,y} = 1$ for all $y \in \{0,\dots,7\}$ and $E_{x,y} = 0$ for all $x \in \{1,\dots,4\}, y \in \{0,\dots,7\}$ — **unconditionally** across:
   - all **$10 / 10$** partitions $(c_0, c_1, c_2)$ of $B_0,\dots,B_7$ onto $A_0[0..2]$,
   - all orthogonality profiles $n = (n_0, n_1, n_2)$ between $A_1,\dots,A_4$ and $A_0$ (including sharing $A_0[p^*]$ whenever $c_{p^*}=0$),
   - **arbitrary ray sharing among $A_1,\dots,A_4$**, and **arbitrary ray sharing among $B_0,\dots,B_7$ outside $A_0$**!
   - **Key geometric lemma (`[exact]`):** Because all $B_y$ in the same $A_0$-group $p$ are distinct ONBs containing $A_0[p]$, their $2 c_p$ private rays $\{B_y[1], B_y[2]\}$ are pairwise distinct rays in the 2D plane $A_0[p]^\perp \subset \mathbb{C}^3$; hence any vector orthogonal to two of them must be proportional to $A_0[p]$ (impossible for $A_x[a]$ since $E_{x,y}=0$), giving the exact 2-literal clause $\neg Z[x,a,y_1,b_1] \lor \neg Z[x,a,y_2,b_2]$.
   - **`9 / 10` partitions** `(8,0,0), (7,1,0), (6,2,0), (6,1,1), (5,3,0), (5,2,1), (4,4,0), (4,3,1), (4,2,2)`: pure-combinatorial `UNSAT`, certified by `proofs/a0star_9pure.bundle.json.gz` ($58,782$ pure-RUP LRAT steps, $3.24\text{ MB}$).
   - **`1 / 10` partition `(3,3,2)`**: closed unconditionally across all $n$ via collapse-safe pure-orthogonality `M_lp` core CEGAR ($104$ models, $13$ newly harvested zero-float `M_lp` cores + $1$ frozen Round 4 core `r4_5x8_a0_star_R31_mlp_m1.json`, trimmed to $103$ actively-used lazy core lemmas), certified by `proofs/a0star_332_uncond.bundle.json.gz` ($126,525$ pure-RUP LRAT steps, $10.65\text{ MB}$).

2. **Exact Canonical $A$-$A$-Disjoint $K_{2,2}$-Free Universe Census (`[exact]`):**
   Independently enumerated from scratch in pure stdlib Python modulo $(S_d \times S_{m-d}) \times S_{n-d}$:
   - **$5\times 8$ ($d = 0..5$, $A$-$A$-disjoint):** exactly **$21,238$** canonical $E$-matrices (`d=0: 3,789`, `d=1: 7,904`, `d=2: 6,460`, `d=3: 2,535`, `d=4: 500`, `d=5: 50`).
   - **$6\times 7$ ($d = 0..6$, $A$-$A$-disjoint):** exactly **$25,327$** canonical $E$-matrices (`d=0: 5,962`, `d=1: 10,235`, `d=2: 6,666`, `d=3: 2,072`, `d=4: 349`, `d=5: 39`, `d=6: 4`).

3. **Theorems R10-T2 & R10-T3 — Strict Upper-$S_{AB}$ Boundary Tightening Across EVERY $d$ (`[exact]`):**
   Using the exact $E$-matrix SAT encoder (encoding **all** ray assignments $a_{x,y} \in \{0,1,2\}$ and allowing **arbitrary $B$-$B$ ray sharing outside $A$**) + the universal $A_x[a_0]^\perp$ plane lemma + `Aut(E) × S_3^m` lex-leader + collapse-safe pure-orthogonality core CEGAR, we closed **`24` complete $(m, n, d, S_{AB})$ strata (`191` canonical $E$-matrices = `111` in $5\times 8$ + `80` in $6\times 7$)** with self-contained pure-RUP LRAT + verified lazy core lemma bundles (`515,564` LRAT steps, `744` lazy core lemmas, `22.25 MB` gzipped). Combined with Round 9 Theorems T1 & T3 (`6` in $5\times 8$, `4` in $6\times 7$), **every maximum-$S_{AB}$ Zarankiewicz boundary for every $d$ is strictly tightened**:
   - **$5\times 8$ (`117 / 21,238` canonical $E$-matrices closed `[exact]`):**
     - $d=0$: $3 \le S_{AB} \le 16$ (closes $S_{AB}=17$ `1/1`, plus R9-T1 $S_{AB}\le 2$ `5/5`)
     - $d=1$: $4 \le S_{AB} \le 17$ (closes $S_{AB}=18$ `12/12`, plus R9-T1 $S_{AB}=3$ `1/1`)
     - $d=2$: $S_{AB} \le 19$ (closes $S_{AB}=20$ `3/3`)
     - $d=3$: $S_{AB} \le 20$ (closes $S_{AB}=21$ `6/6`)
     - $d=4$: $S_{AB} \le 20$ (closes $S_{AB}\in\{21,22\}$ `41/41`)
     - $d=5$: $S_{AB} \le 16$ (closes $S_{AB}\in\{17..23\}$ `48/48`)
   - **$6\times 7$ (`84 / 25,327` canonical $E$-matrices closed `[exact]`):**
     - $d=0$: $S_{AB} \le 16$ (closes $S_{AB}\in\{17,18\}$ `7/7`)
     - $d=1$: $S_{AB} \le 18$ (closes $S_{AB}=19$ `2/2`)
     - $d=2$: $S_{AB} \le 19$ (closes $S_{AB}=20$ `4/4`)
     - $d=3$: $S_{AB} \le 20$ (closes $S_{AB}=21$ `3/3`)
     - $d=4$: $S_{AB} \le 19$ (closes $S_{AB}\in\{20,21\}$ `34/34`)
     - $d=5$: $S_{AB} \le 17$ (closes $S_{AB}\in\{18..21\}$ `30/30`)
     - $d=6$: impossible (R9-T3 `4/4` $\implies d \le 5$)
   - **Harvested exact zero-float `M_lp` core library:** **`78`** new minimal exact `M_lp` cores (`13` from $A_0$-star `(3,3,2)` + `65` from $E$-matrix strata) saved in `certs/r10_*.json`, every one independently verified zero-float and confirmed to have `0` homomorphisms into Cabello $5\times 9$.

4. **Positive Control (`[exact]`):** Cabello's exact $\mathbb{Z}[\omega]$ $5\times 9 = 45$ game ($R=33, E=78$, $0/243$ surviving words, drop-$B_0$ negative control $8/243$) satisfies **100%** of all clauses of **both** our unconditional $A_0$-star CNF ($9,952$ clauses, incl. $A_0[p]^\perp$ plane lemma & `Aut(S)` lex-leader) and our $E$-matrix CNF ($72,790$ clauses, incl. $C_4$-free, universal plane lemma & `Aut(E)` lex-leader).

5. **Goldilocks Frontier Sweep (`[negative search]`):** Budgeted CEGAR across $86$ deterministic canonical $E$-matrices spanning every unclosed $d=0$ Goldilocks stratum ($5\times 8$ $S_{AB} \in [3..16]$, $6\times 7$ $S_{AB} \in [0..16]$) tested $988$ SAT models: $563$ killed by pure-orth cores, $425$ killed by in-loop `M_lp`, $0$ SDP needed, **`0 / 988` survivors** (no `< 45` candidate found). Additional uncertified SAT/CEGAR closures observed during exploration (`5x8 d=5 S=15,16` `2/2`, `6x7 d=5 S=17` `6/6`, `5x8 d=4 S=20` `94/94`, `6x7 d=4 S=19` `75/75`, plus partial `5x8 d=0 S=16` `10/13` and `6x7 d=0 S=16` `43/59`) are explicitly marked **`OPEN`** (not `[exact]`) in the census table because their LRAT bundles were omitted to keep the verified proof footprint compact ($36.1\text{ MB}$ total, $< 40\text{ s}$ stdlib replay).

---

## 2. Complete `closed / total` Stratum Tables

### 2.1. $5\times 8$ $A_0$-Star Family (`[exact]`, unconditional across all $n$, arbitrary $A_1..A_4$ & $B$-$B$ sharing)

| Partition $(c_0,c_1,c_2)$ | Closed / Total | Status | Proof Type | LRAT Steps | Lazy Cores | Bundle |
|---|---:|---|---|---:|---:|---|
| `(8,0,0)` | `1 / 1` | `[exact]` | Pure-RUP | `49` | `0` | `proofs/a0star_9pure.bundle.json.gz` |
| `(7,1,0)` | `1 / 1` | `[exact]` | Pure-RUP | `138` | `0` | `proofs/a0star_9pure.bundle.json.gz` |
| `(6,2,0)` | `1 / 1` | `[exact]` | Pure-RUP | `797` | `0` | `proofs/a0star_9pure.bundle.json.gz` |
| `(6,1,1)` | `1 / 1` | `[exact]` | Pure-RUP | `557` | `0` | `proofs/a0star_9pure.bundle.json.gz` |
| `(5,3,0)` | `1 / 1` | `[exact]` | Pure-RUP | `2,140` | `0` | `proofs/a0star_9pure.bundle.json.gz` |
| `(5,2,1)` | `1 / 1` | `[exact]` | Pure-RUP | `4,582` | `0` | `proofs/a0star_9pure.bundle.json.gz` |
| `(4,4,0)` | `1 / 1` | `[exact]` | Pure-RUP | `4,250` | `0` | `proofs/a0star_9pure.bundle.json.gz` |
| `(4,3,1)` | `1 / 1` | `[exact]` | Pure-RUP | `11,490` | `0` | `proofs/a0star_9pure.bundle.json.gz` |
| `(4,2,2)` | `1 / 1` | `[exact]` | Pure-RUP | `34,779` | `0` | `proofs/a0star_9pure.bundle.json.gz` |
| `(3,3,2)` | `1 / 1` | `[exact]` | LRAT + `M_lp` | `126,525` | `103` | `proofs/a0star_332_uncond.bundle.json.gz` |
| **TOTAL $5\times 8$ $A_0$-Star** | **`10 / 10` (100%)** | **`[exact]`** | — | **`185,307`** | **`103`** | **`13.89 MB`** |

### 2.2. Complete $A$-$A$-Disjoint $K_{2,2}$-Free $E$-Matrix Universe (`5×8` and `6×7`, ALL $d$)

Full per-$(m,n,d,S_{AB})$ breakdown is in [`results/complete_strata_r10.json`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/proj13_complete/results/complete_strata_r10.json). Summary by `(shape, d)`:

| Shape | $d$ | Canonical $E$ Total | Closed `[exact]` (R10 + R9) | Exact Closed $S_{AB}$ Strata | Remaining Open $S_{AB}$ Range |
|---|---:|---:|---:|---|---|
| `5x8` | `0` | `3,789` | `6 / 3,789` (`1` R10 + `5` R9-T1) | `{0, 1, 2}` (R9), `{17}` (R10) | `3..16` (`3,783` matrices) |
| `5x8` | `1` | `7,904` | `13 / 7,904` (`12` R10 + `1` R9-T1) | `{3}` (R9), `{18}` (R10) | `4..17` (`7,891` matrices) |
| `5x8` | `2` | `6,460` | `3 / 6,460` (`3` R10) | `{20}` (R10) | `6..19` (`6,457` matrices) |
| `5x8` | `3` | `2,535` | `6 / 2,535` (`6` R10) | `{21}` (R10) | `9..20` (`2,529` matrices) |
| `5x8` | `4` | `500` | `41 / 500` (`41` R10) | `{21, 22}` (R10) | `12..20` (`459` matrices) |
| `5x8` | `5` | `50` | `48 / 50` (`48` R10) | `{17, 18, 19, 20, 21, 22, 23}` (R10) | `15..16` (`2` matrices) |
| **`5x8` ALL** | **`0..5`** | **`21,238`** | **`117 / 21,238`** (`111` R10 + `6` R9) | `14` R10 strata + `4` R9 strata | `21,121` matrices |
| `6x7` | `0` | `5,962` | `7 / 5,962` (`7` R10) | `{17, 18}` (R10) | `0..16` (`5,955` matrices) |
| `6x7` | `1` | `10,235` | `2 / 10,235` (`2` R10) | `{19}` (R10) | `3..18` (`10,233` matrices) |
| `6x7` | `2` | `6,666` | `4 / 6,666` (`4` R10) | `{20}` (R10) | `6..19` (`6,662` matrices) |
| `6x7` | `3` | `2,072` | `3 / 2,072` (`3` R10) | `{21}` (R10) | `9..20` (`2,069` matrices) |
| `6x7` | `4` | `349` | `34 / 349` (`34` R10) | `{20, 21}` (R10) | `12..19` (`315` matrices) |
| `6x7` | `5` | `39` | `30 / 39` (`30` R10) | `{18, 19, 20, 21}` (R10) | `15..17` (`9` matrices) |
| `6x7` | `6` | `4` | `4 / 4` (`4` R9-T3) | `{18, 19, 20, 21}` (R9-T3) | none (`0` matrices) |
| **`6x7` ALL** | **`0..6`** | **`25,327`** | **`84 / 25,327`** (`80` R10 + `4` R9) | `10` R10 strata + `4` R9 strata | `25,243` matrices |

### 2.3. All 24 Round 10 Certified Complete-Stratum Bundles (`[exact]`)

| Stratum Tag | Closed / Total | Pure / CEGAR | LRAT Steps | Lazy Core Lemmas | Bundle Size |
|---|---:|---:|---:|---:|---:|
| `5x8_d0_S17` | `1 / 1` | `0 / 1` | `5,420` | `48` | `233,325 B` |
| `5x8_d1_S18` | `12 / 12` | `0 / 12` | `32,762` | `428` | `1,323,010 B` |
| `5x8_d2_S20` | `3 / 3` | `0 / 3` | `3,723` | `12` | `95,368 B` |
| `5x8_d3_S21` | `6 / 6` | `6 / 0` | `3,742` | `0` | `81,640 B` |
| `5x8_d4_S22` | `6 / 6` | `6 / 0` | `2,109` | `0` | `38,619 B` |
| `5x8_d4_S21` | `35 / 35` | `35 / 0` | `19,237` | `0` | `430,912 B` |
| `5x8_d5_S23` | `1 / 1` | `1 / 0` | `236` | `0` | `4,191 B` |
| `5x8_d5_S22` | `6 / 6` | `6 / 0` | `2,288` | `0` | `48,978 B` |
| `5x8_d5_S21` | `11 / 11` | `11 / 0` | `12,006` | `0` | `292,052 B` |
| `5x8_d5_S20` | `12 / 12` | `12 / 0` | `20,012` | `0` | `523,573 B` |
| `5x8_d5_S19` | `9 / 9` | `9 / 0` | `34,141` | `0` | `1,216,543 B` |
| `5x8_d5_S18` | `6 / 6` | `6 / 0` | `53,612` | `0` | `2,709,471 B` |
| `5x8_d5_S17` | `3 / 3` | `3 / 0` | `76,118` | `0` | `5,379,469 B` |
| `6x7_d0_S18` | `1 / 1` | `0 / 1` | `2,828` | `39` | `100,234 B` |
| `6x7_d0_S17` | `6 / 6` | `0 / 6` | `23,176` | `213` | `852,454 B` |
| `6x7_d1_S19` | `2 / 2` | `0 / 2` | `1,487` | `4` | `53,247 B` |
| `6x7_d2_S20` | `4 / 4` | `4 / 0` | `2,287` | `0` | `54,843 B` |
| `6x7_d3_S21` | `3 / 3` | `3 / 0` | `956` | `0` | `18,324 B` |
| `6x7_d4_S21` | `4 / 4` | `4 / 0` | `1,876` | `0` | `40,384 B` |
| `6x7_d4_S20` | `30 / 30` | `30 / 0` | `34,316` | `0` | `828,922 B` |
| `6x7_d5_S21` | `4 / 4` | `4 / 0` | `2,757` | `0` | `64,275 B` |
| `6x7_d5_S20` | `7 / 7` | `7 / 0` | `14,252` | `0` | `354,138 B` |
| `6x7_d5_S19` | `11 / 11` | `11 / 0` | `52,366` | `0` | `1,634,699 B` |
| `6x7_d5_S18` | `8 / 8` | `8 / 0` | `113,857` | `0` | `5,867,677 B` |
| **TOTAL (24 strata)** | **`191 / 191`** | **`166 / 25`** | **`515,564`** | **`744`** | **`22,246,348 B`** |

---

## 3. Scope Limits & Open Frontier

1. **$s_{AA} \ge 1$ (Alice-Alice ray sharing):** Theorem R10-T1 ($5\times 8$ $A_0$-star) and Round 9 Theorems T1 & T3 hold **unconditionally** even with arbitrary $A$-$A$ ray sharing ($s_{AA} \ge 0$). The $21,238$ / $25,327$ canonical $E$-matrix census and Theorems R10-T2/T3 assume $A$-$A$ ray-disjointness ($s_{AA} = 0$) while allowing **arbitrary $B$-$B$ ray sharing outside $A$** and **all** ray assignments $a_{x,y} \in \{0,1,2\}$.
2. **Open Goldilocks interior:** $21,121$ canonical $E$-matrices in $5\times 8$ (concentrated in $d \in \{0..3\}$, $S_{AB} \in [3..16]$) and $25,243$ in $6\times 7$ (concentrated in $d \in \{0..3\}$, $S_{AB} \in [0..16]$) remain open (`OPEN`); bounded CEGAR across $86$ canonical representatives tested $988$ models with $0$ survivors (`[negative search]`).
3. **Non-projective / non-maximally-entangled states:** Out of scope for Track 2 (`proj13_complete`).

---

## 4. Exact Verification Commands & File Manifest

Sandboxed verification (stock macOS `/usr/bin/python3 -B`, Python 3.9.6, stdlib only, zero float literals, assertions enabled, `43/43` built-in hostile controls):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/proj13_complete
bash verify_all.sh
```
Generation scripts (run once using scientific Python venv + `/tmp/drup2lrat_r10` compiled from read-only `round6/proj13/drup2lrat.c`, binary deleted after generation):
- `enc_r10.py` — Deterministic CNF & canonical $E$-matrix enumerator.
- `gen_a0star_r10.py` — Cabello $5\times 9$ positive controls + Theorem R10-T1 (`10/10` $5\times 8$ $A_0$-star).
- `gen_complete_strata_r10.py` — 4-worker parallel exact stratum closure + Goldilocks frontier sweep.
- `verify_proj13_complete_r10.py`, `verify_all.sh`, `SHA256SUMS` — Standalone stdlib verifier & integrity manifest.
- `certs/r10_*.json` (`78` harvested zero-float `M_lp` cores), `proofs/*.bundle.json.gz` (`26` LRAT bundles, `36.1 MB`), `results/{control_cabello_r10,a0star_r10,complete_strata_r10}.json`.
