# PC-1816 Round 5 — Track 2 (`proj13`) Report

**Target:** Projective-both-sides (rank-1 orthonormal basis) two-qutrit pseudo-telepathy (PT) games at the maximally entangled state $|\Phi_3\rangle = \frac{1}{\sqrt{3}}\sum_{i=0}^2 |ii\rangle$, targeting question products below Cabello's record $5 \times 9 = 45$ (`R = 33` rays): chiefly $5 \times 8 = 40$ and $6 \times 7 = 42$.

**Global status:** Both $5 \times 8$ and $6 \times 7$ projective PT at $|\Phi_3\rangle$ remain **OPEN**. No new PT game was found; all exact lower bounds below hold strictly over $\mathbb{C}^3$ at $|\Phi_3\rangle$ with zero external solver trust, independently replayed in stock standard-library `python3 -B` (Python 3.9.6, assertions enabled, sandboxed).

**Claim labels used throughout:** `[exact]` (machine-checked in arbitrary-precision integer / $\mathbb{Z}[i]$ / $\mathbb{Z}[\omega]$ / hinted-RUP LRAT arithmetic by `verify_round5.py` with `-O` rejected), `[numerical]` (floating-point Levenberg–Marquardt optimization), `[negative search]` (time-limited SAT/CEGAR or sampled algebraic search — not an impossibility proof), `[literature]` (published prior result).

---

## 1. Headline Results

1. **Unconditional $\mathbb{C}^3$ Kochen–Specker / projective PT lower bound `[exact]`:**
   Every projective-both-sides two-qutrit PT game at $|\Phi_3\rangle$ of **any** shape $m \times n$ — **even with repeated bases or $A_x = B_y$ (zero distinct-basis assumption)** — requires **$R \ge 17$ distinct rays in $\mathbb{C}^3$**.
   Proved via 14 consecutive ray-indexed LRAT proofs `proofs/ks_uncond_R03.json.gz`–`ks_uncond_R16.json.gz` (`806,872` LRAT steps, `3,451` kept exact lemmas, `127,803,216` bytes = `121.88 MiB`) plus trivial bases $R \in \{1, 2\}$ and exact peeling induction (§2.1).
2. **Exact minimum rays $R_{\min}(k)$ for $k$ pairwise distinct orthonormal bases in $\mathbb{C}^3$ `[exact]`:**
   Explicitly **assuming $k$ pairwise distinct ONBs**, combining 12 ray-indexed LRAT proofs (`proofs/onb_k07_R12.json.gz`–`onb_k13_R19.json.gz`, `245,986` LRAT steps, `308` kept exact lemmas, `77,786,854` bytes = `74.18 MiB`) with 7 exact integer $\mathbb{Z}^3$ realizations (`results/exact_onb_witnesses_Z3.json`, `dot = 0` and `cross ≠ (0,0,0)` for every distinct pair) establishes:
   - **$R_{\min}(7) = 13$**, **$R_{\min}(8) = 15$**, **$R_{\min}(9) = 16$**, **$R_{\min}(10) = 17$** (all four **two-sided exact**; note $R_{\min}(k)$ holds identically over $\mathbb{R}^3$ and $\mathbb{C}^3$ for $k = 7..10$).
   - **$18 \le R_{\min}(11) \le 19$**, **$18 \le R_{\min}(12) \le 20$**, **$20 \le R_{\min}(13) \le 22$**.
   - Corollary for $5 \times 8$ and $6 \times 7$ with no shared full basis ($|A \cap B| = 0$, giving $k = 13$ distinct ONBs when per-party bases are distinct): **$R \ge 20$** `[exact]`. With $|A \cap B| = 1$ ($k = 12$ distinct ONBs): **$R \ge 18$** `[exact]`. (Per-party distinctness is strictly WLOG for game existence; cross-party coincidence $A_x = B_y$ is handled separately.)
3. **Three new exact pure-orthogonality $\mathbb{C}^3$ core certificates `[exact]`:**
   All 3 in `certs/` are **non-isomorphic to all 65 Round 4 cores** (`round4/proj13/certs/`), pass Bareiss exact integer SPD / dual checking, and have **0 subgraph embeddings** in both E57 (`57v/174e`) and Peres-33 (`33v/72e`) (`results/certs_r5_audit.json`). Highlights: `r5_onb_pack_regamma_sdp_17v_33e.json` (`17v/33e/10t`, `regamma_sdp` with a **single** SPD block `spd=1`, `rhs=-1498471`, smaller vertex count and fewer blocks than Round 4's `18v/32e` `spd=5` core).
4. **SAT encoding speedup & cube-and-conquer CEGAR (`5×8`, `6×7`) `[negative search]`:**
   Replacing slot-based `(O, E)` CNF (`39` slots, `371k` clauses) with direct ray-indexed CNF broke the low-$R$ bottleneck (`onb_k07_R12`: `0.30 s`, `onb_k08_R14`: `1.46 s`, `ks_uncond_R15`: `139.80 s`, `onb_k13_R19`: `382.34 s` end-to-end including pure-Python DRUP→LRAT compilation). On the full slot-based game CNF (`cube_cegar_r5.py`), Cabello `5×9` passes all 5 prefix-lex-leader lengths (`sym_prefix ∈ {0, 16, 32, 64, None}`), eager shared-ray AMO, and the `(3,3,3)` $A_0$-star template (`results/control_5x9_r5.json`). Across 33 budgeted runs (11 prefix benchmarks + 22 cube partitions), **228 / 228** sampled SAT models (`70` for `5×8`, `158` for `6×7`) were refuted **100% by exact filters** (`4basis`, pre-seeded Round 4 core embeddings, and in-memory exact `M_lp` duals) with **`lm_tested = 0`**, **0** unresolved near-misses, and **0** games found; all runs hit `TIME_LIMIT`.
5. **High-$R$ algebraic ring & template search `[negative search]`:**
   Tested `7,110` tuples across 9 algebraic libraries ($\mathbb{Z}[\phi]$, $\mathbb{Z}[\sqrt{2}]$, $\mathbb{Z}[i,\sqrt{2}]$, $\mathbb{Z}[\sqrt{3}]$, `u10`, `u15`, `u18`), `2,160` generalized Fourier phase-copy tuples (`q ∈ {3,4,5,6,7,8,9,10,12,14,15,18}`), `468` exhaustive `Cabello5+1` Fourier extensions, `750` $H_3$ icosahedral 1-step closure tuples (`217v/72b`), Peres-33 **exhaustive** `m=5` (`4,368` tuples) and `m=6` (`8,008` tuples), and `900` completed Peres-57 (`40b`) tuples (`results/algebraic_game_hunt.json`, `results/algebraic_bonus_h3_peres.json`). Live Cabello `5×9` control recovered `lp = 9.0, milp = 9`; **0** games beat `5×9`.
6. **Round 4 audit hygiene items resolved `[exact]`:**
   Addressed all 3 minor notes from `round4/verify/AUDIT.md`: (i) every optional list field in `verify_round5.py` explicitly rejects `None` with `CertError` (not `TypeError`) via `get_opt_list()`; (ii) Reiman and `onb_pack` bounds explicitly state the pairwise-distinct-basis hypothesis; (iii) archived JSON receipts added for all positive controls (`results/control_positive_libs.json`, `results/control_5x9_r5.json`, `results/certs_r5_audit.json`, `results/exact_onb_witnesses_Z3.json`).

---

## 2. Exact Verified Theorems & LRAT Proof Inventory `[exact]`

Standalone verifier: [`verify_round5.py`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/proj13/verify_round5.py) (zero external/shared imports, Python 3.9.6 standard library only, rejects `-O`).
All 26 LRAT proofs were generated by `prove_exact_slices.py` + `drup_to_lrat.py` (backward-trimmed pure-RUP compilation; when `glucose42` emitted RAT preprocessing clauses, generation fell back to plain `cadical195` with inprocessing disabled, yielding 100% pure RUP). `verify_round5.py` independently rebuilds the deterministic CNF (`C(R,2)` edge vars, `C(R,3)` triangle vars, Sinz sequential counter `atleast_sinz`, sound $S_R$ reduced lex-leader with `order[:3] = [(0,1),(0,2),(1,2)]`), checks every lazy exact lemma (`2zero`, `4basis`, `01col`, `core`), checks binary cube-tree completeness, and replays every forward unit-propagation LRAT hint to `[]`.

### Built-in algebraic / combinatorial checks inside `verify_round5.py` `[exact]`
- **4-basis 10-ray SOS identity over $\mathbb{Z}[i]$:** `17` strictly positive even monomials + degeneracy guards on `y[1], y[2], x[0]`.
- **$5 \times 8$ shared-ray necessity at $|\Phi_3\rangle$:** exhaustive over all $3^5 = 243$ Alice words: $\max_0 = 25$ ($8 \cdot 25 = 200 < 243$), $\max_1 = 65$ ($65 + 7 \cdot 25 = 240 < 243$) $\implies \sum_{a \in A, b \in B} E(a,b) \ge 2$.
- **Reiman $C_4$-free bounds (explicitly assuming $k$ pairwise distinct ONBs):** $k=7 \Rightarrow R \ge 12$, $k=8 \Rightarrow R \ge 13$, $k=9 \Rightarrow R \ge 14$, $k=10 \Rightarrow R \ge 15$, $k=11 \Rightarrow R \ge 16$, $k=12 \Rightarrow R \ge 17$, $k=13 \Rightarrow R \ge 18$.
- **Exact $\mathbb{Z}[\omega]$ E57 & Cabello $5 \times 9$ positive control:** E57 (`57v/174e/22b`) and Cabello $5 \times 9$ (`33v/78e/14t`, `0/243` surviving classical words, `0` 4-basis violations, exact rational $\mathrm{Re}\,\Gamma$ inequalities, canonical $S_{33}$ ray lex-leader acceptance).

### 2.1 Unconditional $\mathbb{C}^3$ KS / Projective PT Proofs (`ks_uncond`, $R = 3..16$) `[exact]`

**Peeling reduction `[exact]`:** Any valid 01-coloring $f: V \to \{0,1\}$ ($f(u)+f(v) \le 1$ on edges, $\sum_{v \in T} f(v) = 1$ on every triangle $T$) gives a winning classical strategy $(w_x, v_y)$ even with repeated bases or $A_x = B_y$. Deleting a 0-triangle vertex extends $f$ via $f(v) = 0$; deleting a degree-2 vertex of a single triangle $(v, a, b)$ leaves edge $(a, b)$ and extends $f$ via $f(v) = 1 - f(a) - f(b)$. Thus a minimum-$R$ counterexample has $R \ge 3$, every vertex in $\ge 1$ triangle, and $\deg(v) \ge 3$ (base cases $R = 1, 2$ have no triangles and admit $f \equiv 0$). Closing $R = 3..16$ therefore yields **$R \ge 17$ unconditionally**. *(Note `[literature]`: stronger published SAT+CAS 3D KS bounds reach $R \ge 24$ over $\mathbb{R}^3$; our proof here is directly over $\mathbb{C}^3$ and 100% self-contained in stdlib Python.)*

| Proof file (`proofs/`) | $R$ | Leaves | LRAT steps | Kept lemmas (`01col` / `4basis`) | Exact size (bytes) | Size (KiB / MiB) | Gen (s) | Replay (s) |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| `ks_uncond_R03.json.gz` | 3 | 1 | 1 | 0 | 250 | 0.2 KiB | 0.00 | 0.000 |
| `ks_uncond_R04.json.gz` | 4 | 1 | 1 | 0 | 266 | 0.3 KiB | 0.00 | 0.000 |
| `ks_uncond_R05.json.gz` | 5 | 1 | 2 | 0 | 294 | 0.3 KiB | 0.00 | 0.000 |
| `ks_uncond_R06.json.gz` | 6 | 1 | 2 | 0 | 346 | 0.3 KiB | 0.00 | 0.000 |
| `ks_uncond_R07.json.gz` | 7 | 1 | 6 | 0 | 523 | 0.5 KiB | 0.00 | 0.000 |
| `ks_uncond_R08.json.gz` | 8 | 1 | 61 | 0 | 1,095 | 1.1 KiB | 0.01 | 0.001 |
| `ks_uncond_R09.json.gz` | 9 | 1 | 111 | 0 | 2,938 | 2.9 KiB | 0.02 | 0.002 |
| `ks_uncond_R10.json.gz` | 10 | 1 | 256 | 4 (0 / 4) | 7,257 | 7.1 KiB | 0.03 | 0.004 |
| `ks_uncond_R11.json.gz` | 11 | 1 | 773 | 5 (5 / 0) | 34,416 | 33.6 KiB | 0.12 | 0.017 |
| `ks_uncond_R12.json.gz` | 12 | 1 | 1,758 | 29 (24 / 5) | 109,138 | 106.6 KiB | 0.42 | 0.056 |
| `ks_uncond_R13.json.gz` | 13 | 1 | 5,891 | 86 (61 / 25) | 561,702 | 548.5 KiB | 2.22 | 0.322 |
| `ks_uncond_R14.json.gz` | 14 | 1 | 20,539 | 231 (176 / 55) | 3,239,575 | 3.09 MiB | 14.30 | 1.861 |
| `ks_uncond_R15.json.gz` | 15 | 1 | 118,210 | 666 (452 / 214) | 14,768,462 | 14.08 MiB | 139.80 | 8.118 |
| `ks_uncond_R16.json.gz` | 16 | 4 | 659,261 | 2,430 (1,665 / 765) | 109,076,954 | 104.02 MiB | 1,119.94 | 61.728 |
| **Subtotal (`ks_uncond`)** | **3–16** | **17** | **806,872** | **3,451 (2,383 / 1,068)** | **127,803,216** | **121.88 MiB** | **1,276.86** | **72.109** |

Source JSONs: `results/summary_ks_low.json`, `results/summary_ks_16.json`. (`ks_uncond_R16` uses a 2-edge binary cube tree on edge literals `4` and `5`, i.e. `(0,4)` and `(0,5)`: leaf `[4,5]` `90,727` steps / `691` lemmas; `[4,-5]` `304,457` / `895`; `[-4,5]` `1` / `0`; `[-4,-5]` `264,076` / `844`.)

### 2.2 Distinct-ONB $\mathbb{C}^3$ Packing Proofs (`onb_pack`, $k = 7..13$) `[exact]`

*Hypothesis:* Explicitly assumes **$k$ pairwise distinct orthonormal bases** in $\mathbb{C}^3$. Sound `pure_tri_edges = True` drops non-triangle edges while preserving all $k$ triangles, $C_4$-freeness, 4-basis lemma, and $\mathbb{C}^3$-realizability. Exact monotonicity: UNSAT at $(k, R)$ implies UNSAT for all $R' \le R$ (by adding isolated rays in $\mathbb{C}^3$); intermediate proofs (`k=8 R=13`, `k=9 R=14`, `k=10 R=15`, `k=11 R=16`, `k=13 R=18`) are retained so every `EXACT_UNSAT` row in `summary_onb_*.json` maps 1-to-1 to a verified proof on disk.

| Proof file (`proofs/`) | $k$ | $R$ | LRAT steps | Kept lemmas (`4basis` / `core`) | Exact size (bytes) | Size (KiB / MiB) | Gen (s) | Replay (s) |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| `onb_k07_R12.json.gz` | 7 | 12 | 1,524 | 0 | 75,018 | 73.3 KiB | 0.30 | 0.385 |
| `onb_k08_R13.json.gz` | 8 | 13 | 2,218 | 0 | 147,245 | 143.8 KiB | 0.91 | 0.070 |
| `onb_k08_R14.json.gz` | 8 | 14 | 3,022 | 6 (6 / 0) | 380,994 | 372.1 KiB | 1.46 | 0.194 |
| `onb_k09_R14.json.gz` | 9 | 14 | 3,344 | 0 | 324,940 | 317.3 KiB | 1.62 | 0.162 |
| `onb_k09_R15.json.gz` | 9 | 15 | 5,841 | 13 (13 / 0) | 806,811 | 787.9 KiB | 4.03 | 0.388 |
| `onb_k10_R15.json.gz` | 10 | 15 | 7,448 | 5 (5 / 0) | 982,147 | 959.1 KiB | 4.55 | 0.456 |
| `onb_k10_R16.json.gz` | 10 | 16 | 10,974 | 11 (11 / 0) | 2,189,296 | 2.09 MiB | 11.01 | 1.009 |
| `onb_k11_R16.json.gz` | 11 | 16 | 11,965 | 0 | 2,082,631 | 1.99 MiB | 11.76 | 0.951 |
| `onb_k11_R17.json.gz` | 11 | 17 | 21,983 | 40 (40 / 0) | 5,733,790 | 5.47 MiB | 32.87 | 2.661 |
| `onb_k12_R17.json.gz` | 12 | 17 | 20,552 | 0 | 4,892,761 | 4.67 MiB | 33.29 | 2.215 |
| `onb_k13_R18.json.gz` | 13 | 18 | 38,395 | 0 | 14,321,724 | 13.66 MiB | 94.23 | 6.894 |
| `onb_k13_R19.json.gz` | 13 | 19 | 118,720 | 233 (178 / 55) | 45,849,497 | 43.73 MiB | 382.34 | 21.770 |
| **Subtotal (`onb_pack`)** | **7–13** | **12–19** | **245,986** | **308 (253 / 55)** | **77,786,854** | **74.18 MiB** | **578.37** | **37.155** |
| **Grand total (26 proofs)** | — | — | **1,052,858** | **3,759** | **205,590,070** | **196.07 MiB** | **1,855.23** | **109.264** |

*Why higher $(k, R)$ slices stopped `UNCERTIFIED` (`results/summary_onb_7to11.json`, `results/summary_onb_12to13.json`):* `onb_k11_R18` (`it=2`, `4b=1`), `onb_k12_R18` (`it=19`, `4b=18`), `onb_k12_R19` (`it=28`, `4b=26, mlp=1`), and `onb_k13_R20` (`it=104`, `4b=97, emb=5, sdp=1`) all terminated when reaching a graph admitting a **collapsed-ray** pure-orthogonality realization (distinct vertices mapped to the same ray in $\mathbb{C}^3$). Because `M_lp` and `regamma_sdp` allow arbitrary non-adjacent vertex collapse, certifying those slices requires a strict-distinctness algebraic obstruction (e.g., a 5-basis SOS lemma).

### 2.3 Two-Sided Exact $R_{\min}(k)$ Summary & $\mathbb{Z}^3$ Witnesses `[exact]`

During self-audit we noticed the raw unpenalized LM realizations in `results/witnesses_onb_7to11.json` (`[numerical]`) achieved `max_orth ≤ 1.67e-16` (`cost ≤ 2.06e-31`) but small ray separation (`onb_k07_R13`: `max |⟨u,v⟩| = 0.995280`; `onb_k08_R15`: `0.998776`; `onb_k09_R16`: `0.999965`; `onb_k10_R17`: `0.997648`). To eliminate any near-collapse ambiguity, we derived **exact integer $\mathbb{Z}^3$ cross-product realizations** for those exact four hypergraphs plus upper-bound witnesses for $k = 11, 12, 13$ (`results/exact_onb_witnesses_Z3.json`), verified in `verify_round5.py` by checking `dot(u,v) == 0` on all $3k$ triangle edges and `cross(u,v) != (0,0,0)` on all $\binom{R}{2}$ distinct pairs:

| $k$ | Reiman LB `[exact]` | LRAT LB `[exact]` | Exact $\mathbb{Z}^3$ UB `[exact]` | Witness tag | $\max\|c\|$ | Float $\max\|\langle u,v\rangle\|$ | Status |
|---:|---:|---:|---:|---|---:|---:|---|
| 7 | 12 | 13 (`onb_k07_R12`) | **13** | `onb_k07_R13` | 2 | 0.942809 | **$R_{\min}(7) = 13$ EXACT** |
| 8 | 13 | 15 (`onb_k08_R14`) | **15** | `onb_k08_R15` | 11 | 0.983192 | **$R_{\min}(8) = 15$ EXACT** |
| 9 | 14 | 16 (`onb_k09_R15`) | **16** | `onb_k09_R16` | 7 | 0.904534 | **$R_{\min}(9) = 16$ EXACT** |
| 10 | 15 | 17 (`onb_k10_R16`) | **17** | `onb_k10_R17` | 5 | 0.948683 | **$R_{\min}(10) = 17$ EXACT** |
| 11 | 16 | 18 (`onb_k11_R17`) | 19 | `onb_k11_R19_ub` | 7 | 0.948683 | $18 \le R_{\min}(11) \le 19$ |
| 12 | 17 | 18 (`onb_k12_R17`) | 20 | `onb_k12_R20_ub` | 16 | 0.948683 | $18 \le R_{\min}(12) \le 20$ |
| 13 | 18 | 20 (`onb_k13_R19`) | 22 | `onb_k13_R22_ub` | 16 | 0.948683 | $20 \le R_{\min}(13) \le 22$ |

*(Note: for `onb_k10_R17`, choosing `v0=(1,0,0), v1=(0,1,0), v2=(0,0,1), v7=(1,0,1), v8=(1,0,-1)` reduces the orthogonality of `v9 = v3 × v7` and `v13 = v5 × v7` to $2 c_1 c_2 + s_1 s_2 = 0$, solved exactly by `v3=(0,1,1), v5=(0,1,-2)`.)*

---

## 3. New Round 5 Exact $\mathbb{C}^3$ Core Certificates (`certs/`) `[exact]`

Source receipt: `results/certs_r5_audit.json`. Each certificate proves pure-orthogonality $\mathbb{C}^3$-unrealizability (allowing arbitrary non-adjacent vertex collapse).

| Certificate (`certs/`) | Graph (`v/e/t`) | Method | SPD blocks | Exact `rhs` | Bytes | Refs in `onb_k13_R19` | Iso to R4 (65)? | In E57 / Peres-33? |
|---|---|---|---:|---:|---:|---:|---|---|
| `r5_onb_pack_mlp_15v_27e.json` | `15v/27e/7t` | `M_lp` | 0 | `-5000` | 1,285 | 32 | None (`[]`) | `False` / `False` |
| `r5_onb_pack_mlp_16v_28e.json` | `16v/28e/7t` | `M_lp` | 0 | `-5000` | 1,432 | 23 | None (`[]`) | `False` / `False` |
| `r5_onb_pack_regamma_sdp_17v_33e.json` | `17v/33e/10t` | `regamma_sdp` | 1 | `-1498471` | 14,019 | 0 *(from `k13_R20`)* | None (`[]`) | `False` / `False` |

---

## 4. Strengthened Slot-Based CEGAR & Cube-and-Conquer `[negative search]`

Script: [`cube_cegar_r5.py`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/proj13/cube_cegar_r5.py), pre-seeded with all 65 Round 4 verified core certificates (`round4/proj13/certs/`).

- **Positive control (`results/control_5x9_r5.json`) `[exact]` (SAT feasibility):** Relabeled Cabello $5 \times 9$ (`19` canonicalization steps) satisfies all CNF clauses across all 5 prefix lex-leader settings (`sym_prefix ∈ {0, 16, 32, 64, None}`, `eager_sh_amo = True`, `sym_clauses = 0..14,464`) AND the `(3,3,3)` $A_0$-star template (`a0_star_333_ok = true`).
- **Prefix symmetry-breaking benchmarks (`15 s` budget each, `results/cube_cegar_{5x8,6x7}.json`) `[negative search]`:**
  - `5×8` (6 runs, `96.53 s` total): `spNone_amo0` `2` models (`12,274` sym clauses) → `spNone_amo1` `4`, `sp64_amo1` `3`, `sp32_amo1` `1`, `sp16_amo1` `3`, `sp0_amo1` `8` (`21` total, `21/21` exact-refuted, `lm_tested = 0`).
  - `6×7` (5 runs, `81.65 s` total): `spNone_amo0` `7` models → `spNone_amo1` `10`, `sp32_amo1` `1`, `sp16_amo1` `8`, `sp0_amo1` `7` (`33` total, `33/33` exact-refuted, `lm_tested = 0`).
- **Cube-and-conquer partitions (`16 s` budget each, `sym_prefix = 16`, `eager_sh_amo = True`) `[negative search]`:**
  Here `d = |A ∩ B|` (identical Alice–Bob bases), `aa` = Alice–Alice shared rays, `a0star` = Bob bases sharing a ray with each of the 3 rays of $A_0$ (`sym_clauses = 0` on `a0star` runs).
  - **`5×8` (11 cubes, `184.55 s` total, `results/cube_cegar_5x8.json`):** `49` models (`49/49` exact: `4b=16`, `emb=6`, `mlp=27`, `lm_tested=0`), **all `TIME_LIMIT`**. Peak throughput: `5x8_d0_aa0_R20_29` (`28` models — **14×** the `spNone_amo0` baseline), `5x8_d0_aa0_R30_39` (`11` models, smallest `M_lp` `15v/27e`), `5x8_d0_aage1_R20_29` (`4`), `5x8_d0_aage1_R30_39` (`5`, smallest `15v/27e`), `5x8_dge2_R26_33` (`1`, `20v/37e`); `d1_R19_27`, `d1_R28_36`, `dge2_R16_25`, and `a0star_{332,422,431}_aa0` yielded `0` models before timeout.
  - **`6×7` (11 cubes, `184.45 s` total, `results/cube_cegar_6x7.json`):** `125` models (`125/125` exact: `4b=24`, `emb=11`, `mlp=90`, `lm_tested=0`), **all `TIME_LIMIT`**. Peak throughput: `6x7_d0_aa0_R20_29` (`72` models — **10×** the `spNone_amo0` baseline), `6x7_d0_aa0_R30_38` (`32`), `6x7_d0_aage1_R20_29` (`4`), `6x7_d0_aage1_R30_38` (`9`), `6x7_d1_R19_27` (`1`), `6x7_d1_R28_36` (`4`), `6x7_dge2_R25_33` (`3`); `6x7_ab0`, `6x7_dge2_R16_24`, and `a0star_{322,331}_aa0` yielded `0` models before timeout.
  - *Transparency notes:* (a) The in-loop `M_lp` dual certificates were exact-checked in memory by `round4/proj13/certify_core.py` (disk saving was gated at $R \le 14$; smallest found was `15v/27e`, so `saved_tiny_certs = []`); (b) the `d1_R19_27` slice starts at $R = 19$ rather than $R = 18$ (note `onb_k12_R17` closes $R \le 17$, leaving $R = 18$ unclosed for $k = 12$); all cubes are budgeted `negative search` only.

---

## 5. High-$R$ Algebraic & Template Search `[negative search]`

Script: [`hunt_algebraic_games.py`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/proj13/hunt_algebraic_games.py); receipts: `results/algebraic_game_hunt.json`, `results/algebraic_bonus_h3_peres.json`.

- **9 algebraic ray/basis libraries (`7,110` sampled Alice $m$-tuples for $m \in \{5, 6, 7\}$, targets $T = 8, 7, 6$):**
  `phi_real` (`109v/24b`, `min_u = 16/16/16`), `phi_real_clos` (`97v/18b`, `14/14/12`), `sqrt2_real` (`49v/16b`, `11/13/12`), `sqrt2_real_ext` (`109v/38b`, **`7/4/6`** — closest: `4/729` uncovered words at `m=6`), `sqrt2_complex` (`151v/43b`, `11/22/13`), `sqrt3_real` (`145v/62b`, `12/10/13`), `u10` (`133v/16b`, `20/32/48`), `u15` (`273v/76b`, `243/729/2187`), `u18` (`381v/136b`, `31/36/32`). **0** tuples covered all $3^m$ words.
- **Generalized Fourier phase-copy templates (`2,160` tuples across $q \in \{3,4,5,6,7,8,9,10,12,14,15,18\}$, $m \in \{5,6,7\}$):**
  Live Cabello $5 \times 9$ control (`q=6`): `uncovered = 0`, `n_cols = 9`, `lp = 9.0`, `milp = 9`. Full-word coverage occurred for `q ∈ {4, 6, 8, 12}`, with best fractional LP `9.0` (`q=6` at `m=5,6,7`, `q=4` at `m=7`) and `21.0` elsewhere; **0** hits with LP/MILP $\le T(m)$.
- **Exhaustive `Cabello5+1` Fourier extensions (`m = 6`, `468` tuples):** `best_lp = 9.0` (`q=6, a=0, b=1`), **0** hits $\le 7$.
- **$H_3$ icosahedral & Peres-33 / Peres-57 (`results/algebraic_bonus_h3_peres.json`):**
  - Compound of 5 cubes (`15v/5b`): `243/243` uncovered (`0` orthogonal-triple Bob columns).
  - $H_3$ 1-step cross-product closure (`217v/72b`, `250` sampled tuples each for `m=5,6,7`): `0` covered (`min_u = 18/25/37`).
  - **Peres-33 exhaustive** (`33v/16` complete bases, vs. all 16 Peres bases): **`0 / 4,368`** covered for `m=5` (`min_u = 11/243`), **`0 / 8,008`** covered for `m=6` (`min_u = 13/729`).
  - Completed Peres-57 (`57v/40b`, `300` sampled tuples each for `m=5,6,7`): `0` covered (`min_u = 11/16/8`).

*(Bug fixed during development: bitmask construction in `hunt_algebraic_games.py` initially summed `1 << r` over duplicate shared rays across Alice bases instead of deduplicating the ray set first; fixed with `{ab_idx[x][w[x]] for x in range(m)}` plus `assert milp_val >= 4` and re-run cleanly.)*

---

## 6. Archived Positive & Negative Controls

- **Positive controls (`results/control_positive_libs.json`, `12.83 s`):**
  - `E57` (`57v/174e/22b`): `M_lp_feasible = true`, `0` Round 4 core embeddings (and `0` Round 5 core embeddings in `certs_r5_audit.json`).
  - `Cabello_5x9_evaluator` (indices `[0,10,13,18,21]`): `0/243` uncovered, `9` cols, `69` special lines, `lp = 9.0`, `milp = 9`.
  - `Peres_33` (`33v/72e/16b`): `M_lp_feasible = true`, `0` Round 4 & Round 5 core embeddings.
  - `real_Cabello_closure` (`49v/116e/14b`): `M_lp_feasible = true`.
  - `haar_complex_50` (`seed = 999`, `50` trials, `28–36` edges): **`50 / 50`** `M_lp_feasible`.
  - `r3_5x8_core2_drop_edge0` (dropped `[0,1]`, `18v/31e`): `regamma_sdp_refuted = false`.
- **Hostile negative controls (`verify_round5.py --selftest`) `[exact]`:**
  **`59 / 59`** rejected with `CertError` (mutated 4-basis SOS sign, E57/Cabello perturbations, core cert mutations including explicit `None` in optional lists, Bareiss last-minor zero/negative, toy LRAT missing `[]` / out-of-order non-unit hint / forward hint / tautology / `bool` hint / dropped base clause / `steps=None`, real proof format/tag/branch/lemma tampering, and 6 $\mathbb{Z}^3$ witness mutations: zero vector, `bool` coord, collinear pair, non-orthogonal pair, duplicate triangle, `vecs_Z3=None`). In addition, `verify_all.sh` confirms `python3 -O -B verify_round5.py` exits nonzero.

---

## 7. Scope Limits & Replay Commands

**Scope limits:** All exact lower bounds apply to projective rank-1 ONB measurements on both parties sharing $|\Phi_3\rangle \in \mathbb{C}^3 \otimes \mathbb{C}^3$. They do **not** apply to non-maximally entangled two-qutrit states, non-projective rank-1 POVMs, higher local dimension ($d \ge 4$), or approximate (non-perfect) strategies. Distinct-ONB packing bounds $R_{\min}(k)$ assume $k$ pairwise distinct ONBs; `ks_uncond` ($R \ge 17$) makes no distinct-basis assumption.

**One-command sandboxed verification (stock Python 3.9.6, stdlib only, no network, ~110 s):**
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round5/proj13
bash verify_all.sh
```
Direct verifier command (fast subset without `ks_uncond_R16.json.gz` takes ~48 s; full 26 proofs took **109.51 s**):
```bash
python3 -B verify_round5.py --selftest --certs-dir certs --z3-witnesses results/exact_onb_witnesses_Z3.json proofs/*.json.gz
```
Generator commands (offline scientific Python venv, `OMP_NUM_THREADS=1`):
- `python prove_exact_slices.py ks_low` / `ks_16` / `onb_7to11` / `onb_12to13`
- `python cube_cegar_r5.py 5x8` and `python cube_cegar_r5.py 6x7`
- `python hunt_algebraic_games.py`
