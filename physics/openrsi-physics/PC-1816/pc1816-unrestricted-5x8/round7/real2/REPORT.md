# PC-1816 Round 7 Report — `real2` Pure-$\mathbb{Z}$ All-State Closure (`80 / 80` Orbits = `100.0%`)

**Status:** All **22 remaining** indexed $O(3, \mathbb{Z})$ orbits (`375` configs) of the `real2` benchmark (`round4/lib8to11/results/real2_orbits.jsonl`) are now **100% closed** with exact, all-state, pure-$\mathbb{Z}$ ($\mathbb{Z}^6$) certificates in `round7/real2/certs/real2_r7_s01.json.gz` (`2,089,731 B = 1.99 MiB`). Combined with frozen Round 4 (`13` indexed orbits, `138` configs) and frozen Round 6 (`45` orbits, `840` configs), the entire **`80 / 80`** indexed `real2` benchmark (**`1,353 / 1,353`** distinct $O(3, \mathbb{Z})$ configurations across `15` family tags) is **100.0% exact all-state excluded** from achieving product $|X|\cdot|Y| \le 44$ over **all complex** two-qutrit states and **all arbitrary finite complex opposing POVMs** `[exact]`. Global PC-1816 existence of a two-qutrit game with $|X|\cdot|Y| < 45$ (record: Cabello $5 \times 9 = 45$ `[literature]`) remains **OPEN** outside certified families.

**Claim labels:** `[exact]` (zero-float integer/rational verification and dual stdlib replay), `[numerical]` (floating-point SOCP probe / distance metrics), `[negative search]` (bounded heuristic probe superseded by exact proof), `[literature]` (published prior record).

---

## Executive Summary & Budget Compliance

| Metric | Round 6 Cumulative | Round 7 Addition (`round7/real2/`) | Cumulative Total | Budget Cap | Label |
|---|---:|---:|---:|---:|---|
| Direct indexed `real2` $O(3,\mathbb{Z})$ orbits | `58 / 80` (`13` R4 + `45` R6) | **`+22` (`22 / 22` remaining)** | **`80 / 80` (`100.0%`)** | — | `[exact]` |
| Distinct $O(3,\mathbb{Z})$ configs covered directly | `978 / 1,353` (`138` + `840`) | **`+375`** | **`1,353 / 1,353` (`100.0%`)** | — | `[exact]` |
| Pairwise disjointness (`R4 ∩ R6`, `R4 ∩ R7`, `R6 ∩ R7`) | disjoint | disjoint | **strictly pairwise disjoint** | — | `[exact]` |
| Family tags at `100%` exact | `11 / 15` | `+4` | **`15 / 15` (`100.0%`)** | — | `[exact]` |
| Round 7 compressed cert size (`certs/real2_r7_s01.json.gz`) | — | **`2,089,731 B` (`1.99 MiB`)** | `1` shard (max `1.99 MiB`) | `≤ 100 MiB` (`≤ 10 MiB`/shard) | `[exact]` |
| Dual standalone stdlib replay (`verify_all.sh`, Python 3.9.6) | — | **`~3.0 s`** (`1.22 s` + `1.37 s` + `0.36 s`) | — | `≤ 120 s` | `[exact]` |
| Built-in hostile negative controls (`--selftest`) | — | **`66`** (`49` primary + `17` Bareiss) | rejects `-O` & `PYTHONOPTIMIZE=1` | `≥ 25` | `[exact]` |

*Note on non-indexed Round 4 certificate:* `round4/lib8to11/certs/cert_rev_real5x11.json` (11 bases, external reverse real $5\times 11$ certificate with no `idx` field) is tracked separately by `reconcile_real2_r7.py` and excluded from the `13 + 45 + 22 = 80` indexed `real2_orbits.jsonl` count. Frozen Round 4 and Round 6 files were not modified.

---

## 1. Mathematical Soundness Over All Complex States & Finite Complex POVMs `[exact]`

The `real2` ray library consists of all `49` primitive projective rays in $\{0, \pm 1, \pm 2\}^3 \setminus \{0\}$, forming `26` mutually orthogonal triples (orthonormal bases of $\mathbb{R}^3 \subset \mathbb{C}^3$). Its signed-permutation symmetry group $O(3, \mathbb{Z})$ has order `48`, acting on projective rays and bases via a `24`-element faithful quotient $O(3, \mathbb{Z}) / \{\pm I_3\}$ (explicitly checked for orthogonality $Q^T Q = I_3$, $\det Q \in \{-1, +1\}$, and group closure).

**Real-part projection lemma `[exact]`:** Let Alice measure $m \in \{7, \dots, 11\}$ real orthonormal bases from `real2`, and suppose Bob has $K = \lfloor 44 / m \rfloor$ arbitrary **finite complex** POVMs $\{E_{y,b}\}_{b}$ ($E_{y,b} \succeq 0$, $\sum_b E_{y,b} = I$) winning perfectly against every classical outcome word $w \in \{0, 1, 2\}^m$ on an arbitrary **complex** two-qutrit state $\rho \succeq 0$ (pure or mixed, including rank-deficient marginals $\rho_A = \operatorname{Tr}_B \rho$). Define the steered Hermitian PSD operators $F_{y,b} = \operatorname{Tr}_B((I \otimes E_{y,b})\rho) \succeq 0$ and take their entrywise real parts:
$$R_{y,b} = \frac{F_{y,b} + F_{y,b}^T}{2} = \operatorname{Re}(F_{y,b}),$$
where $F_{y,b}^T$ denotes the matrix transpose (equal to the entrywise complex conjugate $\overline{F_{y,b}}$ since $F_{y,b}$ is Hermitian). Then:
1. Every $R_{y,b}$ is $3 \times 3$ **real symmetric PSD** ($x^T R_{y,b} x = x^T F_{y,b} x \ge 0$ for all $x \in \mathbb{R}^3$).
2. $\sum_b R_{y,b} = (\rho_A + \rho_A^T)/2 = \operatorname{Re}(\rho_A) =: G_R$ is real symmetric PSD with $\operatorname{Tr}(G_R) = 1$, independent of $y$.
3. For every real Alice ray $a \in \mathbb{R}^3$, $\operatorname{Im}(F_{y,b})$ is real skew-symmetric, so $a^T \operatorname{Im}(F_{y,b}) a = 0$. Therefore:
   $$a^T F_{y,b} a = 0 \iff a^T R_{y,b} a = 0 \iff R_{y,b} a = 0 \;\;(\operatorname{supp}(R_{y,b}) \subseteq a^\perp).$$

Thus refuting all real symmetric marginals $G_R \succeq 0$ ($\operatorname{Tr} G_R = 1$) and real symmetric PSD decompositions $\{R_{y,b}\}$ rules out **all complex** two-qutrit states (pure/mixed, full-rank or rank-deficient) and **all finite complex** opposing POVMs.

**Pure-$\mathbb{Z}$ ($\mathbb{Z}^6$) certificate encoding & tautological $G$-splits `[exact]`:** Each symmetric integer matrix $H$ is stored as $h = [h_{00}, h_{11}, h_{22}, h_{01}, h_{02}, h_{12}] \in \mathbb{Z}^6$ under $\langle H, X \rangle = \operatorname{Tr}(HX) = h_{00}x_{00} + h_{11}x_{11} + h_{22}x_{22} + 2(h_{01}x_{01} + h_{02}x_{02} + h_{12}x_{12})$.
- **Word cuts (`cuts`):** Pair $(w, H)$ with $H|_{a^\perp} \succeq 0$ for every ray $a$ of word $w$; implies $\operatorname{Tr}(H G_R) \ge 0$ for every feasible $G_R \in W$.
- **Partition tree nodes:** `B` (branch word across $\le K$ bins), `F` (forced containment in an existing bin), `P` (prune leaf matching bin masks injectively to pattern masks `pm` with $H_i$ nonnegative on every special line and PSD on every ray's orthogonal complement in `pm[i]`), and **tautological halfspace $G$-split** `["G", L_z6, left, right]` with nonzero $L \in \mathbb{Z}^6$ (`left` pushes $+L$ asserting $\operatorname{Tr}(L G_R) \ge 0$; `right` pushes $-L$ asserting $\operatorname{Tr}((-L) G_R) \ge 0$).
- **Strict PD contradiction at every `P` leaf:** $M = -\sum_i H_i - \sum_j c_j C_j - \sum_k g_k L_k \succ 0$ (strict positive integer multipliers $c_j, g_k > 0$, distinct indices), yielding $\operatorname{Tr}(M G_R) > 0$ for every $G_R \succeq 0$ with $\operatorname{Tr}(G_R) = 1$, contradicting $\operatorname{Tr}(M G_R) \le 0$.

---

## 2. Why Round 7 Closed All 22 Remaining Orbits in `< 3 min`

1. **Exact complete minimal raysets (no sampling):** Round 6's `sweep_real2_r6.py` bypassed exact minimal-rayset enumeration whenever $3^m > 10{,}000$, missing critical $W$-shaping cuts. In fact, **all 22 remaining orbits have only `485` to `6,723` exact minimal raysets** (`< 0.01 s` each via `compute_minimal_rayset_masks`).
2. **Exact $O(3, \mathbb{Z})$ stabilizer involution cloning via `G`-splits:** For each orbit with nontrivial projective stabilizer $\operatorname{Stab}(S) \subseteq O(3, \mathbb{Z}) / \{\pm I_3\}$, `sweep_real2_r7.py` locates a commuting chain of involutions $(Q_i, L_i)$ with $Q_i L_i Q_i^T = -L_i$ and $Q_i L_a Q_i^T = +L_a$ ($a < i$), refutes only the single fundamental chamber $\{\operatorname{Tr}(L_i G_R) \ge 0\}$, and algebraically maps the proof subtree via $Q_i$ onto the right branch `["G", L_i, T, Q_i(T)]`. This cuts search volume by $2\times$–$4\times$ with **zero extra verifier trust surface**.
3. **Non-maximal $G \in W$ pre-check (`results/nonmax_probe_real2_r7.json`) `[numerical]` / `[negative search]`:** Prior to certification, `sweep_real2_r7.py --probe-only` (`87.02 s`) probed `330` exact-verified feasible marginals $G \in W$ (`314` strictly non-maximal) across all 22 orbits:
   - Notably, **none** of the 6 `dead_at_I` orbits has $W = \varnothing$ (`w_empty_num_count = 0`); instead, their feasible spectrahedra $W$ are nonempty and shifted strictly away from $I_3/3$ ($\|3G - I\|_F \in [0.4448, 0.5526]$).
   - `323 / 327` tested states (including **`308 / 308`** across all 19 `real10_sub9_ext11` orbits) were immediately refuted for $K = 4$ within a `2.0 s` heuristic cap. The `4` states that hit the `2.0 s` heuristic timeout (`ck_m10_rot4_6`: `0/1`, `ck_m11_rot4_0123456`: `7/8`, `ck_m11_rot4_7`: `8/10`, flagged as `alarms: 3` in the raw probe JSON) were **subsequently refuted over ALL states $G \succeq 0$** by exact certificates in `real2_r7_s01.json.gz` (so **0** true `< 45` game candidates exist).

---

## 3. All 22 Newly Certified Round 7 Orbits (`certs/real2_r7_s01.json.gz`) `[exact]`

Every row matches `results/reconciliation_real2_r7.json`, `results/real2_r7_p1.jsonl` (`21/22` closed in `109.8 s` wall time), `results/real2_r7_p2.jsonl` (`ck_m11_rot4_7` closed in `52.43 s` via 6-seed parallel race, `55.1 s` total), and `results/nonmax_probe_real2_r7.json`. All 22 certificates have `proof_type = "tree"` and `K = 4 == 44 // m` (proving $\min \ge 5$, so $|X|\cdot|Y| \ge 5m \ge 50 > 45$).

| # | Tag | $m$ | $K$ | Orbit size | $\|\operatorname{Stab}\|$ | R4 status | Rays / Lines / Min rsets | $I/3 \in W$ `[num]` | $\max\|3G-I\|_F$ `[num]` | Tree nodes | `G`-splits (`d`, `stab`) | Words / Cuts / Prunes | Pass: Gen (s) | Basis indices `idx` |
|---:|---|---:|---:|---:|---:|---|---|---|---:|---:|---|---|---:|---|
| 1 | `ck_m10_rot4_6` | 10 | 4 | 12 | 2 | `excluded_lb` | `25/118/3483` | `True` | `0.0000` | 205 | `1 (d=1, st=1)` | `30/178/88` | `p1: 18.86` | `[0,1,2,4,5,7,22,23,24,25]` |
| 2 | `ck_m11_rot4_0123456` | 11 | 4 | 3 | 8 | `excluded_lb` | `27/149/6561` | `True` | `0.3096` | 2,107 | `3 (d=2, st=2)` | `77/426/336` | `p1: 24.26` | `[0,1,2,3,4,5,6,22,23,24,25]` |
| 3 | `ck_m11_rot4_7` | 11 | 4 | 24 | 1 | `excluded_lb` | `26/129/6723` | `True` | `0.3388` | 2,771 | `0 (d=0, st=0)` | `27/99/411` | `p2: 52.43` | `[0,1,4,7,8,14,18,22,23,24,25]` |
| 4 | `real10_sub9_ext11` | 11 | 4 | 6 | 4 | `excluded_lb` | `24/101/745` | `True` | `0.4431` | 869 | `1 (d=1, st=1)` | `28/134/176` | `p1: 7.41` | `[0,1,2,3,4,5,6,8,9,12,13]` |
| 5 | `real10_sub9_ext11` | 11 | 4 | 12 | 2 | `excluded_lb` | `25/99/1341` | `True` | `0.4554` | 909 | `1 (d=1, st=1)` | `32/162/212` | `p1: 13.92` | `[0,1,2,3,4,5,6,8,10,12,13]` |
| 6 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `excluded_lb` | `23/94/537` | `True` | `0.3472` | 92 | `0 (d=0, st=0)` | `11/106/32` | `p1: 4.53` | `[0,1,2,3,4,5,6,8,12,13,14]` |
| 7 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `excluded_lb` | `24/101/873` | `True` | `0.5068` | 281 | `0 (d=0, st=0)` | `16/94/89` | `p1: 9.55` | `[0,1,2,3,4,5,6,8,12,13,15]` |
| 8 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `excluded_lb` | `24/98/873` | `True` | `0.4832` | 3,425 | `0 (d=0, st=0)` | `19/108/411` | `p1: 13.36` | `[0,1,2,3,4,5,6,8,12,13,16]` |
| 9 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `excluded_lb` | `24/100/873` | `True` | `0.4674` | 338 | `0 (d=0, st=0)` | `15/105/76` | `p1: 7.62` | `[0,1,2,3,4,5,6,8,12,13,17]` |
| 10 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `excluded_lb` | `25/117/1341` | `True` | `0.4911` | 953 | `0 (d=0, st=0)` | `24/110/182` | `p1: 12.53` | `[0,1,2,3,4,5,6,8,12,13,22]` |
| 11 | `real10_sub9_ext11` | 11 | 4 | 12 | 2 | `excluded_lb` | `25/112/1341` | `True` | `0.5346` | 1,199 | `1 (d=1, st=1)` | `64/141/220` | `p1: 19.86` | `[0,1,2,3,4,5,6,8,12,13,23]` |
| 12 | `real10_sub9_ext11` | 11 | 4 | 12 | 2 | `excluded_lb` | `25/112/1341` | `True` | `0.4957` | 1,617 | `1 (d=1, st=1)` | `62/127/366` | `p1: 24.59` | `[0,1,2,3,4,5,6,8,12,13,24]` |
| 13 | `real10_sub9_ext11` | 11 | 4 | 12 | 2 | `dead_at_I` | `23/99/485` | `False` | `0.4767` | 63 | `1 (d=1, st=1)` | `14/143/40` | `p1: 5.49` | `[0,1,2,3,4,5,6,12,13,14,15]` |
| 14 | `real10_sub9_ext11` | 11 | 4 | 12 | 2 | `dead_at_I` | `23/97/665` | `False` | `0.4448` | 155 | `1 (d=1, st=1)` | `31/72/68` | `p1: 5.38` | `[0,1,2,3,4,5,6,12,13,14,16]` |
| 15 | `real10_sub9_ext11` | 11 | 4 | 12 | 2 | `excluded_lb` | `23/96/665` | `True` | `0.4809` | 2,167 | `1 (d=1, st=1)` | `35/161/294` | `p1: 8.53` | `[0,1,2,3,4,5,6,12,13,14,17]` |
| 16 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `dead_at_I` | `23/99/549` | `False` | `0.4619` | 61 | `0 (d=0, st=0)` | `14/64/27` | `p1: 6.92` | `[0,1,2,3,4,5,6,12,13,14,19]` |
| 17 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `dead_at_I` | `24/110/873` | `False` | `0.4793` | 69 | `0 (d=0, st=0)` | `15/95/30` | `p1: 9.88` | `[0,1,2,3,4,5,6,12,13,14,22]` |
| 18 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `dead_at_I` | `24/113/873` | `False` | `0.5526` | 2,147 | `0 (d=0, st=0)` | `21/98/220` | `p1: 11.01` | `[0,1,2,3,4,5,6,12,13,14,23]` |
| 19 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `excluded_lb` | `24/109/873` | `True` | `0.4992` | 3,015 | `0 (d=0, st=0)` | `23/110/398` | `p1: 15.73` | `[0,1,2,3,4,5,6,12,13,14,24]` |
| 20 | `real10_sub9_ext11` | 11 | 4 | 24 | 1 | `dead_at_I` | `24/114/873` | `False` | `0.4572` | 101 | `0 (d=0, st=0)` | `16/109/37` | `p1: 7.32` | `[0,1,2,3,4,5,6,12,13,14,25]` |
| 21 | `real10_sub9_ext11` | 11 | 4 | 12 | 2 | `excluded_lb` | `25/123/1341` | `True` | `0.5030` | 4,315 | `1 (d=1, st=1)` | `41/187/546` | `p1: 30.81` | `[0,1,2,3,4,5,6,12,13,22,23]` |
| 22 | `real10_sub9_ext11` | 11 | 4 | 6 | 4 | `excluded_lb` | `25/126/1341` | `True` | `0.5344` | 12,867 | `3 (d=2, st=1)` | `51/181/1080` | `p1: 57.68` | `[0,1,2,3,4,5,6,12,13,22,25]` |
| **Sum** | **22 orbits (`tree`: 22)** | | | **375** | | | | | | **39,726** | **15 (`max_d=2`)** | **666 / 3,010 / 5,339** | **367.70** | `2,089,731 B` (`1.99 MiB`) |

*Note on `G`-splits (`15` total across `11` orbits; `0` on all `11` trivial-stabilizer orbits):* Nine orbits use a single depth-1 stabilizer involution clone (`9` nodes); `ck_m11_rot4_0123456` uses a depth-2 pair of commuting stabilizer clones (`1 + 2 = 3` nodes); and orbit `#22` (`[0,1,2,3,4,5,6,12,13,22,25]`) uses an outer stabilizer clone over one inner adaptive midpoint `G`-split (`1 + 2 = 3` nodes).

---

## 4. Full `80 / 80` Benchmark Reconciliation & Downward Monotonicity `[exact]`

Verified by standalone `reconcile_real2_r7.py` (`results/reconciliation_real2_r7.json`):

### By number of bases `m`
| $m$ | Target $K = \lfloor 44/m \rfloor$ | R4 orbits (cfgs) | R6 orbits (cfgs) | R7 orbits (cfgs) | Total orbits (cfgs) | Coverage |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 5 | `0 (0)` | `4 (36)` | `0 (0)` | **`4 (36)`** | `100.0%` |
| 9 | 4* | `1 (1)` | `1 (4)` | `0 (0)` | **`2 (5)`** | `100.0%` |
| 10 | 4 | `1 (1)` | `4 (32)` | `1 (12)` | **`6 (45)`** | `100.0%` |
| 11 | 4 | `11 (136)` | `36 (768)` | `21 (363)` | **`68 (1,267)`** | `100.0%` |
| **Total** | | **`13 (138)`** | **`45 (840)`** | **`22 (375)`** | **`80 (1,353)`** | **`100.0%`** |

*\*Round 4's `cert_real9_k5.json` (`m = 9`, `sz = 1`) proves the even stronger bound `K = 5` ($\min \ge 6 > 44/9$).*

### Downward monotonicity (`m = 8..10` benchmark orbits vs `m = 11` certs, and full $\binom{26}{m}$ counts)
- Because $A \subseteq B \implies W(A) \subseteq W(B)$ and $\min(A) \ge \min(B)$ (any strategy winning on $A$ also wins on $B$ by ignoring $B \setminus A$), `W(B) = ∅` implies `W(A) = ∅` for all $A \subseteq B$, and `min(B) ≥ 5` implies `min(A) ≥ 5` for all $A \subseteq B$ with $|A| \in \{9, \dots, |B|\}$.
- Among the `12` benchmark orbits with $m \in \{8, 9, 10\}$, **`8 / 12`** are also implied by the `68` $m = 11$ certificates (`ck_m8_0147_4psym` via `empty_W`, `ck_m9_147_6p`, `real9`, `ck_m10_0147_6p`, `ck_m10_147_7p`, and all `3` `real9_ext10` orbits), while `4 / 12` (`ck_m8_0147_4p`, both `real9_sub8` orbits [themselves implied by `cert_real9_k5.json` at $m=9, K=5$], and Round 7's `ck_m10_rot4_6`) require lower-$m$ certificates. Every single one of the `80` benchmark orbits has its own **direct** certificate.
- Strictly separating `empty_W` (arising from Round 6's `7` `empty_W` orbits) from live exclusions across the full `26`-basis `real2` library $\binom{26}{m}$:

| $m$ | Criterion | `empty_W` configs | Live-only configs | Total excluded / $\binom{26}{m}$ | % of $\binom{26}{m}$ |
|---:|---|---:|---:|---:|---:|
| 7 | `empty_W` only ($T(7)=6$) | `3,649` | `0` | `3,649 / 657,800` | `0.5547%` |
| 8 | $\min \ge 6$ or `empty_W` ($T(8)=5$) | `2,097` | `6` | `2,103 / 1,562,275` | `0.1346%` |
| 9 | $\min \ge 5$ or `empty_W` ($T(9)=4$) | `800` | `16,435` | `17,235 / 3,124,550` | `0.5516%` |
| 10 | $\min \ge 5$ or `empty_W` ($T(10)=4$) | `190` | `5,846` | `6,036 / 5,311,735` | `0.1136%` |
| 11 | $\min \ge 5$ or `empty_W` ($T(11)=4$) | `24` | `1,243` | `1,267 / 7,726,160` | `0.0164%` |

---

## 5. Dual Independent Verification, Hygiene & Replay Commands `[exact]`

All three trusted scripts use **stock Python 3.9.6 standard library only** (zero repo or third-party imports, verified via AST scan), reject both `python3 -O` and `PYTHONOPTIMIZE=1`, reject duplicate JSON keys, `NaN`/`Infinity`, `bool`/`float`/`None` in integer slots, and unknown keys, enforce explicit `K == 44 // m` for $7 \le m \le 11$, and cross-check cross-shard orbit uniqueness:
1. **`verify_real2_z_r7.py`** (`802` lines): Dual exact PD check via pure-integer $3\times 3$ Sylvester leading principal minors **and** exact `fractions.Fraction` $LDL^T$ pivots (asserting agreement); `49/49` hostile negative controls on `real2_r7_s01.json.gz` (plus `53/53` when run on frozen `real2_r6_s01.json.gz` containing `empty_W`).
2. **`independent_verify_real2_bareiss_r7.py`** (`660` lines, **zero shared imports**): Independent $49$-ray / $26$-basis / $48$-matrix $O(3,\mathbb{Z})$ builder (asserting $Q^T Q = I_3$, $\det Q = \pm 1$, and group closure of the `24` projective permutations), explicit $3\times 3$ symmetric matrix accumulation, exact fraction-free integer $3\times 3$ **Bareiss elimination** (asserting exact zero remainder `(p2*b22 - b12^2) % p1 == 0`), reversed orthogonal-complement basis selection `(e_2, e_1, e_0)` with explicit $2\times 2$ Gram PSD check, augmenting-path bipartite subset matching, and `17/17` hostile negative controls.
3. **`reconcile_real2_r7.py`** (`526` lines, **zero shared imports**): Verifies shard size caps, strict pairwise disjointness across R4 (`13`) + R6 (`45`) + R7 (`22`) = `80/80` (`1,353` configs), Round 4 `K >= 44 // m`, downward monotonicity, and exact equality with `results/reconciliation_real2_r7.json`.
4. **Cross-round verification:** Both verifiers also pass when given frozen `round6/lib8to11/certs/real2_r6_s01.json.gz` and `certs/real2_r7_s01.json.gz` jointly (`67` disjoint orbits, `1,215` configs, `52,407` tree nodes, `15` `G`-splits, in `1.69 s` / `1.90 s`).

### Exact Sandboxed Replay Command (Stock System `python3` 3.9.6, Stdlib Only)
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round7/real2
bash verify_all.sh
```

### Offline Regeneration Commands (Untrusted Generator, Scientific Python venv)
```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 \
  /private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B sweep_real2_r7.py --probe-only --procs 6
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 \
  /private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B sweep_real2_r7.py --procs 6 --w-budget 14 --t-budget 100 --node-cap 16000 --max-gd 4 --pass-tag p1
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 \
  /private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B sweep_real2_r7.py --procs 6 --w-budget 35 --t-budget 220 --node-cap 40000 --max-gd 5 --seed-off 101 --pass-tag p2
```

### Scope Limits
- This closure certifies all `80` indexed `real2` orbits in `real2_orbits.jsonl` (`1,353` direct $O(3,\mathbb{Z})$ configs) and their exact downward-monotone closures in $\binom{26}{m}$; it does **not** exhaust all $\binom{26}{m}$ subsets of `real2` (e.g., $\binom{26}{11} = 7{,}726{,}160$).
- Alice's side uses projective qutrit orthonormal bases from `real2`; Bob's side allows arbitrary **finite complex POVMs** on arbitrary **complex** two-qutrit states $\rho \succeq 0$ (incl. rank-deficient marginals).

### Directory Inventory (`round7/real2/`, `11` checksummed files + `SHA256SUMS`)
- Trusted scripts: `verify_real2_z_r7.py`, `independent_verify_real2_bareiss_r7.py`, `reconcile_real2_r7.py`, `verify_all.sh`.
- Untrusted generator: `sweep_real2_r7.py`.
- Certificate shard (`certs/`): `real2_r7_s01.json.gz` (`2,089,731 B = 1.99 MiB`, `22` orbits, `375` configs).
- Archived receipts (`results/`): `reconciliation_real2_r7.json`, `nonmax_probe_real2_r7.json`, `real2_r7_p1.jsonl`, `real2_r7_p2.jsonl`.
- Report & manifest: `REPORT.md`, `SHA256SUMS`.
