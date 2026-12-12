# PC-1816 Round 9 — Track 2 (`proj13_skel`): Unified 13-Basis Shared-Ray Skeleton Architecture, Exact Threshold Theorems T1–T3, and High-Slack Fixed-Skeleton CEGAR

**Status:** Global existence of a projective-both-sides two-qutrit pseudo-telepathy (PT) game at $|\Phi_3\rangle$ with question product $|X|\cdot|Y| < 45$ (specifically $5\times 8 = 40$ or $6\times 7 = 42$) remains **OPEN** (current record: Cabello $5\times 9 = 45$, $R = 33$ `[literature]`).

**Claim labels used throughout:** `[exact]` (machine-checked zero-float integer, $\mathbb{Z}[i]$, $\mathbb{Z}[\omega]$, pooled integer Farkas, or forward-trail pure-RUP LRAT replay in stock Python 3.9.6 standard library with assertions enabled), `[numerical]` (floating-point Levenberg–Marquardt optimization or un-LRAT'd inprocessing SAT solver UNSAT), `[negative search]` (bounded/time-limited CEGAR search finding no game), `[literature]` (published prior result).

**Steered ray-count convention (`R = |A \cup B^*|`):** For $|\Phi_3\rangle = \frac{1}{\sqrt{3}}(|00\rangle+|11\rangle+|22\rangle)$, $\langle\Phi_3|(u \otimes v)\rangle = \frac{1}{\sqrt{3}}\langle v^*, u\rangle$, so $(u, v)$ is a zero-probability outcome pair iff $u \perp v^*$ in $\mathbb{C}^3$. Throughout, $A$ denotes Alice's distinct projective rays, $B^*$ Bob's conjugated rays, $R = |A \cup B^*|$ their union size, $E_{x,y} = |A_x \cap B^*_y| \in \{0, 1, 3\}$ the shared-ray incidence matrix, $S_{AB} = \sum_{x,y} E_{x,y}$, and $d = |A_{\text{bases}} \cap B^*_{\text{bases}}|$ the count of identical cross-party bases.

---

## Executive Summary & Budget Compliance

| Metric / Deliverable | Result | Label |
|---|---|---|
| **Theorem T1 (`5×8` shared-ray threshold)** | Unconditional **$S_{AB} \ge 3$** (upgrading Round 4's $\ge 2$) AND **$d \ge 1 \implies S_{AB} \ge 4$**, purely from the $3\times 3$ unitary 2-zero rule (`certs/thm_5x8_sab_ge3.json.gz`, `442,374 B`, `2,622` pooled integer Farkas vectors) | `[exact]` |
| **Theorem T2 (`5×8` $A_0$-star Cabello clones)** | `5 / 10` partitions closed unconditionally across all $n$ (slice-budget); **`(4,4,0)` strict $R=31$ closed unconditionally across all $n$** via pure-RUP LRAT (`proofs/game_5x8_A0star_4_4_0.lrat.gz`, `352,350` steps, `23,283,795 B`); **`4` more closed at Cabello's $n=(0,0,0)$ regime** via exact 4-mask cover bound $\le 77 < 81$ (`certs/thm_a0star_4mask.json.gz`, `3,306 B`, `97` vectors), leaving **only `(3,3,2)`** at $n=(0,0,0)$ | `[exact]` |
| **Theorem T3 (`k ≥ 8` 3D KS bases & `6×7` `d ≤ 5`)** | Combining frozen Round 5+6 $R \ge 18$ with **13 pure-RUP LRAT proofs** (`k=6, R=18` + all `12/12` canonical `k=7, R=18..21`, `34,522` LRAT steps, `1,525,683 B` = `1.46 MiB`) + pure-stdlib exhaustive enumeration proves **$k \ge 8$ distinct ONBs** for any 3D KS set in $\mathbb{C}^3$ and **$d \le 5$ for every `6×7` game** | `[exact]` |
| **Zarankiewicz $K_{2,2}$-freeness & 12 game LRATs** | For $A$-$A$-disjoint $d=0$ games, $E \in \{0,1\}^{m\times n}$ is $K_{2,2}$-free $\implies S_{AB} \le 17$ (`5×8`), $S_{AB} \le 18$ (`6×7`); **12** fixed-skeleton games (`5x8_A0star_4_4_0` + `11` extreme high-sharing Zarankiewicz skeletons) proved UNSAT via pure-RUP LRAT (`proofs/game_*.lrat.gz`, `439,525` LRAT steps, `27,807,768 B` = `26.52 MiB`) | `[exact]` |
| **Cabello `5×9 = 45` positive control** | Exact $\mathbb{Z}[\omega]$ (`R=33, E=78, S_{AB}=9`, `[50]*9` kills, `0/243` words, drop-$B_0$: `8/243`, `0/80` frozen cores); passes fixed-skeleton ray CNF (`414` cross vars, SAT in `0.165 s`), LM `10/10` (`max_orth = 1.24e-16`) | `[exact]` + `[numerical]` |
| **High-slack fixed-skeleton CEGAR (`28` skeletons)** | `1,044 / 1,044` SAT models refuted **100% by exact `ℂ³` filters** (`236` 4-basis + **`645` (`61.8%`) via 80 frozen R4/R5/R6 cores** + `163` in-loop exact `M_lp`), `0` LM calls, `0` candidates; **6 new** non-isomorphic minimal `M_lp` cores saved (`certs/r9_*.json`, down to `17v/31e`) | `[negative search]` + `[exact]` |
| **Total compressed proof/cert footprint** | **`29,779,131 B` (`28.40 MiB`)** across `25` `.lrat.gz` + `2` `.json.gz` (total folder `~30 MiB` vs `250 MiB` cap) | `[exact]` |
| **Standalone Python 3.9.6 stdlib replay** | **`~20.5 s`** sandboxed (`verify_all.sh`, vs `180 s` cap), zero external/repo imports, AST self-checked, refuses `-O`/`PYTHONOPTIMIZE=1`, **`47 / 47` hostile negative controls rejected** | `[exact]` |

---

## 1. Exact Unitary Kill Tables, `dist_{G_0} \ge 3` Collapse, and Zarankiewicz $K_{2,2}$-Freeness `[exact]`

Fixing a shared-ray skeleton $\mathcal{S} = (V, \{T^A_x\}, \{T^B_y\})$ on $R = |A \cup B^*|$ distinct rays eliminates all equality variables $E(i,j)$ and fixes every $E_{x,y} \in \{1, 3\}$ block identically. Moreover, if $u, v \in V$ are non-$E_0$-adjacent but share a common neighbor $w$ in $E_0 = \bigcup_{T \in \mathcal{S}} \binom{T}{2}$, then the bases $T_1 \ni \{u,w\}$ and $T_2 \ni \{v,w\}$ share $w$ and satisfy $|T_1 \cap T_2| = 1$, so by the $3\times 3$ unitary 2-zero rule $u \not\perp v$. Hence cross-orthogonality edges can only connect pairs at **$\operatorname{dist}_{G_0}(u, v) \ge 3$**, with at most one edge per disjoint basis pair.

### 1.1 Exact unitary single-Bob word-kill upper bounds $K_{\max}(s_3, s_1)$ `[exact]`
Verified in `verify_proj13_skel_r9.py` by exact integer inclusion-exclusion over subsets $S \subseteq \{0, 1, 2\}$ and cross-checked by brute-force enumeration over all $3^5 = 243$ and $3^6 = 729$ Alice words:

| $(s_3, s_1)$ | $m = 5$ (`243` words): $K_{\max}$ | Best $(c_0,c_1,c_2)@(n_0,n_1,n_2)$ | $m = 6$ (`729` words): $K_{\max}$ | Best $(c_0,c_1,c_2)@(n_0,n_1,n_2)$ |
|---|---:|---|---:|---|
| `(0, 0)` | **25** | `(0,0,0)@(1,2,2)` | **125** | `(0,0,0)@(2,2,2)` |
| `(0, 1)` | **65** | `(1,0,0)@(4,0,0)` (`50` at `(0,2,2)`) | **231** | `(1,0,0)@(1,2,2)` |
| `(0, 2)` | **129** | `(2,0,0)@(1,1,1)` (`105` for `(1,1,0)`) | **424** | `(2,0,0)@(0,2,2)` (`369` for `(1,1,0)`) |
| `(0, 3)` | **170** | `(3,0,0)@(0,1,1)` (`159` for `(1,1,1)`) | **526** | `(3,0,0)@(0,1,2)` (`513` for `(1,1,1)`) |
| `(0, 4)` | **193** | `(4,0,0)@(1,0,0)` | **597** | `(2,1,1)@(0,1,1)` |
| `(0, 5)` | **211** | `(2,2,1)@(0,0,0)` | **649** | `(2,2,1)@(0,0,1)` |
| `(0, 6)` | — | — | **681** | `(2,2,2)@(0,0,0)` |
| `(1, 0)` | **99** | `(0,0,0)@(1,1,2)` | **351** | `(0,0,0)@(1,2,2)` |
| `(1, 1)` | **156** | `(1,0,0)@(0,1,2)` | **504** | `(1,0,0)@(0,2,2)` |
| `(1, 2)` | **191** | `(1,1,0)@(0,0,2)` | **591** | `(1,1,0)@(0,1,2)` |
| `(1, 3)` | **211** | `(1,1,1)@(0,0,1)` | **645** | `(1,1,1)@(0,1,1)` |

### 1.2 Zarankiewicz $K_{2,2}$-freeness for $A$-$A$-disjoint skeletons `[exact]`
If $A_0, \dots, A_{m-1}$ are pairwise ray-disjoint ($A_x \cap A_{x'} = \emptyset$, $d = 0$), then $E \in \{0, 1\}^{m \times n}$ cannot contain a $2 \times 2$ all-ones submatrix ($K_{2,2}$): if $B_0 \supset \{u_0, v_0\}$ and $B_1 \supset \{u_1, v_1\}$ with $u_i \in A_0, v_i \in A_1$, then equality $u_0=u_1, v_0=v_1$ forces $B_0 = B_1$, equality on one side forces a ray in $A_0 \cap A_1$ (by the 2-zero rule), and distinctness on both sides produces a 4-cycle $(u_0, u_1, v_1, v_0)$ in $G_0(\mathcal{S})$. Since each Bob basis column sum $c_y \le 3$ uses $\binom{c_y}{2}$ Alice pairs out of $\binom{m}{2}$, exact enumeration yields:
- **`5×8` ($A$-$A$-disjoint, $d=0$):** $S_{AB} \le z(5, 8; 2, 2) = \mathbf{17}$ (attained at $c = (3,2,2,2,2,2,2,2)$, $R \ge 22$).
- **`6×7` ($A$-$A$-disjoint, $d=0$):** $S_{AB} \le z(6, 7; 2, 2) = \mathbf{18}$ (attained at $c = (3,3,3,3,2,2,2)$, $R \ge 21$).

---

## 2. Theorem T1 (`5×8` $S_{AB} \ge 3$ and $d \ge 1 \implies S_{AB} \ge 4$) & Theorem T2 ($A_0$-Star) `[exact]`

### 2.1 Theorem T1 (`certs/thm_5x8_sab_ge3.json.gz`, `442,374 B`, replay `4.46 s`) `[exact]`
**Theorem T1 `[exact]`:** *Every projective-both-sides $5 \times 8$ two-qutrit PT game at $|\Phi_3\rangle$ (with zero distinct-basis assumption) satisfies $S_{AB} = \sum_{x,y} E_{x,y} \ge 3$; furthermore, if $d = |A_{\text{bases}} \cap B^*_{\text{bases}}| \ge 1$, then $S_{AB} \ge 4$.*

**Proof structure (purely from the $3\times 3$ unitary 2-zero rule — zero $C_4$-free assumption needed!):**
- *Repeated Alice/Bob bases:* If $A_x = A_{x'}$, diagonal words $\{w_x = w_{x'}\}$ form an $m = 4$ game (`81` words) where an $s_1 = 0$ Bob basis kills $\le 5$ diagonal words and a single-ray shared Bob basis uses $E_{x,y}+E_{x',y} = 2$ and kills $\le 19$ diagonal words ($19 + 7\cdot 5 = 54 < 81$); if $B^*_y = B^*_{y'}$, deleting one gives a $5\times 7$ subset.
- *$S_{AB} \in \{0, 1\}$:* $8 \cdot 25 = 200 < 243$ and $65 + 7 \cdot 25 = 240 < 243$.
- *$d = 0, S_{AB} = 2$ (all 5 exhaustive cases modulo $S_5 \times S_8 \times S_3^{13}$) and $d = 1, S_{AB} = 3$:* Every leaf is an exact sparse positive integer Farkas weight vector $W \in \mathbb{Z}_{\ge 0}^{243}$ verifying $\sum_{u \in U} W[u] > k_{\text{rem}} \cdot \max_{m \in \mathcal{M}} \sum_{u \in m} W[u]$ over $\mathcal{M}_0^{\text{full}}$ (`6,075` masks), $\mathcal{M}_0^{\text{AA}(0,0;1,0)}$ (`2,862` masks), or $\mathcal{M}_0^{\text{AA}(0,2;1,0)}$ (`2,862` masks). Because $\mathcal{M}$ depends only on shared Alice rays (never on cross-edges of $B_0, B_1$), monotonicity of $K(B_0), K(B_1)$ holds strictly.

| Case | Shared-ray configuration | Mask family ($\|\mathcal{M}\|$) | Canonical $B_0$ ($\times B_1$) | Depth-1 branches | Pooled vectors / LP hits |
|---|---|---|---:|---:|---|
| `(1a)` | $B_0[0]=A_0[0]=A_1[0]$, $B_1..B_7$ $s_1=0$ | `aa01` (`2,862`) | `6` | `0` | `2` / `4` |
| `(1b)` | $B_0[0]=A_0[0], B_0[1]=A_1[0]$, $B_1..B_7$ $s_1=0$ | `full` (`6,075`) | `6` | `4` (`565` ch each) | pooled in `full` |
| `(2a)` | $B_0[0]=A_0[0]=B_1[0]$ ($n_0\ge 1$: $\le 237<243$; $n_0=0$) | `full` (`6,075`) | `2 × 112` | `0` | pooled in `full` |
| `(2b-I)` | $B_0[0]=A_0[0], B_1[0]=A_0[1]$, $k=|g_0(B_0)\cap g_0(B_1)|\ge 1 \Rightarrow A_1[0]=A_0[2]$ | `aa02` (`2,862`) | `3 × 56` | `0` | `4` / `163` |
| `(2b-II)` | $B_0[0]=A_0[0], B_1[0]=A_0[1]$, $k=0$ ($g_0(B_0)\cap g_0(B_1)=\emptyset$) | `full` (`6,075`) | `8` shapes (`binary_a`) | `1` | pooled in `full` |
| `(2c)` | $B_0[0]=A_0[0], B_1[0]=A_1[0]$ | `full` (`6,075`) | `18 × 416` | `0` | pooled in `full` |
| `d=1, S_AB=3` | $B_0=A_0$ ($E_{0,0}=3$), $B_1..B_7$ $s_1=0$ | `full` (`6,075`) | `4` | `1` (`(1,1,2)`) | **Total `full`: `2,616` vecs (`5,844` hits)** |

### 2.2 Theorem T2 (`5×8` $A_0$-star Cabello-clone family; `certs/thm_a0star_4mask.json.gz`, `3,306 B`, replay `0.02 s`) `[exact]`
For any `5×8` $A_0$-star game ($E_{0,y}=1$, $E_{x,y}=0$ for $x\ge 1$) with Bob-ray partition $(c_0, c_1, c_2)$ of `8`:
1. **Unconditional slice-budget closure (`5 / 10` partitions, `[exact]`):** All $c_a$ Bob bases sharing $A_0[a]$ share identical col-0 edges, killing the exact same $k_{\text{same}}(n_a) \in \{0,27,45,57,65\}$ words inside $\{w_0=a\}$, while each $B_y$ sharing $A_0[b]$ ($b\ne a$) kills $\le k_{\text{other}}(n_b) \in \{25,15,9,0,0\}$ inside $\{w_0=a\}$. Exhaustive verification over all achievable $(n_0, n_1, n_2)$ eliminates **`(8,0,0), (7,1,0), (6,2,0), (6,1,1), (5,3,0)`** unconditionally.
2. **Exact 4-mask cover bound at Cabello's $n=(0,0,0)$ regime (`4` more closed $\implies$ `9 / 10` dead, `[exact]`):** `certs/thm_a0star_4mask.json.gz` (`97` pooled integer Farkas vectors over all `567` 2-col unitary masks on $\{0,1,2\}^4$) proves no `4` unitary 2-col masks cover all `81` words (exact max is `77/81`), closing **`(5,2,1), (4,4,0), (4,3,1), (4,2,2)`** at $n=(0,0,0)$ and leaving **only `(3,3,2)`** surviving at $n=(0,0,0)$ (matching Cabello's `5×9` `(3,3,3)` which puts `6` masks on each slice).
3. **Strict $R=31$ $A_0$-star `(4,4,0)` exact closure across ALL $n$ (`[exact]`):** `proofs/game_5x8_A0star_4_4_0.lrat.gz` (`352,350` pure-RUP LRAT steps, `23,283,795 B`, replayed in `12.06 s`) closes strict $R=31$ `(4,4,0)` unconditionally across all $(n_0, n_1, n_2)$, bringing strict $R=31$ $A_0$-star exact closures to **`6 / 10`**. *(Note `[numerical]`: for strict $R=31$ `(5,2,1)`, CaDiCaL with inprocessing also reported `UNSAT` in `12.76 s`, not exported to pure-RUP LRAT and therefore not labeled `[exact]`.)*

---

## 3. Theorem T3: Exact $k \ge 8$ Basis Bound for 3D KS Sets & `6×7` $d \le 5$ (`13` LRAT Proofs) `[exact]`

**Theorem T3 `[exact]`:** *Every complete-triple 3D Kochen–Specker set in $\mathbb{C}^3$ (and hence every projective-both-sides two-qutrit PT game at $|\Phi_3\rangle$) requires at least $k \ge 8$ pairwise distinct orthonormal bases. In particular, every projective $6\times 7$ PT game at $|\Phi_3\rangle$ satisfies $d = |A_{\text{bases}} \cap B^*_{\text{bases}}| \le 5$ (closing 100% of $d = 6$).*

**Induction & completeness chain (100% machine-checked in `verify_proj13_skel_r9.py`):**
1. Frozen Round 5 (`ks_uncond_R03..R16.json.gz`) + Round 6 (`ks_uncond_R17_D{2,3,4}.lrat.gz`) prove every complete-triple KS set in $\mathbb{C}^3$ has $R \ge 18$, closing all $k \le 5$ ($R \le 15$) and all $k = 6, R \le 17$.
2. By peeling induction, any `01`-uncolorable $k = 6, R = 18$ system has $\deg(v) \ge 3$ for every vertex and uniquely 6 pairwise disjoint triangles (`k6_R18_skel0.lrat.gz`, `UNSAT`). Hence all $k \le 6$ ONB systems are `01`-colorable.
3. By peeling induction again, any `01`-uncolorable $k = 7, R \in \{18, 19, 20, 21\}$ system has $\deg(v) \ge 3$ and $s = 21 - R \in \{0, 1, 2, 3\}$ ray merges. `verify_proj13_skel_r9.py` independently runs an exhaustive pure-stdlib enumerator for all $C_4$-free 7-triangle skeletons with $s \le 3$ merges and checks an explicit vertex bijection to one of our **12 proved canonical skeletons**, rebuilding every base CNF (with verified triangle-preserving `aut_gens`) and replaying all **13 pure-RUP LRAT proofs** (`34,522` steps, `1,525,683 B` = `1.46 MiB`) in **`1.03 s`**:

| Proof file (`proofs/`) | $k$ | $R$ | Vars | Clauses | Raw DRUP adds | Trimmed LRAT steps | Size (bytes) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k6_R18_skel0.lrat.gz` | 6 | 18 | 493 | 20,738 | 2,762 | 988 | 31,358 |
| `k7_R18_skel0.lrat.gz` | 7 | 18 | 990 | 13,955 | 236 | 41 | 1,003 |
| `k7_R18_skel1.lrat.gz` | 7 | 18 | 879 | 15,408 | 146 | 47 | 1,841 |
| `k7_R18_skel2.lrat.gz` | 7 | 18 | 956 | 16,732 | 556 | 114 | 3,042 |
| `k7_R18_skel3.lrat.gz` | 7 | 18 | 693 | 14,900 | 608 | 192 | 5,529 |
| `k7_R18_skel4.lrat.gz` | 7 | 18 | 537 | 15,626 | 493 | 132 | 3,799 |
| `k7_R18_skel5.lrat.gz` | 7 | 18 | 1,007 | 16,929 | 612 | 134 | 3,428 |
| `k7_R18_skel6.lrat.gz` | 7 | 18 | 1,417 | 18,242 | 2,076 | 597 | 16,990 |
| `k7_R19_skel0.lrat.gz` | 7 | 19 | 1,341 | 22,901 | 248 | 97 | 4,145 |
| `k7_R19_skel1.lrat.gz` | 7 | 19 | 1,120 | 23,570 | 1,475 | 605 | 16,691 |
| `k7_R19_skel2.lrat.gz` | 7 | 19 | 634 | 22,137 | 3,236 | 1,777 | 54,738 |
| `k7_R20_skel0.lrat.gz` | 7 | 20 | 734 | 30,442 | 2,171 | 1,127 | 59,526 |
| `k7_R21_skel0.lrat.gz` | 7 | 21 | 709 | 40,454 | 36,825 | 28,671 | 1,323,593 |
| **Total Theorem T3 (`13` proofs)** | — | — | — | — | **51,444** | **34,522** | **1,525,683 (`1.46 MiB`)** |

---

## 4. Cabello `5×9 = 45` Positive Control & Unified 13-Basis Funnel (`results/control_cabello_5x9_r9.json`, `results/skeleton_funnel_r9.json`)

- **Cabello `5×9 = 45` Positive Control (`[exact]` + `[numerical]`):** Constructed from scratch over $\mathbb{Z}[\omega]$ (`R = 33, E = 78`, `14` ONBs, `d = 0, S_AB = 9`, `A_0`-star `(3,3,3)` at $n=(0,0,0)$): `[50]*9` kills per Bob basis, **`0/243` surviving classical words** (dropping `B_0` leaves `8/243` surviving words), `0` 4-basis violations, **`0/80` embeddings across ALL 80 frozen exact $\mathbb{C}^3$ cores** (`65` R4 + `3` R5 + `12` R6 `distinct_sos`), and passes the kill-budget (`585 >= 243`) and `A_0`-star slice filters (`(150,150,150) >= 81`). On our fixed-skeleton ray-indexed CNF (`414` cross-edge vars, `149,166` clauses), Cabello's true cross-edges satisfy 100% of clauses, free CaDiCaL SAT solves the skeleton in **`0.165 s`**, and vectorized analytic-Jacobian complex LM recovers the $\mathbb{C}^3$ vectors in **`10/10` starts** (`best_cost = 1.66e-31`, `best_max_orth_err = 1.24e-16`, `[numerical]`).
- **Canonical bipartite $E \in \{0,1,3\}^{m\times n} / (S_m \times S_n)$ funnel (`results/skeleton_funnel_r9.json`):**
  - `5×8`: `d=0, s1=0..2` (`1, 1, 3` canonical matrices) and `d=1, s1=0` (`1` matrix) are **100% eliminated** at Stages 1–2 by single-Bob budget + Theorem T1. Surviving low-sharing canonical matrices: `d=0, s1=3..5` (`6, 16, 34`), `d=1, s1=1..3` (`3, 10, 30`), `d=2, s1=0..2` (`1, 4, 21`).
  - `6×7`: `d=6` (`12` canonical `k=7, R=18..21` skeletons + `R<=17`) is **100% eliminated** by Theorem T3; low-sharing canonical matrices for `d=0, s1=0..4` (`1, 1, 3, 6, 16`), `d=1, s1=0..3` (`1, 3, 10, 30`), `d=2, s1=0..2` (`1, 4, 21`) all survive Stage 1 (`875..1,633 >= 729`).
  - Dense $K_{2,2}$-containing skeletons (`5x8_2reg_S16`, `6x7_2reg_S14`, `6x7_cabplus_S10`, etc.) are **100% eliminated** at Stage 3 by $C_4$-freeness / 2-zero conflict (`realize_E_to_skeleton`), revealing the Zarankiewicz $K_{2,2}$-free boundary.

---

## 5. High-Slack Fixed-Skeleton CEGAR Hunt, 12 Fixed-Skeleton Game LRAT Proofs, & 6 New `M_lp` Cores

Running fixed-skeleton ray-indexed CEGAR (`run_high_slack_cegar_r9.py`, `4` workers, `63.23 s` wall time) across **`28`** curated high-slack `5×8` and `6×7` skeletons (all `5` surviving `5×8` $A_0$-stars + `(3,3,2)` at $n=(0,0,0)$, extreme Zarankiewicz $K_{2,2}$-free skeletons up to $S_{AB}=18$, $d \in \{1,2,3\}$ high-sharing, $A$-$A$-shared hub, and low-$S_{AB}$ frontiers) revealed a sharp **Goldilocks band in $S_{AB}$**:
- **Dense Zarankiewicz boundary + strict $A_0$-star `(4,4,0)` (`12` skeletons proved `[exact]` UNSAT via pure-RUP LRAT, `26.52 MiB`, replay `14.25 s`):** High $S_{AB}$ collapses $\operatorname{dist}_{G_0}(u,v)\ge 3$ free cross-edges so strongly that `11` extreme Zarankiewicz skeletons (`5x8_zK22_S{16_2tri,16_2reg,15,14,10}`, `5x8_d1_K22_S16`, `6x7_zK22_S{18_max,17,16}`, `6x7_d{1,2}_K22_S16`) plus `5x8_A0star_4_4_0` close directly by pure-RUP LRAT (`proofs/game_*.lrat.gz`, `439,525` trimmed steps, `27,807,768 B`).
- **Intermediate Goldilocks band (`[negative search]` with 100% exact per-model blocking):** Across all **`1,044` SAT models** (`5x8_zK22_S12`: `265`; `6x7_zK22_S14_2reg`: `586`; `6x7_zK22_S12`: `127`; `5x8_A0star_3_3_2_n000`: `12`; `5x8_A0star_3_3_2`: `12`; `5x8_d1_A1star_S10`: `21`; `5x8_AAshared_hub_S9`: `20`; `5x8_d2_K22_S15`: `1`), **`1,044 / 1,044` (100.0%) were refuted strictly inside the exact `ℂ³` filter cascade** (`236` 4-basis + **`645` (`61.8%`) directly by subgraph embedding of our `80` frozen R4/R5/R6 cores** + `163` in-loop exact integer `M_lp`), with **`0` SDP calls needed, `0` LM calls needed, `0` unresolved near-misses, and `0` candidates found**.
- **6 new pairwise non-isomorphic minimal exact `M_lp` `ℂ³` cores (`[exact]`):** Saved to `certs/r9_skel_m_lp_01..06_*.json` (`17v/31e` to `19v/36e`, all verified non-isomorphic to all `80` frozen cores, zero-float `rhs < 0` in `verify_proj13_skel_r9.py`, and `0` subgraph embeddings in Cabello `5×9`). Smallest new core: `certs/r9_skel_m_lp_02_17v_31e.json` (`17v/31e`, `7` triangles, `rhs = -1000`, extracted from `5x8_zK22_S12`).

| Game LRAT proof (`proofs/game_*.lrat.gz`) `[exact]` | Shape | $d$ | $S_{AB}$ | $R$ | Vars | Clauses | Trimmed LRAT steps | Size (bytes) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `game_5x8_A0star_4_4_0.lrat.gz` | `5×8` | 0 | 8 | 31 | 2,290 | 101,857 | 352,350 | 23,283,795 |
| `game_5x8_zK22_S16_2tri.lrat.gz` | `5×8` | 0 | 16 | 23 | 270 | 15,074 | 19 | 526 |
| `game_5x8_zK22_S16_2reg.lrat.gz` | `5×8` | 0 | 16 | 23 | 560 | 16,090 | 211 | 3,693 |
| `game_5x8_zK22_S15.lrat.gz` | `5×8` | 0 | 15 | 24 | 736 | 22,215 | 145 | 2,749 |
| `game_5x8_zK22_S14.lrat.gz` | `5×8` | 0 | 14 | 25 | 906 | 29,912 | 242 | 4,013 |
| `game_5x8_zK22_S10.lrat.gz` | `5×8` | 0 | 10 | 29 | 1,811 | 76,599 | 35,778 | 1,804,550 |
| `game_5x8_d1_K22_S16.lrat.gz` | `5×8` | 1 | 16 | 23 | 803 | 21,592 | 331 | 8,749 |
| `game_6x7_zK22_S18_max.lrat.gz` | `6×7` | 0 | 18 | 21 | 219 | 7,152 | 30 | 684 |
| `game_6x7_zK22_S17.lrat.gz` | `6×7` | 0 | 17 | 22 | 318 | 10,611 | 18 | 518 |
| `game_6x7_zK22_S16.lrat.gz` | `6×7` | 0 | 16 | 23 | 618 | 17,621 | 169 | 2,927 |
| `game_6x7_d1_K22_S16.lrat.gz` | `6×7` | 1 | 16 | 23 | 1,224 | 23,577 | 1,471 | 48,461 |
| `game_6x7_d2_K22_S16.lrat.gz` | `6×7` | 2 | 16 | 23 | 2,574 | 31,010 | 48,761 | 2,647,103 |
| **Total Game LRAT (`12` proofs)** | — | — | — | — | — | — | **439,525** | **27,807,768 (`26.52 MiB`)** |

---

## 6. Reproducibility, Verification Command, & Scope Limits

**Standalone verification command (sandboxed, stock macOS `/usr/bin/python3` 3.9.6, zero external packages):**
```bash
cd round9/proj13_skel && bash verify_all.sh
```
`verify_all.sh` verifies all SHA-256 entries in `SHA256SUMS`, confirms `-O` and `PYTHONOPTIMIZE=1` are rejected, and runs `/usr/bin/python3 -B verify_proj13_skel_r9.py --selftest` (`47 / 47` hostile negative controls rejected; full zero-float replay in `~20.5 s`).

**Scope limits:**
- Theorem T3's `k >= 8` global closure combines our 13 self-contained LRAT proofs (`k=6, R=18` and all `12/12` `k=7, R=18..21`) with frozen audited Round 5+6 unconditional `R <= 17` proofs (`round5/proj13/proofs/ks_uncond_R03..R16.json.gz`, `round6/proj13/proofs/ks_uncond_R17_D{2,3,4}.lrat.gz`).
- Global existence of projective `5×8` (`S_AB >= 3`, `d <= 5`) and `6×7` (`S_AB >= 0`, `d <= 5`) PT games at $|\Phi_3\rangle$ remains **OPEN**; Step 4 CEGAR runs hitting `TIME_LIMIT` are bounded negative searches, not global impossibility proofs.
