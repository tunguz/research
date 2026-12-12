# Exact Theorems on Minimal Two-Qutrit Perfect Quantum Strategies (PC-1816, Rounds 1–10 Consolidated Manuscript)

**Status (2026-12-09):** The global minimum question product $|X|\cdot|Y|$ of a two-qutrit zero-error nonlocal (pseudo-telepathy) game remains **open**; the standing global record is Cabello's complex **`5 × 9 = 45`** (`[literature]`, *PRL* **135**, 190203 (2025)), followed by Titov's **`4 × 12 = 48`** (`[literature]`, OpenRSI #252) and our exact all-real **`Peres-33 7 × 7 = 49`** (`THM-G03`) and genuinely-complex **`P7(i) 7 × 7 = 49`** (`THM-G04`).

This referee-ready manuscript consolidates **all `35` machine-checked `[exact]` theorems** established across Rounds 1–10 (`followup/` and `round3/`–`round10/`). Every theorem identifier (`THM-*`) is bound in `certs/theorem_registry_r11.json` to exact frozen certificate paths, 64-hex SHA-256 digests cross-verified against all `38` frozen `SHA256SUMS` manifests (`884/884` files), exact rational constants (zero floats), explicit quantifier/POVM/field scopes, and standalone stock-Python-3.9 stdlib replay commands.

---

## 0. Notation, Definitions, and Claim Discipline

Let $\mathcal{H}_A = \mathbb{C}^3$ and $\mathcal{H}_B = \mathbb{C}^d$ ($d = 3$ for two qutrits; arbitrary $d$ where stated). A **bipartite perfect quantum strategy (BPQS)** / **pseudo-telepathy (PT) game** of shape $m \times n$ consists of a shared state $\rho \in \mathcal{D}(\mathcal{H}_A \otimes \mathcal{H}_B)$ and finite complex POVMs $\mathcal{A} = (\{E_{x,a}\}_{a=1}^{k_x})_{x=1}^m$ for Alice and $\mathcal{B} = (\{F_{y,b}\}_{b=1}^{\ell_y})_{y=1}^n$ for Bob such that the support $S = \{(x,y,a,b) : \operatorname{Tr}((E_{x,a}\otimes F_{y,b})\rho) > 0\}$ admits **no** classical deterministic assignment $f : [m] \to \mathbb{N}$, $g : [n] \to \mathbb{N}$ with $(x,y,f(x),g(y)) \in S$ for all $(x,y)$.

1. **Reduction to Alice marginal $G$ (`[exact]`, `README` §2.1 & `THM-U01`):** Pure states $|\psi\rangle = \sum_{i=1}^3 s_i |i\rangle|i\rangle$ ($s_1 \ge s_2 \ge s_3 \ge 0$, $\sum s_i^2 = 1$) and rank-1 effects suffice. Writing Alice's reduced density matrix $G = \rho_A \succeq 0$ ($\operatorname{Tr} G = 1$, eigenvalues $\lambda_1 \ge \lambda_2 \ge \lambda_3$, $\lambda_i = s_i^2$), an Alice word $w = (a_1,\dots,a_m)$ is **excludable at $G$** iff there exist PSD matrices $M_1,\dots,M_m \succeq 0$ satisfying $\operatorname{Tr}(M_x E_{x,a_x}) = 0$ and $\sum_{x=1}^m M_x = G$, equivalently $G \in K(w)$.
2. **Viability cone $W_{\mathbb{C}}(\mathcal{A})$:** $W_{\mathbb{C}}(\mathcal{A}) := \{G \succeq 0 : \operatorname{Tr}(G) = 1,\; G \in K(w)\ \forall w \in \prod_{x=1}^m [k_x]\}$. For real $\mathcal{A}$, $W_{\mathbb{R}}(\mathcal{A}) = W_{\mathbb{C}}(\mathcal{A}) \cap \mathrm{Sym}_3(\mathbb{R})$. A configuration $\mathcal{A}$ admits a game at state $G$ iff $G \in W_{\mathbb{C}}(\mathcal{A})$; when it does, Bob's minimum general-POVM setting count $\min_{\mathrm{POVM}}(\mathcal{A}, G)$ is the least $n$ such that $n$ Bob POVMs cover all words (bounded below by the fractional cover $f_{\mathrm{cov}}(\mathcal{A}, G)$ and the clique number $\omega(\bar J)$ of pairwise-incompatible words).
3. **Standardized deviation metrics:** $d_F(G) = \|G - I_3/3\|_F = \sqrt{\operatorname{Tr}(G^2) - 1/3}$, $d_\infty(G) = \max_i |\lambda_i - 1/3|$, $d_{\mathrm{tr}}(G) = \frac{1}{2}\|G - I_3/3\|_1$, $s_3/s_1 = \sqrt{\lambda_3/\lambda_1}$.
4. **Target shapes below `45`:** By symmetry ($m \le n$) and `3×B` impossibility (`THM-U01`), beating `45` requires one of **`4×10`**, **`4×11`**, **`5×8`**, or **`6×7`** (equivalently $T(m) = \lfloor 44/m \rfloor$ opposing POVMs for fixed $m \in \{4..11\}$).
5. **Claim labels:** Every statement in §§1–7 below is **`[exact]`** (algebraic proof or zero-float machine-checked certificate); non-exact search context is explicitly separated as `[numerical]`, `[negative search]`, or `[literature]`.

---

## I. Universal State, Dimension, and Input-Count Obstructions (`THM-U01`–`THM-U08`)

Every theorem in Section I holds for **all pure and mixed two-qutrit states** (including rank-deficient marginals; and all $\mathbb{C}^d$ where noted) and **all finite complex Alice and Bob POVMs** (except where `C2` in `THM-U02` is explicitly restricted to $\le 3$-outcome Bob POVMs, later lifted unconditionally in `THM-U04`).

- **`THM-U01` (Universal `1×B`, `2×B`, `3×B` Impossibility & Schmidt Inequalities, R2/R7):**
  Self-contained pure-$\mathbb{Q}$ proof (`round7/t5_step6/verify_universal_section1.py`) eliminating external literature dependencies for: (a) no `1×B` or `2×B` game in any $\mathbb{C}^d$; (b) no `3×B` game in $\mathbb{C}^3 \times \mathbb{C}^d$ for **arbitrary finite complex POVMs** (via exact $\mathbb{Q}[s]$ Caves–Fuchs–Schack SOS + Born-averaged $\mathbb{E}[d] \ge 3\operatorname{Tr} G^2 + 2\operatorname{Tr} G^3 - 1 \ge 2/9$); (c) $s_1 < s_2 + s_3$ (implying $\operatorname{rank}(G) = 3$ and Heron $\operatorname{Tr}(G^2) < 1/2$); (d) $s_1 < (m+n)s_3$; (e) **strict** `<` in `T5` ($s_1(2s_1+s_3) < k(s_1-s_2+s_3)(s_1+s_2+s_3)$ for $k \in \{m, n\}$) across all Step 6 boundary cases; (f) under condition (i) and strict T5($k$), the closed-form $\inf \lambda_3 = 2/(16k^2 - 16k + 7)$ ($2/199, 2/327, 2/487, 2/679$ for $k = 4..7$); and (g) intersecting `Thm C2` with strict `T5(4)` yields $\lambda_3 > 29631661/10^9$ and $\operatorname{Tr}(G^2) < 117923011/250000000$.
- **`THM-U02` (Born-Weighted 4-State Theorems `C1`–`C3`, R4):**
  Pure-$\mathbb{Q}$ Farkas moment barriers (`C1`), $\le 3$-outcome Bob POVM bound $3(\operatorname{Tr} G^2)^2 + 3\operatorname{Tr}(G^4) \le 1$ (`C2`), and $\min_{O \in O(3)} \sum_{i,j} O_{ij}^4 = 11/9$ uniquely at Cabello signed permutations (`C3`), ruling out any real $1/\sqrt{3}$ equiangular quadruple.
- **`THM-U03` (Universal 4-State PPT/SOS Inequalities `U1a`, `U1b`, `U2` & Shared-Ray Exclusions `S1`–`S3`, R5):**
  4-line all-$\mathbb{C}^d$ SOS `U1a`, `7` exact 3-way PPT cuts (`105` integer SPD blocks) `U1b` proving $75(\operatorname{Tr} G^2)^2 + 51\operatorname{Tr}(G^4) \le 25$ (excluding all $\operatorname{rank}(G) \le 2$ with margin $201/200 > 1$), gated 4-Heron reduction `U2`, and shared-ray exclusions `S1`–`S3` (single shared ray at $m=4$ forces $\lambda_3 < 0.261204$).
- **`THM-U04` (Sharp Theorem `C2`: $f_{C2} \le 1$ with $\varepsilon = 0$ in $\mathbb{C}^3$, R6):**
  Completely proves $a^2 + b^2 + c^2 + ab + bc + ca \le 1$ across all complex phases, all boundary strata, and all finite complex Bob POVMs in $\mathbb{C}^3$ via a single deg-5 $S_4$-symmetric phase-free 4-qubit PPT matrix-SOS certificate (`cert_c2_exact_t1.json.gz`, `40` blocks, `57,344` exact $\mathbb{Z}$ eqs; dimension-sensitive via exact $\mathbb{C}^4$ witness $32/27$). Implies $3(\operatorname{Tr} G^2)^2 + 3\operatorname{Tr}(G^4) \le 1$, hence $\lambda_1 < 120891749/200000000$, $\lambda_3 > 7404939/250000000$, $\operatorname{Tr}(G^2) < 471696239/10^9$, and rank-$\le 2$ margin $9/8$.
- **`THM-U05` (All-$\mathbb{C}^d$ Sharp SOS `A1`, `A2` & Moment Barriers `B0`–`B2`, R8):**
  Proves **in all $\mathbb{C}^d$** sharp `Thm A1` ($2\,\mathrm{sp}_2 + \mathrm{sr}_2 \le 4 \implies \operatorname{Tr}(G^2) < 114356777/250000000 = 0.457427108$; eigenvalue deductions on the $\mathbb{C}^3$ simplex) and sharp `Thm A2` ($f_{C2} \le 32/27$), plus deg $\le 8$ real and deg $\le 6$ complex Bargmann Farkas moment barriers (`B0`–`B2`) showing low-degree single-word moments cannot distinguish Hesse from non-viable real/Eisenstein perturbations.
- **`THM-U06` (Best Universal `4×B` Two-Qutrit State Bounds `W6c`, `W6b`, `W6a`, `W6d` & `R_BE` No-Go `W4`, R8):**
  `11` exact $16\times 16$ matrix-SOS certificates (`424,704` new $\mathbb{Z}$ equations) + exact 3D `Fraction` B&B across full $h_3 = 1/2$:
  - **Headline `Thm W6c`** ($\mathrm{pure}_{28} \le 7/40$): $\operatorname{Tr}(G^2) < 104823891/250000000 = 0.419295564$, $\lambda_1 \le 572724549/10^9$, $\lambda_3 \ge 46971059/500000000 = 0.093942118$ (`3.17×` `THM-U01`), $s_3/s_1 \ge 447425887/10^9$.
  - **Sharp $\varepsilon = 0$ `Thm W6b`** ($11\,\mathrm{pure}_{28} + 6\,\mathrm{simple} \le 0$): $\operatorname{Tr}(G^2) < 419441031/10^9$, $\lambda_3 \ge 23434913/250000000$.
  - **Sharp $\varepsilon = 0$ `Thm W6a`** ($\mathrm{exact}_{31,\mathrm{noS}} \le 0$): $\operatorname{Tr}(G^2) < 105385321/250000000$.
  - **`Thm W4`**: Exact PPT no-go on $R_{BE}$ (`522` $= 5613584880743986/622304209029581 > 9$), plus exact $\mathbb{Q}$ refutation of Round 8 Wave 1's unproved `[numerical]` `w19` separator.
- **`THM-U07` (`m = 5, 6` & General-$m$ Zero-Slack All-$\mathbb{C}^d$ SOS Bounds & `SR-1..8`, R8):**
  `9` zero-slack all-$\mathbb{C}^d$ SOS certs proving $\operatorname{Tr}(G^2) \le 9/16$ ($m=5$), $\operatorname{Tr}(G^2) \le 16/25$ ($m=6$), $\lambda_1 < (m-2)/(m-1)$ (all $m$, all $\mathbb{C}^d$), Spec-Odd `E1`–`E5`, `11` $\mathbb{Q}^3$ Farkas barriers, and shared-ray `SR-1`–`SR-8` (`SR-7b` scoped to $m=6$).
- **`THM-U08` (Universal $\mathbb{C}^3$ Eigenvalue Bounds `Thm U1`, R10):**
  Elementary 5-line proof valid for **all $m \ge 1$**, **all finite complex Alice POVMs on $\mathbb{C}^3$** (any outcomes and ranks), and **all $G \in W_{\mathbb{C}}(\mathcal{A})$**: $\lambda_{\max}(G) \le 2/3$ and $\lambda_{\min}(G) > 0$, strictly tightening `THM-U07`'s eigenvalue upper bounds ($0.7416$ at $m=5$, $0.7958$ at $m=6$) without SDPs.

### Progression of Exact Universal `4×B` Two-Qutrit State Bounds (`[exact]`)

| Theorem | Round | Strict Upper Bound $\operatorname{Tr}(G^2) <$ | Upper Bound $\lambda_{\max} \le$ | Lower Bound $\lambda_{\min} \ge$ | Lower Bound $s_3/s_1 \ge$ |
|---|---|---:|---:|---:|---:|
| Heron `(i)` (`THM-U01`) | R1/R7 | `1/2 = 0.500000000` | `< 2/3` (`THM-U08`) | `> 0` (`THM-U08`) | `> 0` |
| `T5(4)` strict (`THM-U01`) | R2/R7 | `< 1/2` | `< 2/3` | `> 2/199 = 0.010050` | `> 2/15 = 0.133333` |
| `Thm U1b` (`THM-U03`) | R5 | `0.483...` | `< 0.635337` | `> 0.001247` | — |
| `Thm C2` (`THM-U04`) | R6 | `471696239/10^9` | `< 0.604458745` | `> 0.029619756` | `> 0.246040201` |
| `Thm C2 ∩ T5(4)` (`THM-U01`) | R7 | `117923011/250000000` | `< 0.604458745` | `> 0.029631661` | `> 0.246040201` |
| `Thm A1` all-$\mathbb{C}^d$ (`THM-U05`) | R8 | `114356777/250000000` | `0.620960146` ($\mathbb{C}^3$) | `0.045706521` ($\mathbb{C}^3$) | `0.306416040` ($\mathbb{C}^3$) |
| `Thm W6a` sharp (`THM-U06`) | R8 | `105385321/250000000` | `0.575831376` | `0.090835291` | `0.439386754` |
| `Thm W6b` sharp (`THM-U06`) | R8 | `419441031/10^9` | `0.572927014` | `0.093739652` | `0.446904910` |
| **`Thm W6c` headline (`THM-U06`)** | **R8** | **`104823891/250000000`** | **`0.572724549`** | **`0.093942118`** | **`0.447425887`** |

---

## II. Exact Zero-Error Two-Qutrit Games & Optimal Constructions (`THM-G01`–`THM-G06`)

- **`THM-G01` (Exact Real `5×11 = 55`, Reversed Exact Min `= 5`, & `E57` Projective Min `= 45`, R1/R4):**
  Exact rational `5×11` game (`followup/real-analogue-game.json`, `0/1,259,712` reversed words uncovered, classical max `54/55`), exact all-state reversed minimum `= 5` over all states and arbitrary finite complex POVMs (`cert_rev_real5x11.json`), and exact projective both-sides `E57` minimum product `= 45` at $|\Phi_3\rangle$.
- **`THM-G02` (Fourier `F7` `7×7 = 49`: Zero-Gap All-State Minimum `= f_cov = 7`, R7):**
  For `F7` $= \{I_3, \operatorname{diag}(1,1,\zeta_6^b) F_3 : b=0..5\}$, a single `G_72`-orbital tree (`25,613` nodes, `898` strict-PD separators) proves $f_{\mathrm{cov}}(G) \ge 7$ over **all** states $\rho \in \mathcal{D}(\mathbb{C}^3 \otimes \mathcal{H}_B)$ and arbitrary finite complex POVMs, matching `7` exact POVMs covering `2,187/2,187` words at $|\Phi_3\rangle$ (plus exact $W(F_7)$ facets: $G_{33} \in [1/3, 2/5]$, $G_{11}, G_{22} \in [1/4, 4/11]$, $\lambda_{\min} \ge 1/18$).
- **`THM-G03` (All-Real Project Record `Peres-33 7×7 = 49` over $\mathbb{Q}(\sqrt{2})$, Zero-Gap All-State Min `= 7`, & Reversed `b6+tet` Self-Test, R8):**
  At $|\Phi_3\rangle$, `Peres-33 p7` (`7` real ONBs) vs. `6` real ONBs + `1` four-outcome regular tetrahedron POVM achieves `49/49` exact Born win `= 1`, `0/2,187` forward & `0/2,916` reversed uncovered words, uniform-input classical max `48/49` across all `6,377,292` deterministic strategies, zero-gap all-state $\min = f_{\mathrm{cov}}(p_7, G) = 7$ (`2,859`-node tree), strict 8-dimensional $\operatorname{int} W_{\mathbb{C}}(p_7)$, and reversed exact rigidity $W_{\mathbb{C}}(b_6 + \mathrm{tet}) = \{I_3/3\}$.
- **`THM-G04` (Genuinely-Complex `P7(i) 7×7 = 49` over $\mathbb{Q}(i\sqrt{2})$ & Peres Deformation `Thms P1`, `P2`, R8):**
  Genuinely complex game (`max |Im B|^2 = 25/512`, `0/2,187` fwd & `0/2,916` rev uncovered, exact classical max `48/49`), `Peres-33(i)` KS UNSAT, rigidity `Thm P1`, and exact Laurent family `Thm P2`.
- **`THM-G05` (Pair-Incidence General-POVM Cover Bounds for `Hesse-4`, `Cabello-5`, `Real-5`, R9):**
  In the graph of jointly excludable pairs, the independence numbers under arbitrary complex Bob POVMs are at $|\Phi_3\rangle$: `Hesse-4` ($\alpha = 12$), `Cabello-5` ($\alpha = 9$), and `Real-5` ($\alpha = \chi_f = 10 < 10.5 = f_{\mathrm{cov}} < 11$, the integer cover number is 11).
- **`THM-G06` (Pattern-Free Zero-Iff-Game Equivalence `Thms Z1`–`Z4` & Collapsed-Basis Trap, R10):**
  All four losses have the same zero set. For unweighted word sums the two-sided multiplicative bound compares `L_harm` to `L_minmax`; uniform `L_LSE` convergence; exact Collapsed-Basis Trap ($1/3$ for 3-out, $1/4$ for 4-out); plus exact zero-float verification of `4` positive (`Cabello 5×9`, `F7 7×7`, `Peres-33 7×7`, `Titov 4×12`, including all reversed Bob words) and `10` negative controls. *(Note: Round 10's accompanying `[negative search]` Rediscovery Gate failed `0/3` / `0/3,384` unaided random starts due to strict positive-curvature local minima.)*

---

## III. Four-Setting (`4×B`) Local, Semi-Global, and Family Rigidity (`THM-R01`–`THM-R04`)

All theorems in Section III hold over **all pure and mixed two-qutrit states** and **all finite complex Bob POVMs** (with arbitrary finite complex Alice POVMs included in `P-R5` and `P-R6`).

- **`THM-R01` (Hesse Local Rigidity, Complete 4D Haagerup Uniqueness, Real `R1`–`R3`, & `4,095` Titov Subsets, R4):**
  Quantitative Hesse isolation (unaligned projector radius $1/1000$, Haagerup 4-torus radius $7/100$), complete global uniqueness in the 4D Haagerup family ($W_{\mathbb{C}} = \emptyset$ except Hesse), global $W_{\mathbb{C}} = \emptyset$ for three 3D real $O(3)$ families (`R1`, `R2`, `R3`), and complete exact classification of all `4,095` nonempty subsets of Titov's 12 four-outcome Hesse POVMs ($k=12$ min `4`; $k=11$ exact min `5`; $k \le 10$ $W_{\mathbb{C}} = \emptyset$).
- **`THM-R02` (Widened Rigidity, Weight-Free Non-Projective `P-R5`, Four Real Families, & `C3_OM3`/`C4_dsym_SO3`, R5):**
  `18.7×` wider unaligned Hesse projective radius ($d_0 = 187/10000$), first **weight-free ($w_{\min}=0$) all-outcome all-rank non-projective Alice POVM local rigidity** when each positive-weight spectral ray lies within $\delta_0 = 33/50000$ of the corresponding Hesse basis, four global real 3D/4D families (`14,518` D-leaves; `R3_cab` uses Helmert/trigonal `O_trig`), and two global complex MUB-triple completions.
- **`THM-R03` (Complete 6D MUB-Triple Completion Uniqueness `Thm C6-U3`, Widened `B-R6`/`A-R6`/`P-R6`, & True `O_Cabello` 3D–5D, R6):**
  **`Thm C6-U3`**: For **any** 3 MUBs $\{A_0, A_1, A_2\} \subset U(3)$ and **all $B_3 \in U(3)$**, $W_{\mathbb{C}}(A_0, A_1, A_2, B_3) \ne \emptyset \iff B_3 \sim M_3$ ($W_{\mathbb{C}} = \{I_3/3\}$). Also standalone 5D `C5-dSO3`, widened `B-R6` ($\rho_{B3} = 13/100$), `A-R6` ($d_{0,A} = 27/1250$), `P-R6` ($w_{\min}=0$ cluster radius $\delta_0 = 7/4000$), and true optimal `O_Cabello` ($\sum O_{ij}^4 = 11/9$) 3D/4D + 5D `R5_zy` global real exclusions (`141,544` D-leaves).
- **`THM-R04` (Valentiner $G_{27}$ `m = 4` Uniqueness `Thm E3`, R9):**
  Of the 248 orbits of four bases drawn separately from Val_45 (64 orbits, 27,405 configurations) and Val_120 (184 orbits, 91,390 configurations), 247 have empty viable set. The surviving orbit contains ten Hesse quadruples in Val_120. Mixed quadruples remain outside this census.

---

## IV. Continuous Parameterized Families at `m = 5, 6, 7` (`THM-F01`–`THM-F04`)

- **`THM-F01` (Skew-Orthogonality Masks `Thm S1` & Exact Laurent Families `F7(z)`, `Cab(z)` `Thm S2`, R8):**
  Bipartite $C_4$-freeness persists for every $G \succ 0$, while $3\times 3$ zero masks expand from `4` unitary to `15` skew masks (lifting single-word kills `65 → 90/243`); exact $\mathbb{Q}(\omega)[z, z^{-1}]$ families `F7(z)` and `Cab(z)` interpolate the Alice configurations of `Cabello 5×9` ($z=-1$) $\leftrightarrow$ `Titov 4 MUBs` ($z=\omega$). The generic F7 family covers 1,647 of 2,187 words with its stated witness.
- **`THM-F02` (Non-Unitary `F(U)` Deformation Strata, Jarlskog `-4J`, `8/8` `W = ∅`, & `P7(z*)`/`Cab_real`, R9):**
  Identifies `Real 5×11 == F(H_0)` ray-for-ray, proves $\operatorname{Im}(Q_\pi/\det) = -4J$ and $P_{rc} \implies J = 0$, certifies `8/8` algebraic $W_{\mathbb{C}} = \emptyset$ strata points over $\mathbb{Q}(\sqrt{p}, i\sqrt{q})$, and constructs exact `P7(z*)` ($\mathbb{Q}(\sqrt{2}, i\sqrt{7})$) and `Cab_real` ($\mathbb{Q}(\sqrt{3})$).
- **`THM-F03` (Global 4-Parameter Complex Continuum Closure of `F(U)`: `Thms F0, F1a, F1b, F2`, R10):**
  Exact rational half-angle fundamental domain $Q_+ \cup Q_-$ ($|G_{\mathrm{sym}}| = 72$, exact volume $25/216$):
  - **`Thm F1a`** (`671` leaves): closes **100.000% of ALL 3D real $U \in O(3)$** at $G = I_3/3$.
  - **`Thm F1b`** (`1,717` leaves): proves **`40480/43903 = 92.203%` of non-pruned real parameter-chart volume** (`EA` vol $= 158125/3538944$) has **ALL-STATE $W_{\mathbb{C}}(F(U)) = \emptyset$** over all $G \succeq 0$ (closing the $7.797\%$ residual at $I_3/3$).
  - **`Thm F2`** (`17,861` leaves, `0` unclosed): closes **100.000% of ALL 4D complex $U \in U(3)$** at $G = I_3/3$ $\implies$ no `< 45` complex Bob POVM at $I_3/3$ anywhere in $F(U)$ (including $U_{2/3}$, where a separate numerical screen reported viability and a 15-clique).
- **`THM-F04` (Sibling Diagonal-Phase Families $F_H(U)$: `Thms S1–S2` & Exact All-State / Nonmax-Only Closures, R10):**
  **`Thm S1`** classifies all `29` finite diagonal phase subgroups of orders `3, 4, 5, 6` into `10` $S_3$-classes and proves $H_{6,1}(F_3) \cong F_7$. **`Thm S2`** (14-variable $\mathbb{Z}$-polynomial + Haagerup uniqueness) proves for all 1-axis families $H_{n,0}$ (**every $n \ge 1$** and all $U \in U(3)$): $G_{22} \ge \max(G_{00}, G_{11})$ for all $G \in W_{\mathbb{C}}$ and **necessity $I_3/3 \in W_{\mathbb{C}} \implies U \sim F_3$** uniquely *(exact $\iff$ for $n \in \{3, 4, 6\}$ and multiples of $3$ or $4$; strictly false at $n = 1, 2$ even at $F_3$)*. Four $\mathbb{Q}(i,\sqrt{3})$ certs give `5` $W_{\mathbb{C}} = \emptyset$ duals, all-state $H_{4,0}(F_3)$ ($\min \ge 17$), all-state $H_{4,2}(F_3)$ (1D segment, $\min \ge 11$), and strictly nonmax-only $H_{6,0}(U_{\mathbb{Q}(i),2021})$ ($I_3/3 \notin W_{\mathbb{C}}$, $\operatorname{diag}(3,3,4)/10 \in W_{\mathbb{C}}$, $\min \ge 10$ at that diagonal marginal).

---

## V. Fixed Projective Libraries & Hybrid All-State Closures (`THM-L01`–`THM-L08`)

Each entry specifies the library, the allowed opposing measurements, and whether a bound holds across all shared states or at the maximally mixed marginal.

- **`THM-L01` (All `92` E57 Extensions of Cabello's Nine, R3):** Exact all-state minimum `= 5` for Cabello-9 + all `13` 10-basis + all `78` 11-basis E57 extensions (`5` $G_{432}$ orbits).
- **`THM-L02` (`REAL9`, `136` `REAL9 + 2` Extensions, & `9/9` `E57` 8-of-9 Subsets, R4):** Exact all-state $\min \ge 6$ for `REAL9` & all `9/9` E57 8-of-9 subsets, and $\min \ge 5$ for all `11/11` $O(3,\mathbb{Z})$ orbits (`136` configs) of `REAL9 + 2`.
- **`THM-L03` (`E57` `m = 8..11` All-State Shards, R5/R6):** The all-state E57 certificates and downward restrictions give lower bounds of six opposing settings for 743/1,089 eight-basis orbits, and five for 704/1,598, 312/2,012, and 29/2,168 unrelated nine-, ten-, and eleven-basis orbits. The corresponding distinct-configuration counts are 216,759/319,770, 215,487/497,419, 94,494/646,633 and 5,238/705,354.
- **`THM-L04` (`100%` `E57 + Titov-12` Hybrid All-State Closure, R5/R6/R7):** Complete disjoint all-state closure of **`279/279` `Stab(Titov-12)` orbits (`12,797` direct configs, `20/20` families, `56,659` downward mixed `m = 9..11` configs)**.
- **`THM-L05` (`100%` `real2` Benchmark All-State Closure, R4/R6/R7):** Complete disjoint pure-$\mathbb{Z}$ all-state closure of **`80/80` indexed $O(3,\mathbb{Z})$ orbits (`1,353` direct configs, `15/15` tags)** over all complex states & arbitrary complex POVMs via real-part projection $\operatorname{Re}(F_{y,b})$.
- **`THM-L06` (`100%` `Peres-33` `m = 5, 6, 7` & `50/50` $\mathbb{Z}[\sqrt{-3}]$ Flagships, R8):** Complete disjoint all-state closure of **`1,278/1,278` `Peres-33` $O(3,\mathbb{Z})$ orbits (`23,816` configs)** plus **`50/50` $\mathbb{Z}[\sqrt{-3}]$ flagships** including `mubf6_75_m7` ($f_{\mathrm{cov}} \ge 27/4 > 6$).
- **`THM-L07` (Nonmax-Only `gauss2` `m = 10, 11`, Twisted Controls, & `sum = 14` General-POVM Closures, R9):** The two specified gauss2 tuples admit diag(5,8,7)/20 and exclude I/3, with at least five opposing settings over all states. Four Hesse MUBs plus two Titov frames have minimum eleven over states. Eight of Cabello's nine need at least seven over states. At I/3 their fractional optimum is seven and their integer optimum is nine. Peres p7 plus one of ten indicated settings has integer optimum seven at I/3.
- **`THM-L08` (Exceptional 3D Reflection Groups `Klein G_24` & `Valentiner G_27`, R9/R10):** For Klein, each of 16,383 nonempty subsets of the fourteen ONBs has viable set contained in {I/3} and an eight-setting lower bound. All 131 indexed ONB and 291 four-setting hybrid orbits meet the stated exclusions. For Valentiner the 33 tails have a five-setting lower bound at I/3. KS13 has 58 all-state exclusions at m=5 and 70 at m=6 from empty viable sets. Point cliques cover one further m=5 orbit, three m=6 orbits and four m=7 orbits. Seven numerically identified live Val70 m=5 representatives have point cliques. With both parties projective in Val70, the two orthogonality-convention exclusions apply at maximal entanglement. Conv1 covers min(m,n) ≤ 6. Conv2 covers both sides up to 70.

---

## VI. Attained Non-Maximal Deviations at `m = 5, 6` (`THM-N01`)

- **`THM-N01` (Exact Library Baselines & `5/5` Rational Cayley Unconstrained Deviation Records, R10):**
  Exact $\mathbb{Z}[\sqrt{-3}]$ Cert 1 (`Hesse plus B1, E57 [0,1,10,12,14]` $W_{\mathbb{C}} = \{I_3/3\}$ via `48` rank-8 duals; `E57 m=5 [0,10,11,16,21]` certified boundary point $\operatorname{diag}(3,4,4)/11$, $d_F^2 = 2/363$, $d_\infty = 2/33$ across `243/243` raysets + tight dual; `E57 m=6 [1,4,11,12,16,17]` $I_3/3 \notin W_{\mathbb{C}}$ & $\operatorname{diag}(1802,3099,3099)/8000$ across `729/729` raysets) and exact $\mathbb{Q}/\mathbb{Q}(i)$ rational Cayley Cert 2 (`5/5` records across `3,726` total word/rayset decompositions, all $I_3/3 \notin W_{\mathbb{C}}$): `rec_m5_SO3` ($d_F = 0.025215$, $W_{\mathbb{R}} = 0.014610$), `rec_m5_U3` ($d_F = 0.081003 > \sqrt{6}/33$), `rec_m5_mix_33334` ($d_F = 0.081518$, exact $3\times 4$ $\mathbb{Q}(i)$ Stiefel POVM), `rec_m6_SO3` ($d_F = 0.136366$), `rec_m6_U3` ($d_F = 0.178866 > 2.2\times$ $m=5$). *(Accompanying `[numerical]` Phase 2D reported zero alarms on `22/22` witnesses and `8` $G(t)$ paths.)*

---

## VII. Projective $|\Phi_3\rangle$ Both-Sides KS Bounds, `R_min(k)`, Cores, and LRAT Obstructions (`THM-P01`–`THM-P04`)

All theorems in Section VII concern **projective measurements on both sides at $|\Phi_3\rangle$** ($R = |A \cup B^*|$ counts distinct rays in the steered/conjugated-Bob union under the complete-triple KS definition).

- **`THM-P01` (`65` Automated $\mathbb{C}^3$ Orthogonality Cores, `5×8` Shared-Ray Necessity, & Reiman Bounds, R4):** Certifies `65` unique pure-orthogonality $\mathbb{C}^3$ non-realizability cores down to `15v/26e` plus `5×8` cross-party ray-equality incidence sum $\sum E(a,b) \ge 2$ counted with multiplicity and Reiman $C_4$-free lower bounds.
- **`THM-P02` (Unconditional $\mathbb{C}^3$ KS Ray Bound $R \ge 18$ & Complete Two-Sided $R_{\min}(7..13)$, R5/R6):** Pure-RUP LRAT proofs (`3.75M` total steps across R5+R6, zero distinct-basis assumption) prove unconditional $\mathbb{C}^3$ KS bound **$R \ge 18$** (with $D \in \{1,3,4\}$ closed at $R=18$, $D=2$ open) and exact two-sided **$R_{\min}(7..13) = 13, 15, 16, 17, 18, 20, 21$** identically over $\mathbb{R}^3$ and $\mathbb{C}^3$ (via `5` $\mathbb{Z}^3$ + `2` plastic-constant $\mathbb{Z}[q]/(q^6+q^4-1)$ witnesses and `12` `distinct_sos` cores), giving $R \ge 21$ ($d=0$), $R \ge 20$ ($d=1$), $R \ge 18$ ($d=2$) for distinct-per-party `5×8`/`6×7`.
- **`THM-P03` (Fixed-Skeleton Farkas `Thms T1`–`T2`, `25` LRAT Proofs, & `6` New `M_lp` Cores, R9):** Proves all `23` `m=5,6` unitary kill-table rows, Farkas `Thms T1` (`8,633` leaves) & `T2` (`302` leaves), enumeration of $C_4$-free seven-triangle skeletons with up to three ray mergers, $R=18..21$, `25` pure-RUP LRAT proofs (`474,047` steps), and `6` new `M_lp` cores.
- **`THM-P04` (Unconditional `5×8` $A_0$-Star `10/10` & `24` Complete Canonical $E$-Matrix Strata, R10):** **`Thm R10-T1`** closes **`10/10` (100%)** of projective `5×8` $A_0$-star patterns unconditionally across arbitrary $A_1..A_4$ and $B$–$B$ sharing. Establishes exact $A$–$A$-disjoint $K_{2,2}$-free canonical universe (`21,238` `5×8`, `25,327` `6×7`), and **`Thms R10-T2`–`T3`** close `24` complete max-$S_{AB}$ boundary strata (`117/21,238` `5×8`, `84/25,327` `6×7` cumulative; `700,871` pure-RUP steps, `847` lazy lemmas, `78` new `M_lp` cores $\implies$ **`164` total exact $\mathbb{C}^3$ cores** across R4–R10).

---

## VIII. Open problems recorded at the close of round ten

Round twelve now certifies an all-state projector neighbourhood of radius $1/4000$ around Cabello, and eleven further shared-ray types at maximal entanglement. [Current results and open cases](../../round12/README.md)

1. **Global `4×10` and `4×11` (Hesse global uniqueness):** Prove or refute that every viable `m = 4` complex measurement quadruple ($W_{\mathbb{C}} \ne \emptyset$) is unitarily equivalent to Hesse (now certified locally out to $d_0 = 27/1250$ proj / $\delta_0 = 7/4000$ $w_{\min}=0$ POVM, globally in 6D `C6-U3`, 5D `C5-dSO3`, 4D Haagerup, 3D–5D real families, and Valentiner $G_{27}$).
2. **Global `5×8` and `6×7`:** (a) Close the remaining `7.797%` non-pruned 3D $O(3)$ and 4D $U(3)$ non-maximal states in `F(U)` plus full-space perturbation neighborhoods around Cabello-5; (b) map & certify the two order-5 `m = 6` phase families $H_{5,0}(U)$ and $H_{5,1}(U)$; (c) quantify the exact engineering cost of closing the remaining projective $A$–$A$-disjoint canonical $E$-matrices (`21,121` `5×8`, `25,243` `6×7`) and enumerate $A$–$A$-sharing skeletons; (d) test clique-margin descent (`Phi_10` / `Phi_9`) replacing random pattern-free optimization.
3. **Unconditional $\mathbb{C}^3$ KS ray bound at $R = 18$:** Close the sole remaining $D = 2$ slice of $R = 18$ (`THM-P02`).

---

## IX. Referee Replay Guide

1. **Verify this consolidated registry, all `884/884` frozen SHA-256 digests across `38` manifests, all `35` manuscript theorem bindings, exact rational bound orderings, and `34/34` hostile negative controls (`~0.5 s`, stock `/usr/bin/python3 -B`, zero floats):**
   ```bash
   cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/lit_and_paper && bash verify_all.sh
   ```
2. **Replay individual rounds end-to-end (stock `/usr/bin/python3 -B`, zero shared imports):**
   `bash round4/verify_all.sh`, `bash round5/verify_all.sh`, `bash round6/verify_all.sh`, `bash round7/verify_all.sh`, `bash round8/verify_all.sh`, `bash round9/verify_all.sh`, `bash round10/verify_all.sh`.
