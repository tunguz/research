# PC-1816 Round 10 (Line 2: `sibling_families`): Complete Classification, 1-Axis Global Continuum Uniqueness, and General-Unitary Scan of All Sibling Diagonal-Phase Families $\mathcal{F}_H(U)$

**Track:** `round10/sibling_families/` (Round 10 Line 2 — all finite diagonal phase subgroups $H \le PU(3)$ of orders $|H| \in \{3, 4, 5, 6\}$, i.e. $m = 4, 5, 6, 7$ settings)  
**Owner:** `sum14_pair`  
**Status:** Complete — **ZERO `< 45` games (`4×10/11`, `5×8`, `6×7`, `7×6`), ZERO `< 49` all-real games, and ZERO non-Hesse viable `m = 4` quadruples found** across all `10` inequivalent subgroup families (`3,630` initial 4D/3D/boundary/algebraic scan configs + `200` `F_3`-neighborhood configs + `240` unconditional true non-maximal `W`-probes + `24` Nelder–Mead runs / `2,319` evaluations). Global unrestricted PC-1816 minimum remains **OPEN** (`Cabello 5×9 = 45` `[literature]`; repo all-real best remains `Peres-33 7×7 = 49` `[exact]`).  
**Standalone verification command (sandboxed, stock `/usr/bin/python3 -B` 3.9.6, stdlib-only, zero floats, `~0.7 s`):**
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/sibling_families
bash verify_all.sh
```

---

## 1. Definition, Scope & Claim-Label Policy

For any finite diagonal phase subgroup $H \le PT(3) \subset PU(3)$ of order $n = |H| \in \{3, 4, 5, 6\}$ and any $U \in U(3)$, define the $(n+1)$-basis Alice configuration
$$\mathcal{F}_H(U) \;=\; \{I_3\} \;\cup\; \{D U : D \in H\} \qquad (m = n + 1 \in \{4, 5, 6, 7\}).$$
This unifies every major algebraic benchmark in PC-1816 (`Hesse 4×12`, `Cabello 5×9`, `Real 5×11`, `Fourier F7 7×7`) into a single exhaustive hierarchy over all finite diagonal subgroups $H \le PU(3)$ of orders $3, 4, 5, 6$. Left diagonal phases $\Lambda_L \in U(1)^3$ commute with $H$ and preserve $I_3$, acting as a global unitary symmetry; right diagonal phases and column permutations preserve each basis $D U$ as a set of rays; complex conjugation fixes every subgroup $H$ (`-H = H`, Theorem S1) and sends $\mathcal{F}_H(U) \mapsto \mathcal{F}_H(U^*)$. Hence the full `4D` space of inequivalent unitaries $U \in U(3)$ (without assuming row-permutation symmetry, which `8/10` classes lack) is covered globally by the CKM parameterization $U(a, b, c, \delta) = R_{23}(c)\,\mathrm{diag}(1, e^{i\delta}, 1)\,R_{13}(b)\,R_{12}(a)$ on $(a, b, c, \delta) \in [0, \pi/2]^3 \times [0, \pi]$.

- **Claim labels:** `[exact]` (zero-float arithmetic over $\mathbb{Z}, \mathbb{Q}, \mathbb{Q}(i, \sqrt{3}) = \mathbb{Q}(\zeta_{12})$ and exact 14-variable integer polynomials replayed in `~0.7 s` by `verify_sibling_families_r10.py` on stock macOS Python 3.9.6 stdlib), `[numerical]` (CVXPY/Clarabel/SCS/HiGHS feasibility, clique, column-generation `f_cov`, and MILP evaluations), `[negative search]` (4D complex, 3D real, boundary, and Nelder–Mead optimization sweeps), `[literature]`.
- **Frozen baseline:** All `699/699` prior-round SHA-256 entries, `RESULTS.md`, `HANDOFF.md`, `nonmax/results/cegar_*.json`, and all sibling `round10/*/` directories are untouched.

---

## 2. Executive Summary

| Result | Label | Summary | Verifier / Artifact |
|---|---|---|---|
| **Theorem S1 (Exact Classification & $F_3$ Dichotomy)** | `[exact]` | All **`29`** diagonal subgroups $H \le PU(3)$ of orders `3, 4, 5, 6` (`4 + 7 + 6 + 12`) are conjugation-closed (`-H = H`) and partition under $S_3$ into **exact `10` inequivalent classes** (`2, 3, 2, 3`). Because $\mathrm{Stab}_{PT(3)}(F_3) = H_{3,1} = \langle\mathrm{diag}(1, \omega, \omega^2)\rangle$, at $U = F_3$: `H_3_1(F_3)` collapses to `nb = 2`, `H_6_2(F_3)` collapses to `nb = 3`, **`H_6_1(F_3) ≅ H_6_0(F_3) = F7` via row transposition `(1 ↔ 2)`** (proved both via the order-18 coset identity $H_{6,1}\cdot H_{3,1} = P_{12} H_{6,0} P_{12}\cdot H_{3,1}$ and ray-by-ray over $\mathbb{Z}[i,\sqrt{3}]$), and all `7` other classes remain non-degenerate (`nb = m`). | `verify_sibling_families_r10.py` `[1/7]` |
| **Theorem S2 (Global 1-Axis Continuum Necessity & Inequality)** | `[exact]` | Exact 14-variable $\mathbb{Z}$-polynomial identity + Haagerup uniqueness proves for **ALL** 1-axis phase families $H_{n,0} = \langle\mathrm{diag}(1, 1, \zeta_n)\rangle$ (**every $n \ge 1$**, including Hesse `H_3_0`, `C_4` `H_4_0`, `C_5` `H_5_0`, `F7` `H_6_0`, and the full $U(1)$ circle) and **every $U \in U(3)$**: (i) **$G_{22} \ge \max(G_{00}, G_{11})$** for every $G \in W_{\mathbb{C}}(\mathcal{F}_{H_{n,0}}(U))$; (ii) **$I_3/3 \in W_{\mathbb{C}}(\mathcal{F}_{H_{n,0}}(U)) \implies |U_{jk}|^2 = 1/3 \ \forall j,k \implies U \sim F_3$** uniquely in all of $U(3)$! *(Exact converse `⇔` holds for $n \in \{3, 4, 6\}$ and all multiples of $3$ or $4$ via `[3/7]` + Cert 2 + monotonicity, and `[numerical]` for $n = 5$; for $n = 1, 2$, $I_3/3 \notin W_{\mathbb{C}}(\mathcal{F}_{H_{n,0}}(F_3))$ even at $F_3$.)* | `verify_sibling_families_r10.py` `[2/7]` |
| **Five Live Exact Positive Controls** | `[exact]` | Zero-float exact POVM completeness & `0` uncovered words verified for **`Hesse 4×12`** (`H_3_0(F_3)`, `0/81`), **`Cabello 5×9`** (`H_4_1(F_3)`, `0/243`), **`Real 5×11`** (`H_4_1(H_0)`, `0/243`), **`Fourier F7 7×7`** (`H_6_0(F_3)`, `0/2,187`), and **`H_6_1(F_3) 7×7`** (`0/2,187`). | `verify_sibling_families_r10.py` `[3/7]` |
| **Cert 1: Five Exact `W_C = ∅` Farkas Proofs** | `[exact]` | Strict `2×2` & `3×3` Sylvester PD Farkas proofs over $\mathbb{Q}(i, \sqrt{3})$ (`1,325 B`) certifying $W_{\mathbb{C}} = \emptyset$ over all states & POVMs for **`H_3_1(H_0)`** (`\|S\|=24`), complex $J \neq 0$ **`H_3_1(U_{Qi,345})`** (`\|S\|=9`), **`H_3_0(H_0)`** (`\|S\|=12`), **`H_4_0(H_0)`** (`\|S\|=18`), and **`H_4_2(H_0)`** (`\|S\|=12`). | `certs/cert_w_empty_siblings_r10.json.gz`, `[4/7]` |
| **Cert 2: Complete Exact All-State Solution of `H_4_0(F_3)` (`m = 5`)** | `[exact]` | Over $\mathbb{Q}(i, \sqrt{3})$ (`6,744 B`): (i) **`W_C(H_4_0(F_3)) = {I_3/3}`** two-sided exact (`18` traceless cuts with $\sum w_i H_i = 0$ and exact $\mathbb{Q}(\sqrt{3})$-rank `8`, plus `72` $C_4$-orbits covering all `243/243` words); (ii) exact **all-state `17`-clique** (`136/136` strict pair separators) proving **`min_POVM(H_4_0(F_3)) ≥ f_cov ≥ 17`** over all states & POVMs (crushing `5×8`..`5×16`). | `certs/cert_h40_f3_allstate_q12.json.gz`, `[5/7]` |
| **Cert 3: Complete Exact All-State 1D Segment & Bound for `H_4_2(F_3)` (`m = 5`)** | `[exact]` | Over $\mathbb{Q}(i, \sqrt{3})$ (`8,983 B`): (i) exact **1D Line Segment Theorem** **`W_C(H_4_2(F_3)) = conv{I_3/3, diag(4/11, 3/11, 4/11)}`** (`24` segment-plane cuts with $\sum H_i = 0$ and exact rank `7`, plus $H_{\mathrm{bot}}$ giving $t \ge 1/3$, $H_{\mathrm{top}}$ giving $t \le 4/11$, plus `72 + 72` $C_4$-orbits covering `243/243` words at BOTH endpoints); (ii) exact **all-state `11`-clique** (`55/55` separators simultaneously strict on BOTH $G_0$ and $G_1$) proving **`min_POVM(H_4_2(F_3)) ≥ f_cov ≥ 11`** over all states & POVMs (crushing `5×8, 5×9, 5×10`). | `certs/cert_h42_f3_allstate_q12.json.gz`, `[6/7]` |
| **Cert 4: Exact Strictly Non-Maximal-Only Viable Witness `H_6_0(U_{Qi,2021})` (`m = 7`)** | `[exact]` | Over $\mathbb{Q}(i, \sqrt{3})$ (`281,342 B`): explicit Gaussian-rational unitary $U \in \mathbb{Q}(i)^{3\times 3}$ (`den = 4205`) with (i) **`I_3/3 ∉ W_C`** (`Tr = -183,767 < 0` on `(0,0,0,0,0,0,0)`), (ii) **`G_0 = diag(3/10, 3/10, 4/10) ∈ W_C`** (`390` strictly interior $C_6$-orbits covering all `2,187/2,187` words), and (iii) exact **`10`-clique at $G_0$** (`45/45` pair separators) proving **`min_POVM(G_0) ≥ 10 > 6`**. | `certs/cert_nonmax_only_h60_q12.json.gz`, `[6/7]` |
| **Full 4D Scan, $F_3$ Phase Transition & Viability Optimization** | `[numerical]` + `[negative search]` | `3,630` initial scan configs + `200` $F_3$-nbhd probes + `240` true non-maximal $W$-probes + `24` Nelder–Mead runs (`2,319` evals): **`0` alarms**, **`0` non-Hesse viable `m = 4`**. Discovers sharp **`n = 4 → 5` 1-axis phase transition** around $F_3$ (`0/40` viable for $n=3, 4$ where $W_{\mathbb{C}}(F_3)=\{I_3/3\}$, vs `39/40` & `40/40` strictly non-maximal-only viable for $n=5, 6$ where $W_{\mathbb{C}}(F_3)$ is full-dimensional!) and a tiny non-maximal-only real sliver in `H_4_2` (`clq ≥ 25`). | `results/sibling_families_summary_r10.json` |
| **Audit Hygiene & Replay** | `[exact]` | `41/41` non-vacuous hostile negative controls rejected; `-O`, `PYTHONOPTIMIZE=1`, `--bogus` refused (`3/3`); AST stdlib-only, zero float literals, zero `float()`, zero unused defs; total compressed certs **`298,394 B` (`0.285 MiB` $\ll$ `100 MiB`)**; full replay **`~0.7 s`** ($\ll$ `120 s`). | `verify_all.sh`, `SHA256SUMS` |

---

## 3. Exact Theorems (`[exact]`)

### 3.1 Theorem S1: Complete Classification of Diagonal Subgroups & $F_3$ Stabilizer Dichotomy (`[exact]`)

Every finite diagonal phase subgroup $H \le PU(3)$ of order $n \in \{3, 4, 5, 6\}$ is represented uniquely by tuples $(0, a, b) \in \mathbb{Z}_n^3$ (`diag(1, \zeta_n^a, \zeta_n^b)`). Exhaustive enumeration in `verify_sibling_families_r10.py [1/7]` proves:
1. There are **`4 + 7 + 6 + 12 = 29`** subgroups total across orders `3, 4, 5, 6`, **all `29/29`** closed under complex conjugation (`D \in H \iff D^* = D^{-1} \in H`).
2. Under $S_3$ coordinate permutations, they partition into **exactly `10` inequivalent classes** (verifying Orbit–Stabilizer $|O| \cdot |\mathrm{Stab}_{S_3}| = 6$ for each):

| Class ID | Order `n` | Settings `m` | Group | Canonical Generator(s) (mod `n`) | $S_3$ Orbit / Stab | 1-Axis? | Target `< 45` | Known Benchmark / Behavior at $U = F_3$ |
|---|---:|---:|---|---|---:|:---:|---:|---|
| `H_3_0` | `3` | `4` | $C_3$ | `(0, 0, 1)` ($\langle\mathrm{diag}(1,1,\omega)\rangle$) | `3 / 2` | **Yes** | `K ≤ 11` | **Hesse 4 MUBs** (`4×12 = 48`, `W = {I_3/3}`) |
| `H_3_1` | `3` | `4` | $C_3$ | `(0, 1, 2)` ($\langle\mathrm{diag}(1,\omega,\omega^2)\rangle$) | `1 / 6` | No | `K ≤ 11` | **Degenerate** (`nb = 2`; equals $\mathrm{Stab}_{PT(3)}(F_3)$) |
| `H_4_0` | `4` | `5` | $C_4$ | `(0, 0, 1)` ($\langle\mathrm{diag}(1,1,i)\rangle$) | `3 / 2` | **Yes** | `K ≤ 8` | Non-degen `nb = 5`; **`W = {I_3/3}`, `min ≥ 17`** (Cert 2) |
| `H_4_1` | `4` | `5` | $V_4$ | `(0,0,2), (0,2,0)` ($\{I, D_x, D_y, D_z\}$) | `1 / 6` | No | `K ≤ 8` | **Cabello `5×9 = 45`** at $F_3$ & **Real `5×11 = 55`** at $H_0$ |
| `H_4_2` | `4` | `5` | $C_4$ | `(0, 1, 2)` ($\langle\mathrm{diag}(1,i,-1)\rangle$) | `3 / 2` | No | `K ≤ 8` | Non-degen `nb = 5`; **1D segment `W`, `min ≥ 11`** (Cert 3) |
| `H_5_0` | `5` | `6` | $C_5$ | `(0, 0, 1)` ($\langle\mathrm{diag}(1,1,\zeta_5)\rangle$) | `3 / 2` | **Yes** | `K ≤ 7` | Non-degen `nb = 6`; full-dim $W$, `K = 7` excluded `[num]` |
| `H_5_1` | `5` | `6` | $C_5$ | `(0, 1, 2)` ($\langle\mathrm{diag}(1,\zeta_5,\zeta_5^2)\rangle$) | `3 / 2` | No | `K ≤ 7` | Non-degen `nb = 6`; broad 4D viable island, `K = 7` excluded `[num]` |
| `H_6_0` | `6` | `7` | $C_6$ | `(0, 0, 1)` ($\langle\mathrm{diag}(1,1,\zeta_6)\rangle$) | `3 / 2` | **Yes** | `K ≤ 6` | **Fourier `F7` (`7×7 = 49`)** (`min = f_cov = 7`, R7 `[exact]`) |
| `H_6_1` | `6` | `7` | $C_6$ | `(0, 3, 2)` ($\langle\mathrm{diag}(1,-1,\omega)\rangle$) | `6 / 1` | No | `K ≤ 6` | **Exact iso to `F7` via row swap `(1 ↔ 2)`!** (Distinct for $U \neq F_3$) |
| `H_6_2` | `6` | `7` | $C_6$ | `(0, 1, 2)` ($\langle\mathrm{diag}(1,\zeta_6,\zeta_6^2)\rangle$) | `3 / 2` | No | `K ≤ 6` | **Degenerate** (`nb = 3`, contains $H_{3,1}$); viable for general $U$ |

3. **Exact $F_3$ Stabilizer Dichotomy:** Because $\mathrm{diag}(1, \omega, \omega^2) F_3$ permutes the columns of $F_3$, $\mathrm{Stab}_{PT(3)}(F_3) = H_{3,1}$. Consequently:
   - `H_3_1` collapses to `1 + 3/3 = 2` bases at $F_3$, and `H_6_2` (which contains $H_{3,1}$) collapses to `1 + 6/3 = 3` bases.
   - Although `H_6_1` and `H_6_0` are inequivalent subgroups of $PT(3)$ (generating completely different 4D families away from $F_3$), in $PT_6(3)$ they satisfy the exact order-18 coset identity $H_{6,1}\cdot H_{3,1} = P_{12} H_{6,0} P_{12}\cdot H_{3,1}$, giving a **ray-by-ray unitary equivalence `H_6_1(F_3) ≅ H_6_0(F_3) = F7`** via the row transposition $P_{12}$ (`verify_sibling_families_r10.py [1/7]` and `[3/7]`).

### 3.2 Theorem S2: Global 1-Axis Continuum Uniqueness & All-State Inequality (`[exact]`)

Let $H_{n,0} = \langle\mathrm{diag}(1, 1, \zeta_n)\rangle$ (for **any** $n \ge 1$, or even the full continuous circle $U(1) = \{\mathrm{diag}(1, 1, e^{i\theta})\}$) and let $U \in U(3)$ be **arbitrary**, with columns $u_k = (a_k, b_k, c_k)^T$ ($k = 0, 1, 2$). For each $k \in \{0, 1, 2\}$, define the block-diagonal Hermitian matrices:
$$H^{(0,k)} = \begin{pmatrix} -|a_k|^2 & -a_k b_k^* & 0 \\ -a_k^* b_k & 0 & 0 \\ 0 & 0 & |c_k|^2 \end{pmatrix}, \qquad H^{(1,k)} = \begin{pmatrix} 0 & -a_k b_k^* & 0 \\ -a_k^* b_k & -|b_k|^2 & 0 \\ 0 & 0 & |c_k|^2 \end{pmatrix}.$$
Exact 14-variable integer polynomial arithmetic in `verify_sibling_families_r10.py [2/7]` proves identically for all $v = (z_0, z_1, z_2)^T \in \mathbb{C}^3$ and all $e^{i\theta} = c_\theta + i s_\theta$ ($c_\theta^2 + s_\theta^2 = 1$):
- On $e_0^\perp$ ($z_0 = 0$): $v^\dagger H^{(0,k)} v = |c_k|^2 |z_2|^2 \ge 0$; on $e_1^\perp$ ($z_1 = 0$): $v^\dagger H^{(1,k)} v = |c_k|^2 |z_2|^2 \ge 0$.
- On $(\mathrm{diag}(1, 1, e^{i\theta}) u_k)^\perp$ (where $R + i I := (D_\theta u_k)^\dagger v = 0$):
  $$v^\dagger H^{(0,k)} v = |b_k|^2 |z_1|^2 + P_R R + P_I I - |c_k|^2 |z_2|^2(c_\theta^2 + s_\theta^2 - 1) \;\ge\; 0,$$
  $$v^\dagger H^{(1,k)} v = |a_k|^2 |z_0|^2 + P_R R + P_I I - |c_k|^2 |z_2|^2(c_\theta^2 + s_\theta^2 - 1) \;\ge\; 0.$$
Thus $H^{(i,k)} \in K(w^{(i,k)})^*$ for the constant-column word $w^{(i,k)} = (e_i, u_k, D u_k, \dots, D^{n-1} u_k)$ across **all $n \ge 1$**. Two immediate exact consequences follow:
1. **Universal All-State Inequality:** Summing over $k = 0, 1, 2$ via unitarity of $U$ gives $\sum_k H^{(0,k)} = \mathrm{diag}(-1, 0, 1)$ and $\sum_k H^{(1,k)} = \mathrm{diag}(0, -1, 1)$, hence **`G_{22} \ge \max(G_{00}, G_{11})`** for **every** $n \ge 1$, **every** $U \in U(3)$, and **every** $G \in W_{\mathbb{C}}(\mathcal{F}_{H_{n,0}}(U))$ — generalizing Round 7's `F2-2` facets of `F7` from the single point $(n=6, U=F_3)$ to the entire continuum!
2. **Global Maximally-Entangled Uniqueness (Necessity `⇒` for all $n \ge 1$):** At $G = I_3/3$, $\mathrm{Tr}(I_3 H^{(0,k)}) = |c_k|^2 - |a_k|^2 \ge 0$ and $\mathrm{Tr}(I_3 H^{(1,k)}) = |c_k|^2 - |b_k|^2 \ge 0$ ($k = 0, 1, 2$) each sum to $0$, forcing $|a_k|^2 = |b_k|^2 = |c_k|^2 = 1/3$ for all $k$. By Haagerup's `3×3` complex Hadamard uniqueness (also certified symbolically in `[2/7]`), **`I_3/3 ∈ W_C(F_{H_{n,0}}(U)) ⇒ U ~ F_3`** (mod left/right phases and column permutations) for **EVERY $n \ge 1$**: no unitary inequivalent to $F_3$ can ever support $I_3/3$ in any 1-axis family! *(Converse `⇐`: exact `⇔` holds for $n \in \{3, 4, 6\}$ — and every multiple of $3$ or $4$ by monotonicity of $W_{\mathbb{C}}$ under adding bases — via `[3/7]` (`Hesse 4×12`, `F7 7×7`) + Cert 2 (`H_4_0(F_3)`), and holds `[numerical]` for $n = 5$; by contrast, $I_3/3 \notin W_{\mathbb{C}}(\mathcal{F}_{H_{n,0}}(F_3))$ for $n = 1, 2$ even at $U = F_3$.)*

### 3.3 Exact Zero-Float Certificates Over $\mathbb{Q}(i, \sqrt{3}) = \mathbb{Q}(\zeta_{12})$ (`[exact]`)

All four compressed certificates (`298,394 B` = `0.285 MiB` total) are independently verified from scratch with zero floats in `verify_sibling_families_r10.py [4/7]–[6/7]`:

1. **`certs/cert_w_empty_siblings_r10.json.gz` (`1,325 B`):** Five strict Farkas dual certificates ($B_r^\dagger H_w B_r \succ 0$ exact `2×2` Sylvester PD on every ray of every word $w \in S$, and $-\sum_{w \in S} H_w \succ 0$ exact `3×3` PD) proving $W_{\mathbb{C}} = \emptyset$ over **all** states and POVMs:
   - `H_3_1(H_0)` (`m=4`, rational $H_0$, `|S|=24`, scale `256`),
   - `H_3_1(U_{Qi,345})` (`m=4`, genuinely complex $J \neq 0$ unitary in $\mathbb{Q}(i)$, `|S|=9`, scale `16`),
   - `H_3_0(H_0)` (`m=4`, Hesse 1-axis at $H_0$, `|S|=12`, scale `128`),
   - `H_4_0(H_0)` (`m=5`, $C_4$ 1-axis at $H_0$, `|S|=18`, scale `32`),
   - `H_4_2(H_0)` (`m=5`, $C_4$ `[0,1,2]` at $H_0$, `|S|=12`, scale `16`).
2. **`certs/cert_h40_f3_allstate_q12.json.gz` (`6,744 B`):** Complete **all-state** solution of `H_4_0(F_3)` (`m = 5`, $C_4$ 1-axis $\langle\mathrm{diag}(1,1,i)\rangle$ at $F_3$, `nr = 15, nl = 78`):
   - **Exact $W$-Rigidity (`W_C(H_4_0(F_3)) = {I_3/3}`):** `18` exact traceless $\mathbb{Z}[i, \sqrt{3}]$ word cuts (`6` universal 1-axis cuts weight `4` + `12` $C_4 \times C_3$ orbit cuts of `H_seed` on `(2,0,2,2,0)` weight `1`) satisfy $\sum w_i H_i = 0$ identically and exact $\mathbb{Q}(\sqrt{3})$-RREF rank `= 8`, forcing $W_{\mathbb{C}} \subseteq \{I_3/3\}$. Conversely, `72` exact $C_4$-orbit decompositions (`57` interior `psd2` + `15` boundary `rank1` with positive $\mathbb{Z}[\sqrt{3}]$ weights) cover all `243/243` words, proving $I_3/3 \in W_{\mathbb{C}}$.
   - **Exact All-State Lower Bound (`min_POVM ≥ f_cov ≥ 17`):** `17` distinct words with `C(17,2) = 136` strict pair separators at $I_3/3$ prove **`min_POVM(H_4_0(F_3), G) ≥ 17`** for all states $G \in W_{\mathbb{C}}$ and all arbitrary finite complex Bob POVMs (excluding `5×8` through `5×16` completely).
3. **`certs/cert_h42_f3_allstate_q12.json.gz` (`8,983 B`):** Complete **all-state** geometry and lower bound of `H_4_2(F_3)` (`m = 5`, $C_4$ $\langle\mathrm{diag}(1, i, -1)\rangle$ at $F_3$, `nr = 15, nl = 93`):
   - **Exact 1D Line Segment Theorem (`W_C(H_4_2(F_3)) = conv{I_3/3, diag(4/11, 3/11, 4/11)}`):** `24` exact segment-plane cuts (`C_4 × C_3` orbits of two pure-$\mathbb{Z}[i]$ seeds on `(0,0,0,2,1)` and `(2,0,0,2,1)`, all satisfying $H_{11} = 0$ and $H_{00} + H_{22} = 0$) have $\sum H_i = 0$ and exact $\mathbb{Q}(\sqrt{3})$-RREF rank `= 7`, forcing $G_{01} = G_{02} = G_{12} = 0$ and $G_{00} = G_{22}$, i.e. $G = \mathrm{diag}(t, 1-2t, t)$. Explicit endpoint facets $H_{\mathrm{bot}} \in \mathbb{H}_3(\mathbb{Z}[i])$ on `(1,0,0,2,1)` (`6t - 2 ≥ 0`) and $H_{\mathrm{top}} \in \mathbb{H}_3(\mathbb{Z}[i,\sqrt{3}])$ on `(2,1,2,1,2)` (`4 - 11t ≥ 0`) force $t \in [1/3, 4/11]$. Conversely, `72` $C_4$-orbits at $G_0 = I_3/3$ (`63 psd2 + 9 rank1`) and `72` $C_4$-orbits at $G_1 = \mathrm{diag}(4/11, 3/11, 4/11)$ (`60 psd2 + 12 rank1`) cover all `243/243` words at both endpoints, proving the entire 1D segment equals $W_{\mathbb{C}}$ by convexity.
   - **Exact All-State Lower Bound (`min_POVM ≥ f_cov ≥ 11`):** `11` distinct words with `C(11,2) = 55` strict pair separators, **each simultaneously satisfying BOTH $\mathrm{Tr}(H G_0) < 0$ AND $\mathrm{Tr}(H G_1) < 0$**, prove by linearity of trace that **`min_POVM(H_4_2(F_3), G) ≥ 11`** at **every** state $G \in W_{\mathbb{C}}$ (excluding `5×8`, `5×9`, and `5×10` across all states & POVMs). *(At $I_3/3$, exact numerical CG gives `f_cov = 18.0, MILP = 19` `[numerical]`.)*
4. **`certs/cert_nonmax_only_h60_q12.json.gz` (`281,342 B`):** Exact **strictly non-maximal-only viable configuration** `H_6_0(U_{Qi,2021})` (`m = 7`, $C_6$ 1-axis at Gaussian-rational CKM unitary $U = U(\arctan\frac{20}{21}, \arctan\frac{3}{4}, \arctan\frac{20}{21}, \frac{\pi}{2}) \in \frac{1}{4205}\mathbb{Z}[i]^{3\times 3}$, `nr = 21, nl = 150`):
   - **Exact $I_3/3 \notin W_{\mathbb{C}}$:** Universal 1-axis dual $H^{(0,0)}$ on `(0,0,0,0,0,0,0)` has exact $\mathrm{Tr}(H) = -183,767 < 0$ (consistent with Theorem S2!).
   - **Exact $G_0 = \mathrm{diag}(3/10, 3/10, 4/10) \in W_{\mathbb{C}}$:** `390` strictly interior `psd2` $C_6$-orbits cover all `2,187/2,187` words!
   - **Exact Lower Bound at $G_0$:** `10`-clique (`45/45` strict pair separators) proves **`min_POVM(H_6_0(U_{Qi,2021}), G_0) ≥ 10 > 6`** (no `7×6` game at $G_0$).

---

## 4. Full 4D General-Unitary Scan, $F_3$ Phase Transition & Standouts (`[numerical]` + `[negative search]`)

### 4.1 Complete 10-Family Initial Scan (`3,630` Configurations, `results/sibling_scan_initial_r10.json`)

Every class was scanned across algebraic seeds (`39`), 4D complex $U(3)$ CKM interior (`180` for $m \le 6$, `120` for $m=7$), 3D real $SO(3)$ (`120`/`80`), and boundary/zero-entry strata (`60`/`40`):

| Class | `m` | Target `< 45` | Tested | Degen | `live_I` | `live_W_only` | `W_empty` | `dead_I_not_Wchk` | Best `lb` Seen | Alarms |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `H_3_0` | `4` | `K ≤ 11` | `399` | `1` | `2` ($F_3$ only) | `0` | `202` | `194` | `12.0` (Hesse) | **`0`** |
| `H_3_1` | `4` | `K ≤ 11` | `399` | `2` | `0` | `0` | `196` | `201` | — | **`0`** |
| `H_4_0` | `5` | `K ≤ 8` | `399` | `4` | `2` ($F_3$ only) | `0` | `393` | `0` | `9.0` (cap; `17` exact) | **`0`** |
| `H_4_1` | `5` | `K ≤ 8` | `399` | `6` | `5` ($F_3, H_0, \dots$) | `0` | `388` | `0` | `9.0` (Cabello) | **`0`** |
| `H_4_2` | `5` | `K ≤ 8` | `399` | `4` | `2` ($F_3$ only) | `0` | `393` | `0` | `9.5` (`11` exact) | **`0`** |
| `H_5_0` | `6` | `K ≤ 7` | `399` | `1` | `2` ($F_3$ only) | `5` | `391` | `0` | `K=7` refuted (`7/7`) | **`0`** |
| `H_5_1` | `6` | `K ≤ 7` | `399` | `0` | `20` | `27` | `352` | `0` | `K=7` refuted (`47/47`) | **`0`** |
| `H_6_0` | `7` | `K ≤ 6` | `279` | `4` | `2` ($F_3$ only) | `5` | `268` | `0` | `7.0` (`F7`; `K=6` ref `7/7`) | **`0`** |
| `H_6_1` | `7` | `K ≤ 6` | `279` | `4` | `16` | `36` | `223` | `0` | `7.0` (`≅ F7`; `K=6` ref `52/52`) | **`0`** |
| `H_6_2` | `7` | `K ≤ 6` | `279` | `6` | `32` | `19` | `222` | `0` | `K=6` refuted (`51/51`) | **`0`** |
| **Total** | — | — | **`3,630`** | `32` | `83` | `92` | `3,028` | `395` | — | **`0`** |

*(Note: For `m = 4`, the `395` points labeled `dead_I_not_Wchk` had high dead-word fraction at $I_3/3$; unconditional non-maximal `solve_W_active` follow-up was run on `80` fresh Haar/near-$F_3$ probes each for `H_3_0`, `H_3_1`, `H_4_0` in `sibling_probe_discoveries_r10.json` — **`0/240`** viable!)*

### 4.2 Sharp `n = 4 → 5` Phase Transition Around $F_3$ & Continuous Optimization (`results/sibling_deep_dive_r10.json`, `results/sibling_probe_discoveries_r10.json`)

1. **Radial $F_3$-neighborhood scan (`40` random 4D unit directions per class at $\varepsilon \in \{0.005, 0.02, 0.05, 0.12\}$):**
   - `H_3_0` ($n=3$, Hesse): **`0/40`** `live_I`, **`0/40`** `live_W_only`, `40/40` `W_empty` ($W_{\mathbb{C}}(F_3) = \{I_3/3\}$ is rigid).
   - `H_4_0` ($n=4$, $C_4$ 1-axis): **`0/40`** `live_I`, **`0/40`** `live_W_only`, `40/40` `W_empty` ($W_{\mathbb{C}}(F_3) = \{I_3/3\}$ is rigid, Cert 2!).
   - `H_4_2` ($n=4$, $C_4$ `[0,1,2]`): **`0/40`** `live_I`, **`0/40`** `live_W_only`, `40/40` `W_empty` ($W_{\mathbb{C}}(F_3)$ is a 1D line segment, Cert 3!).
   - `H_5_0` ($n=5$, $C_5$ 1-axis): **`0/40`** `live_I` (Theorem S2!), **`39/40`** `live_W_only` (`10, 10, 10, 9`), `1/40` `W_empty`!
   - `H_6_0` ($n=6$, `F7`): **`0/40`** `live_I` (Theorem S2!), **`40/40`** `live_W_only` (`10, 10, 10, 10`), `0/40` `W_empty`!
   - **Geometric explanation:** For $n = 3, 4$, $W_{\mathbb{C}}(H_{n,0}(F_3)) = \{I_3/3\}$ has dimension `0`, so any perturbation destroys $W_{\mathbb{C}}$. At $n = 5, 6$, $W_{\mathbb{C}}(H_{n,0}(F_3))$ opens to full dimension (`G_{22} ∈ [1/3, 0.4222]` for `H_5_0`, `[1/3, 2/5]` for `H_6_0`), so **every** small perturbation leaves $I_3/3 \notin W_{\mathbb{C}}$ (Theorem S2) while retaining a full 4D halo of strictly non-maximal-only viable configurations (exemplified exactly by Cert 4)!
2. **Nelder–Mead continuous viability optimization (`24` runs, `2,319` evaluations across `H_3_0, H_3_1, H_4_0, H_4_2`):**
   - `H_3_0`, `H_3_1`, `H_4_0`: **`0/18`** non-$F_3$ viable configurations found (best losses `0.0219` near $F_3$ for `H_3_0`/`H_4_0`, `0.1084` for `H_3_1`).
   - `H_4_2`: `OPT [H_4_2/real_sym]` discovered a tiny strictly non-maximal-only viable real sliver at CKM `(0.653737, 0.610771, 0.780235, 0.0)` (`I_3/3 ∉ W`, `G_diag ≈ (0.3378, 0.3345, 0.3277)`), which has **`clq ≥ 25`** (far above `8`, zero threat to `5×8`).
3. **Standout deep-dive cover highlights (`results/sibling_deep_dive_r10.json` `[numerical]`):**
   - Positive controls matched verbatim: `H_3_0(F_3)` (`clq=12, LP=[12,12], MILP=12`), `H_4_1(F_3)` (`clq=9, LP=[9,9], MILP=9`), `H_4_1(H_0)` (`clq=9, LP=[10.5,10.5], MILP=11`), `H_6_0(F_3)` & `H_6_1(F_3)` (`LP=[7,7], MILP=7`).
   - Non-benchmark standouts all sit well above `< 45`: `H_4_0(F_3)` (`clq=17, LP≥28.2, MILP=48`), `H_4_2(F_3)` (`LP=[18,18], MILP=19` at $I_3/3$; `LP≥15.67` at $G_1$), `H_5_1(U_{peres,p1})` (`LP=[32.5,32.5], MILP=33`), `H_5_0(F_3slice_d75)` (`clq=17`), `H_6_0(U_{Qi,2021})` at `diag(3,3,4)/10` (`clq=17`, `10`-clique exact), `H_6_2(U_{peres,p2})` (`MILP=50`).

---

## 5. Verification, Hostile Controls & Artifact Manifest (`[exact]`)

Running `bash verify_all.sh` (sandboxed, stock `/usr/bin/python3 -B` 3.9.6, `~0.7 s`) enforces:
1. **Tree hygiene:** `0` `__pycache__`, `.pyc`, `.tmp`, `.so`, `.dylib`, or Mach-O/ELF binaries anywhere in `round10/sibling_families/`.
2. **SHA-256 integrity:** `shasum -a 256 -c SHA256SUMS` across all scripts, results, certs, and `REPORT.md`.
3. **AST audit of `verify_sibling_families_r10.py`:** stdlib-only imports (`copy, fractions, gzip, hashlib, itertools, json, math, os, sys, time`), `0` float literals, `0` `float()` calls, `0` unused top-level definitions.
4. **CLI & optimization refusal (`3/3`):** refuses `-O`, `PYTHONOPTIMIZE=1`, and `--bogus`.
5. **Exact `[1/7]–[7/7]` replay + `41/41` non-vacuous hostile negative controls:** JSON dup-key/float/`NaN`/`Inf`/`bool`/`None`/`str` (`NC01–NC08`), exact PD/PSD Sylvester traps (`NC09–NC13`), Cert 1 Farkas tampers (`NC14–NC19`), Cert 2 `H_4_0` tampers including forged `H_elements`, forged `U_cols`, and forged non-group `perm` (`NC20–NC28d`), Cert 3 `H_4_2` tampers including `NC32` (preserving `Tr(H G_0) < 0` while violating `Tr(H G_1) < 0`!) (`NC29–NC33`), and Cert 4 / positive-control tampers (`NC34–NC38`).
