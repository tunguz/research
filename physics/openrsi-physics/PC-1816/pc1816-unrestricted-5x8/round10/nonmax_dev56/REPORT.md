# Round 10 — Line 3 (`round10/nonmax_dev56/`): Observed Non-Maximal Entanglement Deviations for Viable `m = 5` and `m = 6` Alice Settings

## 1. Executive Verdict

We give attained lower bounds on how non-maximal the shared two-qutrit state (reduced state $G = \rho_A \succ 0$, $\operatorname{Tr}(G) = 1$) can be for viable $m = 5$ and $m = 6$ Alice measurement configurations ($G \in W_{\mathbb{C}}(\mathcal{A})$), and whether pushing $G$ away from $I_3/3$ can reduce Bob's required general-POVM setting count toward $5\times 8$ or $6\times 7$ (beating the $45$-setting Cabello $5\times 9$ record).

1. **Universal Exact Bounds (`[exact]`, Theorem U1):** For **every** $m \ge 1$, **every** finite collection of complex POVMs $\mathcal{A} = \{E_{x,a}\}$ on $\mathbb{C}^3$ (any outcome counts $k_x \ge 1$, any ranks), and **every** viable state $G \in W_{\mathbb{C}}(\mathcal{A})$:
   $$\lambda_{\max}(G) \le \frac{2}{3} \qquad\text{and}\qquad \lambda_{\min}(G) > 0.$$
   In particular, no rank-1 or rank-2 (qubit-projected) state is ever viable, and $\lambda_{\max} \le 2/3$ strictly tightens the Round 8 single-word Born-averaged SOS eigenvalue upper bounds ($0.7416$ at $m=5$, $0.7958$ at $m=6$) with a 5-line elementary proof.
2. **Attained deviations at `m = 5` and `m = 6` (`[exact]` + `[numerical]`):**
   - **`m = 5` (`5×8` target).** The searches sampled $U(3)^5$, $SO(3)^5$ and four-outcome or mixed rank-one POVMs. The largest sampled deviations were close to the E57 benchmark.
     - Complex ONBs ($U(3)^5$): sample maximum $d_F = 0.081624$ (`trG2 = 0.34000`, $d_\infty = 0.06245$, $s_3/s_1 = 0.8391$); **exact $\mathbb{Q}(i)$ rational Cayley certificate `rec_m5_U3` achieves $d_F = 0.081004$** ($d_F^2 = 2460610129/375000000000 > 2/363$), barely $+10\%$ above the `E57` library record `diag(3,4,4)/11` ($d_F = \sqrt{6}/33 = 0.074227$, $d_\infty = d_{\mathrm{tr}} = 2/33 = 0.060606$, which explains the prior `~0.06` benchmark) and $5\times$ below the Heron entanglement-witness threshold ($d_F = 1/\sqrt{6} \approx 0.40825$).
     - Real ONBs ($SO(3)^5$): sample maximum $d_F(W_{\mathbb{C}}) = 0.025731$ ($W_{\mathbb{R}} = 0.016813$); **exact $\mathbb{Q}$ Cayley certificate `rec_m5_SO3` achieves $d_F(W_{\mathbb{C}}) = 0.025215$ and $d_F(W_{\mathbb{R}}) = 0.014610$** ($>3.5\times$ the `Real-5` library $W_{\mathbb{R}}$ max $0.004114$).
     - General $4$-outcome / mixed rank-1 POVMs (`33334`, `33344`, `44444`): the mixed `33334` sample reached a similar value to the ONB sample ($d_F = 0.081758$ numerical; **exact $\mathbb{Q}(i)$ Stiefel POVM certificate `rec_m5_mix_33334`: $d_F = 0.081519$**), while the pure `44444` sample attained smaller values ($d_F = 0.033374$ complex, $0.026099$ real) across $4^5 = 1{,}024$ words.
   - **`m = 6` (`6×7` target).** The largest sampled complex-basis deviation was more than twice the largest in the five-basis sample.
     - Complex ONBs ($U(3)^6$): sample maximum $d_F = 0.182222$ (`trG2 = 0.36654`, $d_\infty = 0.14414$, $\lambda_{\max} = 0.4373$, $\lambda_{\min} = 0.1892$, $s_3/s_1 = 0.6577$, $+37\%$ above `E57_nonI3` $0.132681$); **exact $\mathbb{Q}(i)$ Cayley certificate `rec_m6_U3` achieves $d_F = 0.178867$** ($d_F^2 = 959801/30000000$).
     - Real ONBs ($SO(3)^6$): sample maximum $d_F(W_{\mathbb{C}}) = d_F(W_{\mathbb{R}}) = 0.144051$ ($2.15\times$ the `real2` library max $0.066985$); **exact $\mathbb{Q}$ Cayley certificate `rec_m6_SO3` achieves $d_F = 0.136366$** ($d_F^2 = 278935441/15000000000$).
     - Mixed `333334` witnesses attained $0.180925$ in the complex sample and $0.144652$ in the real sample.
3. **Sampled Bob-setting lower bounds (`[numerical]`).** The bounds cleared $T(5)=8$ or $T(6)=7$ for 22 witnesses and 48 points on eight paths. Clique lower bounds were nondecreasing at the six sampled points on each path. For E57 `[0,10,11,16,21]`, the converged fractional-cover estimates were 15, 24, 27, 33, 33, 33. For Real-5 the clique lower bounds rose from 10 to 31. These observations leave the unrestricted non-maximally entangled cases open.

---

## 2. Standardized Metrics & Theorem U1 (`[exact]`)

For a shared two-qutrit state with Alice reduced density matrix $G = \rho_A \succeq 0$, $\operatorname{Tr}(G) = 1$, and eigenvalues $\lambda_{\max} = \lambda_1 \ge \lambda_2 \ge \lambda_3 = \lambda_{\min}$ (Schmidt coefficients $s_i = \sqrt{\lambda_i}$):

$$d_F(G) = \left\|G - \frac{I_3}{3}\right\|_F = \sqrt{\operatorname{Tr}(G^2) - \frac{1}{3}}, \qquad d_\infty(G) = \max_i \left|\lambda_i - \frac{1}{3}\right|, \qquad d_{\mathrm{tr}}(G) = \frac{1}{2}\left\|G - \frac{I_3}{3}\right\|_1, \qquad \frac{s_3}{s_1} = \sqrt{\frac{\lambda_{\min}}{\lambda_{\max}}}.$$

**Reference benchmarks (`[literature]` / `[exact]`):**
- Maximally entangled state $I_3/3$: $d_F = 0$, $\operatorname{Tr}(G^2) = 1/3$, $s_3/s_1 = 1$.
- Heron $G$-entanglement threshold (`[literature]`): $\operatorname{Tr}(G^2) < 1/2 \iff d_F < 1/\sqrt{6} \approx 0.40825$.
- Round 8 single-word Born-averaged all-$\mathbb{C}^d$ SOS bounds (`[exact]`): $m=5 \implies \operatorname{Tr}(G^2) \le 9/16$ ($d_F \le 0.4787$, $\lambda_{\max} \le 0.7416$); $m=6 \implies \operatorname{Tr}(G^2) \le 16/25$ ($d_F \le 0.5538$, $\lambda_{\max} \le 0.7958$).

### Theorem U1 (`[exact]`): Universal Eigenvalue Bounds for All Finite Complex POVMs on $\mathbb{C}^3$

> **Theorem U1.** Let $m \ge 1$ and let $\mathcal{A} = (\{E_{x,a}\}_{a=1}^{k_x})_{x=1}^m$ be any finite collection of complex POVMs on $\mathbb{C}^3$ ($E_{x,a} \succeq 0$, $\sum_{a=1}^{k_x} E_{x,a} = I_3$). For every state $G \succeq 0$ with $\operatorname{Tr}(G) = 1$ in the complex viability cone $W_{\mathbb{C}}(\mathcal{A})$ (meaning for every outcome word $w = (a_1,\dots,a_m)$ there exist PSD matrices $M_1,\dots,M_m \succeq 0$ with $\operatorname{Tr}(M_x E_{x,a_x}) = 0$ and $\sum_{x=1}^m M_x = G$):
> 1. $\lambda_{\max}(G) \le \frac{2}{3}$.
> 2. $\lambda_{\min}(G) > 0$ (no rank-1 or rank-2 state is viable).

**Proof (`[exact]`):**
1. **($\lambda_{\max}(G) \le 2/3$):** Let $|e_1\rangle$ be a unit top eigenvector of $G$, so $\langle e_1|G|e_1\rangle = \lambda_{\max}(G)$. For each setting $x$, expand every POVM element spectrally as $E_{x,a} = \sum_r p_{x,a,r} |u_{x,a,r}\rangle\langle u_{x,a,r}|$ with $p_{x,a,r} > 0$ and $\|u_{x,a,r}\| = 1$. Completeness $\sum_{a,r} p_{x,a,r} |u_{x,a,r}\rangle\langle u_{x,a,r}| = I_3$ gives $\sum_{a,r} p_{x,a,r} |\langle e_1|u_{x,a,r}\rangle|^2 = 1$ and $\sum_{a,r} p_{x,a,r} = \operatorname{Tr}(I_3) = 3$. By averaging, there exists an outcome $a_x$ and unit eigenvector $u_x \in \operatorname{ran}(E_{x,a_x})$ with $|\langle e_1|u_x\rangle|^2 \ge 1/3$. For the word $w = (a_1,\dots,a_m)$, any $M_x \succeq 0$ with $\operatorname{Tr}(M_x E_{x,a_x}) = 0$ satisfies $M_x |u_x\rangle = 0$, hence $M_x \preceq \operatorname{Tr}(M_x)(I_3 - |u_x\rangle\langle u_x|)$ and
   $$\langle e_1|M_x|e_1\rangle \le \operatorname{Tr}(M_x)\bigl(1 - |\langle e_1|u_x\rangle|^2\bigr) \le \frac{2}{3}\operatorname{Tr}(M_x).$$
   Summing over $x = 1,\dots,m$ yields $\lambda_{\max}(G) = \langle e_1|G|e_1\rangle \le \frac{2}{3}\sum_x \operatorname{Tr}(M_x) = \frac{2}{3}\operatorname{Tr}(G) = \frac{2}{3}$.
2. **($\lambda_{\min}(G) > 0$):** Suppose for contradiction $\lambda_{\min}(G) = 0$. If $\operatorname{rank}(G) = 1$, $G = |\psi\rangle\langle\psi|$; for each $x$ pick $(a_x, r)$ with $\langle\psi|u_{x,a_x,r}\rangle \ne 0$, forcing $M_x = 0$ for all $x$, contradicting $\sum_x M_x = G \ne 0$. If $\operatorname{rank}(G) = 2$, let $|v\rangle \in \ker(G)$ ($\|v\| = 1$) and $V = v^\perp \cong \mathbb{C}^2$, so $G = \frac{1}{2}(I_V + \vec{r}\cdot\vec{\sigma}_V)$ with $\|\vec{r}\| < 1$. For every $(x, a, r)$, let $\tilde{q}_{x,a,r} \in V$ be the unique vector (up to phase) orthogonal to $P_V u_{x,a,r}$ with $\|\tilde{q}_{x,a,r}\|^2 = w_{x,a,r} := \|P_V u_{x,a,r}\|^2 = 1 - |\langle v|u_{x,a,r}\rangle|^2$. Completeness $\sum_{a,r} p_{x,a,r} |u_{x,a,r}\rangle\langle u_{x,a,r}| = I_3$ projected to $V$ and conjugated by the $2\times 2$ symplectic rotation $J = \begin{pmatrix}0 & -1\\ 1 & 0\end{pmatrix}$ yields $\sum_{a,r} p_{x,a,r} |\tilde{q}_{x,a,r}\rangle\langle\tilde{q}_{x,a,r}| = I_V$, so the unit Bloch vectors $\vec{b}_{x,a,r} \in S^2$ of $|q_{x,a,r}\rangle = \tilde{q}_{x,a,r}/\sqrt{w_{x,a,r}}$ (for $w_{x,a,r} > 0$) satisfy $\sum_{w > 0} p_{x,a,r} w_{x,a,r} \vec{b}_{x,a,r} = \vec{0}$. Choose $\vec{n} \in \mathbb{R}^3 \setminus \{\vec{0}\}$ satisfying $\vec{n}\cdot\vec{r} \le 0$ and avoiding the finitely many planes $\vec{b}_{x,a,r}^\perp$. Then for each $x$ there exists $(a_x, r_x)$ with $w_{x,a_x,r_x} > 0$ and $\vec{n}\cdot\vec{b}_{x,a_x,r_x} > 0$. On word $w = (a_1,\dots,a_m)$, $\operatorname{supp}(M_x) \subseteq V \cap u_{x,a_x,r_x}^\perp = \mathbb{C}|q_{x,a_x,r_x}\rangle$, so $M_x = c_x |q_{x,a_x,r_x}\rangle\langle q_{x,a_x,r_x}|$ ($c_x \ge 0$, $\sum_x c_x = 1$), giving $\vec{n}\cdot\vec{r} = \operatorname{Tr}(G(\vec{n}\cdot\vec{\sigma}_V)) = \sum_x c_x (\vec{n}\cdot\vec{b}_{x,a_x,r_x}) > 0$, contradiction. $\square$

The standalone verifier checks the exact $\mathbb{Q}$ premise $\max_a |V_{j,a}|^2/\|V_{:,a}\|^2 \ge 1/3$ across all $28$ exact rational POVMs in Cert 2 and checks exact characteristic-polynomial separation $\lambda_{\max}(G) < 2/3$ and $\lambda_{\min}(G) > 0$ on every certified state.

---

## 3. Phase 1: Library Baseline Survey (`[numerical]` + `[exact]` Cert 1)

The Round 12 projector comparison identifies Cabello with E57 `[0,10,13,18,21]` and Hesse+B1 with `[0,1,10,12,14]`. Cert 1 uses the historical key `cabello5_W_singleton` for its Hesse+B1 duals. The nine-setting result for Cabello uses its own [fixed-basis proof](../../../pc1816-variable-state/PROOF.md). The round-eight [Hesse+B1 control](../../round8/m56_bounds/REPORT.md) establishes maximal-state feasibility for the singleton claim.

We evaluated **`100` unique viable `m = 5, 6` projective library configurations** (`17` at $m=5$, `83` at $m=6$) from `E57`, `real2`, `gauss2`, `u12`, `Cabello-5`, `Real-5`, `F7-1`, and `4MUB+1/2` over the full 8D complex Hermitian slice $W_{\mathbb{C}}(\mathcal{A})$ (and $W_{\mathbb{R}}(\mathcal{A})$ for real $\mathcal{A}$) via active-set Clarabel SOCP + multi-start Frank-Wolfe ascent (`phase1_library_baseline_r10.py`, `433.94 s`, `tol = 1e-9`; logged in `results/phase1_library_baseline_r10.{json,jsonl}`). Prior library closures confirm zero non-singleton deviation in `Peres-33` (`0` $m=5$; `1` $m=6$ `b6` with $W = \{I_3/3\}$), `Klein` (`0` $m=5,6$), `Valentiner` (`6` $m=5$ + `61` $m=6$ `hesse4_plus1/2` all $d_F = 0$), and Round 9 twisted lattices (`0` $m=5,6$).

| $m$ | Library / Tag | Basis indices | $I_3/3 \in W_{\mathbb{C}}$ | $\max d_F(W_{\mathbb{C}})$ | $\operatorname{Tr}(G^2)$ | $d_\infty = d_{\mathrm{tr}}$ | $\lambda_{\max}$ | $\lambda_{\min}$ | $s_3/s_1$ | Claim |
|---:|---|---|:---:|---:|---:|---:|---:|---:|---:|---|
| 5 | `E57` (`u12 [0,19,21,43,53]`) | `[0,10,11,16,21]` | Yes | **`0.074227`** ($\sqrt{6}/33$) | `0.338843` ($41/121$) | **`0.060606`** ($2/33$) | `0.3636` ($4/11$) | `0.2727` ($3/11$) | `0.8660` | `[exact]` Cert 1 |
| 5 | `Cabello-5` (`E57`; `u12 [0,19,25,47,53]`) | `[0,10,13,18,21]` | Yes | `0.063461` | `0.337361` | `0.051255` | `0.3655` | `0.2821` | `0.8784` | `[numerical]` |
| 5 | `E57` | `[0,10,11,12,16]` | Yes | `0.051232` | `0.335958` | `0.041831` | `0.3542` | `0.2915` | `0.9071` | `[numerical]` |
| 5 | `Real-5` (`real2`) | `[0,22,23,24,25]` | Yes | `0.022790` ($W_{\mathbb{R}}$: `0.004114`) | `0.333853` | `0.016967` | `0.3503` | `0.3204` | `0.9564` | `[numerical]` |
| 5 | `Hesse+B1` (`E57`) | `[0,1,10,12,14]` | Yes | **`0.000000`** ($W_{\mathbb{C}} = \{I_3/3\}$) | `0.333333` | `0.000000` | `0.3333` | `0.3333` | `1.0000` | `[exact]` Cert 1 |
| 6 | `E57_nonI3` (`u12 [1,7,21,23,43,45]`) | `[1,4,11,12,16,17]` | **No** | **`0.132681`** (`0.132375` exact) | `0.350937` | **`0.108333`** ($13/120$) | `0.3875` | `0.2250` | `0.7620` | `[exact]` Cert 1 |
| 6 | `E57` | `[1,4,10,11,15,18]` | Yes | `0.119527` | `0.347620` | `0.091518` | `0.4084` | `0.2418` | `0.7694` | `[numerical]` |
| 6 | `u12` | `[0,1,31,37,55,61]` | Yes | `0.119030` | `0.347501` | `0.095155` | `0.3980` | `0.2382` | `0.7736` | `[numerical]` |
| 6 | `real2` max (real ONBs) | `[0,1,17,22,23,24]` | Yes | `0.066985` | `0.337820` | `0.053726` | `0.3871` | `0.2930` | `0.8700` | `[numerical]` |

- **Exact $\mathbb{Z}[\sqrt{-3}]$ Cert 1 (`certs/cert_library_baselines_exact_r10.json.gz`, `33,556 B`):**
  1. `Hesse+B1 = E57 [0,1,10,12,14]`: `48` traceless $\mathbb{Z}[\sqrt{-3}]^9$ tangent duals with strictly positive integer weights $\sum_k w_k h_k = 0$ and $\mathbb{Q}$-rank $= 8$ (verified by both forward- and reverse-column Fraction RREF) $\implies W_{\mathbb{C}} = \{I_3/3\}$ exactly.
  2. `E57 [0,10,11,16,21]`: exact $G = \operatorname{diag}(3,4,4)/11 \in W_{\mathbb{C}}$ ($d_F^2 = 2/363$, $\operatorname{Tr}(G^2) = 41/121$, $d_\infty = d_{\mathrm{tr}} = 2/33$) across all `243/243` minimal raysets, PLUS an exact separating dual tight at $\operatorname{diag}(3,4,4)/11$ (`val_at_344 == 0`) and strictly negative on $\operatorname{diag}(299,400,400)/1099$.
  3. `E57 [1,4,11,12,16,17]`: exact $I_3/3 \notin W_{\mathbb{C}}$ ($\operatorname{Tr}(H_I) = -671 < 0$) AND exact $G = \operatorname{diag}(1802,3099,3099)/8000 \in W_{\mathbb{C}}$ ($d_F^2 = 1682209/96000000$, $d_F \approx 0.132375$) across all `729/729` minimal raysets.

---

## 4. Phase 2: Unconstrained Maximization Over ONBs & General POVMs (`[numerical]` + `[exact]` Cert 2)

To search unconstrained over all $(\mathcal{A}, G)$ with $G \in W_{\mathbb{C}}(\mathcal{A})$ — including configurations where $I_3/3 \notin W_{\mathbb{C}}(\mathcal{A})$ — we formulated the exact $C_0(w)$-normalized Clarabel interior-margin SOCP $s_w(\mathcal{A}, G) = \max\{s : G - s C_0(w) \in K(w)\}$ where $C_0(w) = \frac{1}{2m}\sum_{x=1}^m P_{u_{x,w_x}^\perp} \in \operatorname{int} K(w)$ (`s_w >= 0 <=> G in K(w)` unconditionally), paired with exact Envelope-Theorem Cayley/Stiefel pullback gradients $\nabla_{u_x} s_w = 2(M_x^* + \frac{s_w}{2m}P_{u_x^\perp})H^* u_x$ (finite-difference verified $< 5\times 10^{-4}$ across real/complex $\times$ $k \in \{3,4\}$) and alternating outer $G$-ascent (`phase2_margin_opt_r10.py`, `phase2_run_all_r10.py`, `phase2b_deep_push_and_povm_r10.py`; `48` total trials across `9` cases, `21` Clarabel-verified viable at `tol = 1e-9` on all $\prod k_x$ words, `19` saved witnesses in `results/phase2_record_witnesses_r10.json`).

### 4.1 Numerical Optimization Summary (`[numerical]`, `results/phase2_all_dev56_r10.{json,jsonl}`)

| Case | Measurement class | Trials / Viab | $I_3/3 \in W_{\mathbb{C}}$ | $\max d_F(W_{\mathbb{C}})$ | $\max d_F(W_{\mathbb{R}})$ | $\operatorname{Tr}(G^2)$ | $d_\infty = d_{\mathrm{tr}}$ | $\lambda_{\max}$ | $\lambda_{\min}$ | $s_3/s_1$ |
|---|---|---:|:---:|---:|---:|---:|---:|---:|---:|---:|
| `A1_m5_SO3` | $m=5$ real ONBs $SO(3)^5$ | 7 / 4 | No | **`0.025731`** | `0.016813` | `0.33399` | `0.02056` | `0.3473` | `0.3128` | `0.9489` |
| `A2_m5_U3` | $m=5$ complex ONBs $U(3)^5$ | 11 / 2 | No | **`0.081624`** | — | `0.34000` | `0.06245` | `0.3847` | `0.2709` | `0.8391` |
| `C1_m5_mix_C` | $m=5$ complex `33334`/`33344` | 6 / 2 | No | **`0.081758`** | — | `0.34002` | `0.06221` | `0.3854` | `0.2711` | `0.8387` |
| `C2_m5_4POVM_C` | $m=5$ complex `44444` POVMs | 3 / 1 | Yes | `0.033374` | — | `0.33445` | `0.02554` | `0.3543` | `0.3078` | `0.9320` |
| `C3_m5_4POVM_R` | $m=5$ real `44444` POVMs | 2 / 1 | No | `0.026099` | `0.015132` | `0.33401` | `0.01983` | `0.3500` | `0.3135` | `0.9464` |
| `B1_m6_SO3` | $m=6$ real ONBs $SO(3)^6$ | 6 / 3 | No | **`0.144051`** | **`0.144051`** | `0.35408` | `0.11721` | `0.4004` | `0.2161` | `0.7347` |
| `B2_m6_U3` | $m=6$ complex ONBs $U(3)^6$ | 8 / 4 | No | **`0.182222`** | — | `0.36654` | `0.14414` | `0.4373` | `0.1892` | `0.6577` |
| `C4_m6_mix_C` | $m=6$ complex `333334` | 4 / 3 | No | `0.180925` | — | `0.36607` | `0.14401` | `0.4339` | `0.1893` | `0.6606` |
| `C5_m6_mix_R` | $m=6$ real `333334` | 1 / 1 | No | `0.144652` | `0.132023` | `0.35426` | `0.11494` | `0.4143` | `0.2184` | `0.7260` |

### 4.2 Exact Zero-Float $\mathbb{Q}/\mathbb{Q}(i)$ Rational Cayley Certificates (`[exact]`, Cert 2)

Every flagship unconstrained record was rationalized to **exact unitary/Stiefel matrices** via the exact Cayley transform $U_{\mathbb{Q}} = (I - A)(I + A)^{-1}$ ($A^\dagger = -A$ over $\mathbb{Q}$ or $\mathbb{Q}(i)$, so $U_{\mathbb{Q}}^\dagger U_{\mathbb{Q}} = U_{\mathbb{Q}} U_{\mathbb{Q}}^\dagger = I_k$ with zero square roots), and certified across **100% of all $\prod k_x$ words** with exact integer $2\times 2$ PSD plane decompositions plus exact $I_3/3 \notin W_{\mathbb{C}}$ separating duals (`certs/cert_unconstrained_records_exact_r10.json.gz`, `2,423,987 B`):

| Record | Exact class | Words | $\operatorname{Tr}(H_I)$ | Exact $d_F^2 \in \mathbb{Q}$ | Exact $d_F$ (floor 6 dec.) | Beat vs. library max |
|---|---|---:|---:|---|---:|---|
| `rec_m5_SO3` | $SO(3,\mathbb{Q})^5$ | 243/243 | `-21` | `953730493/1500000000000` | `0.025215` | $+10.6\%$ vs. `Real-5` $W_{\mathbb{C}}$ (`0.02279`) |
| `rec_m5_SO3` ($W_{\mathbb{R}}$) | $SO(3,\mathbb{Q})^5$ (real $G$) | 243/243 | `-21` | `1601/7500000` | `0.014610` | **$3.55\times$** vs. `Real-5` $W_{\mathbb{R}}$ (`0.00411`) |
| `rec_m5_U3` | $U(3,\mathbb{Q}(i))^5$ | 243/243 | `-312` | `2460610129/375000000000` | `0.081003` | **$+9.1\%$** strictly $> \sqrt{6}/33$ (`E57 m=5`) |
| `rec_m5_mix_33334` | $U(3,\mathbb{Q}(i))^4 \times \mathrm{St}_{3\times 4}(\mathbb{Q}(i))$ | 324/324 | `-15` | `2491979557/375000000000` | `0.081518` | **$+9.8\%$** strictly $> \sqrt{6}/33$ (4-outcome POVM) |
| `rec_m6_SO3` | $SO(3,\mathbb{Q})^6$ | 729/729 | `-453` | `278935441/15000000000` | `0.136366` | **$2.04\times$** vs. `real2 m=6` (`0.06699`) |
| `rec_m6_U3` | $U(3,\mathbb{Q}(i))^6$ | 729/729 | `-25` | `959801/30000000` | `0.178866` | **$+34.8\%$** vs. `E57 m=6` (`0.13268`), **$2.21\times$** $m=5$ |

---

## 5. Phase 2D · Sampled lower bounds on the number of Bob settings (`[numerical]`)

We evaluated Bob's general-POVM cover count lower bounds (`clique_lb`, Farley column-generation LB `cg_lb`, and $k$-partite refutation `kpart_refuted` for $T(5)=8, T(6)=7$) across **all `22` high-deviation witnesses** (`19` complex + `3` $W_{\mathbb{R}}$ witnesses) and **all `8` interior-to-boundary paths $G(t) = (1-t)G_{\mathrm{center}} + t G_{\mathrm{ext}}$ (`48` path points)** (`phase2d_bob_counts_r10.py`, `262.0 s`; `results/phase2d_bob_counts_r10.json`): **`0` alarms (`0/22` witnesses, `0/48` path points)**.

### 5.1 High-Deviation Witness Summary (`22/22` Refuted, `0` Alarms)

- **`m = 5` (target $T(5) = 8$, requires $\le 8$):** `A1_m5_SO3` clique LB `28–29` ($W_{\mathbb{R}}$: `19`); `A2_m5_U3` clique LB **`32`** (at cap); `C1_m5_mix_C` (`33334`/`33344`) clique LB `31`; `C2_m5_4POVM_C` (`44444`) clique LB `32`; `C3_m5_4POVM_R` clique LB `32` ($W_{\mathbb{R}}$: `19`). Every $m=5$ high-deviation witness exceeds $T(5) = 8$ by a factor of $2.4\times$ to $4\times$.
- **`m = 6` (target $T(6) = 7$, requires $\le 7$):** `B1_m6_SO3` clique LB `14–17`; `B2_m6_U3` clique LB `13–14`; `C4_m6_mix_C` clique LB `13–19` (and `4mub_2T_pert`: `clq = 6`, `kpart_refuted = True` $\implies \ge 8$); `C5_m6_mix_R` clique LB `17` ($W_{\mathbb{R}}$: `clq = 6`, `kpart_refuted = True` $\implies \ge 8$).

### 5.2 Six sampled points on each of eight paths

| Path | $m$ | $d_F(t=0 \to 0.999)$ | Clique LB across $t \in \{0, 0.25, 0.5, 0.75, 0.95, 0.999\}$ | Effective LB ($f_{\mathrm{cov}}$ / clique / $k$-part) | Behavior |
|---|---:|---|---|---|---|
| `lib_E57_m5_top` | 5 | `0.0000 -> 0.0742` | `12 -> 14 -> 15 -> 18 -> 18 -> 18` | **converged `f_cov`: `15 -> 24 -> 27 -> 33 -> 33 -> 33`** | Nondecreasing at the six points ($2.2\times$ between endpoints) |
| `lib_Real5_m5` | 5 | `0.0000 -> 0.0228` | `10 -> 30 -> 30 -> 31 -> 31 -> 31` | `10.5 (exact) -> 30 -> 30 -> 31 -> 31 -> 31` | Sharp $3\times$ jump off $I_3/3$ |
| `lib_E57_m6_top_atI3` | 6 | `0.0000 -> 0.1194` | `5 -> 6 -> 6 -> 6 -> 6 -> 6` | `21.0 (exact) -> >=8` (`kpart_refuted` all $t>0$) | Clears 7 at all six points |
| `lib_E57_m6_nonI3` | 6 | `0.1236 -> 0.1327` | `9 -> 9 -> 9 -> 9 -> 9 -> 9` | `>= 9` at all six points (infeasible CG at $t=0.5$) | At least 9 at all six points |
| `opt_A1_m5_SO3` | 5 | `0.0105 -> 0.0257` | `19 -> 25 -> 25 -> 28 -> 28 -> 28` | `19 -> 25 -> 25 -> 28 -> 28 -> 28` | Nondecreasing at the six points |
| `opt_A2_m5_U3` | 5 | `0.0789 -> 0.0816` | `32 -> 32 -> 32 -> 32 -> 32 -> 32` | `32` (at cap) at all six points | Saturated $\ge 32 \gg 8$ |
| `opt_B1_m6_SO3` | 6 | `0.0728 -> 0.1440` | `12 -> 14 -> 15 -> 15 -> 16 -> 17` | `12 -> 14 -> 15 -> 15 -> 16 -> 17` | Nondecreasing at the six points |
| `opt_B2_m6_U3` | 6 | `0.0832 -> 0.1821` | `9 -> 10 -> 11 -> 12 -> 13 -> 14` | `9 -> 10 -> 11 -> 12 -> 13 -> 14` | Strict increase at the six sampled points |

The clique bounds sometimes rose sharply between sampled marginals. On `lib_E57_m6_top_atI3` the method also changed, from a fractional estimate of 21 at $t=0$ to a lower bound of eight at the other five points. These measurements leave the behaviour of the optimal cover between samples undetermined.

---

## 6. Verification, Hostile Controls & Artifact Inventory

Run full end-to-end sandboxed verification on stock `/usr/bin/python3 -B` (Python 3.9+ stdlib only, zero float literals, zero `float()` calls, `~0.5 s`):

```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round10/nonmax_dev56 && bash verify_all.sh
```

`verify_all.sh` enforces:
1. Tree hygiene (`0` `__pycache__`/`.pyc`/`.tmp`/`.DS_Store`).
2. Complete `SHA256SUMS` verification (`shasum -a 256 -c SHA256SUMS` + exact file-count match).
3. AST purity audit of `verify_nonmax_dev56_r10.py` (stdlib-only allowlist, `0` float literals, `0` `float()`/`complex()` calls, `0` vacuous `and False` checks).
4. Runtime guard refusal checks (`3/3`: `-O`, `PYTHONOPTIMIZE=1`, `--bogus` all rejected with non-zero exit).
5. Standalone verification (`verify_nonmax_dev56_r10.py --selftest`): algebraic `E57` generation (`57` rays, `22` ONBs), Cert 1 (`33,556 B`, SHA-256 `8450036b4841...`), Cert 2 (`2,423,987 B`, SHA-256 `10855c1a0343...`, dual-method forward Sylvester + reverse-`(2,1,0)` `Fraction` $LDL^\dagger$ reconstruction, all `3,726` exact word/rayset decompositions across Cert 1 + Cert 2), zero-float `Fraction` receipt reconciliation (`P1=100`, `P2=48/21/19`, `P2D=22+8(48 pts), 0 alarms`), and **`38/38` non-vacuous built-in hostile negative controls** routed through real verifier routines.

### File Inventory (`round10/nonmax_dev56/`)

- `verify_nonmax_dev56_r10.py` — Standalone stock-Python-3.9 zero-float stdlib verifier + `38/38` built-in hostile negative controls.
- `verify_all.sh` — Complete reproducible verification harness.
- `certs/cert_library_baselines_exact_r10.json.gz` (`33,556 B`) — Exact $\mathbb{Z}[\sqrt{-3}]$ Cert 1 (`Hesse+B1`, `E57 m=5`, `E57 m=6`).
- `certs/cert_unconstrained_records_exact_r10.json.gz` (`2,423,987 B`) — Exact $\mathbb{Q}/\mathbb{Q}(i)$ rational Cayley Cert 2 (`5` unconstrained records + `W_R` witness).
- `results/nonmax_dev56_summary_r10.json` — Zero-drift verifier-emitted summary.
- `results/phase1_library_baseline_r10.{json,jsonl}` — Phase 1 baseline (`100` configs).
- `results/phase2_all_dev56_r10.{json,jsonl}` & `results/phase2_record_witnesses_r10.json` — Phase 2 unconstrained optimization (`48` trials, `9` cases, `19` witnesses).
- `results/phase2d_bob_counts_r10.json` — Phase 2D Bob cover counts (`22` witnesses, `8` paths / `48` points, `0` alarms).
- `phase1_library_baseline_r10.py`, `phase2_optimize_dev56_r10.py`, `phase2_margin_opt_r10.py`, `phase2_run_all_r10.py`, `phase2b_deep_push_and_povm_r10.py`, `phase2d_bob_counts_r10.py`, `build_exact_certs_r10.py` — Generator & experiment scripts.
- `REPORT.md`, `SHA256SUMS` — This report and complete SHA-256 manifest.
