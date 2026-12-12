# PC-1816 Round 10 Line 1 — Complete Mapping & Exact Closure of the 4-Parameter Complex Family $\mathcal{F}(U)$

**Directory:** `round10/family_4param/`  
**Standalone exact verifier:** `verify_family_4param_r10.py` (stock `/usr/bin/python3 -B`, Python 3.9.6 stdlib-only, **0 float literals**, `<= 120 s` replay)  
**Replay command:** `bash verify_all.sh` (full SHA-256 + tree hygiene + AST zero-float + flag refusal + exact 6-block replay)

---

## 1. Executive Summary & Quantifier Scope

We study the complete **4-parameter complex two-qutrit 5-basis family**
$$\mathcal{F}(U) \;=\; \{I_3,\; U,\; D_z U,\; D_y U,\; D_x U\}, \qquad U \in U(3),$$
where $D_z = \mathrm{diag}(1,1,-1)$, $D_y = \mathrm{diag}(1,-1,1)$, $D_x = \mathrm{diag}(-1,1,1)$. Up to left/right diagonal phases $U(1)^5$ and the exact finite symmetry group $G_{\mathrm{sym}}$ of order $|G_{\mathrm{sym}}| = 72$ (row/column permutations, complex conjugation, and exact sign-relabeling symmetries of $\{D_z, D_y, D_x\}$), $\mathcal{F}(U)$ spans a compact 4-dimensional fundamental domain covering **all** $U \in U(3)$ (including the 3-dimensional real slice $O(3)$ containing Real-5 $H_0$ and $\mathrm{Cab}_{\mathrm{real}}$, and the complex interior containing Cabello-5 $F$ and a newly discovered 4th viable island $U_{2/3}$).

| Theorem / Result | Scope & Exact Quantifier | Claim Label | Exact Cert / Receipt | Replay Result |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem F0** (Exact Fundamental Domain) | 100% of $U \in U(3) / (U(1)^5 \rtimes G_{\mathrm{sym}})$ covered by $Q_+ \cup Q_-$, exact 4D volume $25/216$, seamless $\delta = \pi/2$ glue, exact $O(3)$ slice at $t_4 = 0$, plus live Cabello $5{\times}9 = 45$ ($\mathbb{Z}[\omega]$) and Real $5{\times}11 = 55$ ($\mathbb{Q}$) positive controls | **`[exact]`** | `verify_family_4param_r10.py` (Block 1) | PASS (0 uncovered words on both controls) |
| **Theorem F1a** (Global 3D Real $O(3)$ at $G = I_3/3$) | **100.000% of ALL $U \in O(3)$** at $G = I_3/3$: either $I_3/3 \notin W_{\mathbb{C}}(\mathcal{F}(U))$ or $\mathcal{F}(U)$ admits an exact 9-clique at $I_3/3$ $\implies$ **no $<45$ complex Bob POVM exists at $G = I_3/3$ for any $U \in O(3)$** | **`[exact]`** | `certs/cert_3d_real_I3_100pct_r10.json.gz` (`25,181 B`, `671` leaves, `0` unclosed) | PASS (`0.94 s`, exact vol $25/216$) |
| **Theorem F1b** (Global 3D Real $O(3)$ Hybrid ALL-STATE) | **100.000% of ALL $U \in O(3)$**: **`92.203%` of all non-pruned volume** (`158125/3538944`, `664` Farkas-bundle leaves `EA`) certified **$W_{\mathbb{C}}(\mathcal{F}(U)) = \emptyset$ over ALL quantum states $G \succeq 0$** (rank 1/2/3, pure/mixed, all finite complex Bob POVMs); residual `7.797%` closed at $G = I_3/3$ (`708 EI` + `84 CI`) | **`[exact]`** | `certs/cert_3d_real_allstate_r10.json.gz` (`209,167 B`, `1,717` leaves, `0` unclosed) | PASS (`3.16 s`, exact vol $25/216$) |
| **Theorem F2** (Global 4D Complex $U(3)$ at $G = I_3/3$) | **100.000% of ALL $U \in U(3)$** at $G = I_3/3$: either $I_3/3 \notin W_{\mathbb{C}}(\mathcal{F}(U))$ (`10,986 EI`, `99.898%` of non-pruned vol) or $\mathcal{F}(U)$ admits an exact 9-clique at $I_3/3$ (`3,341 CI`, `0.102%` of non-pruned vol) $\implies$ **no $<45$ complex Bob POVM exists at $G = I_3/3$ for any $U \in U(3)$ in $\mathcal{F}(U)$** | **`[exact]`** | `certs/cert_4d_I3_100pct_r10.json.gz` (`992,952 B`, `17,861` leaves, `0` unclosed) | PASS (exact vol $25/216$, total 6-block replay `49.92 s`) |
| **Phase A Global Map & 4th Viable Island $U_{2/3}$** | Dense 4D/3D/boundary/symmetric-plane/$\mathrm{rot}_{111}$ scan + discovery of 4th $I_3/3$-viable island $U_{2/3}$ ($|U|^2 = \frac{1}{6}(J_3 + 3I_3)$, `69` lines, **`15`-clique at $I_3/3$**, $\ge 75$ outcomes); **0 alarms $< 45$, 0 real $< 49$, 0 new $5{\times}9$** | **`[numerical]`** / **`[negative search]`** | `results/phaseA_global_map_r10.json` (`3,300 B`) | Reconciled in Block 5 (`0` alarms) |
| **Hostile Negative Controls** | 30 explicit adversarial mutations (corrupted `P`/`EA`/`EI`/`CI` certs, box overlap, volume gap, sign/trace/PD tampering, missing word, bad schema/int/key) | **`[exact]`** | `verify_family_4param_r10.py` (Block 6) | `30/30` rejected |

> **Transparent Quantifier Scope:**
> - **Theorem F2** and **Theorem F1a** are **100.000% global exact proofs** over all $U \in U(3)$ and all $U \in O(3)$ respectively, quantified at the **maximally entangled state $G = I_3/3$** (over all finite complex Bob POVMs of arbitrary size).
> - **Theorem F1b** strengthens **92.203% of all non-pruned real $O(3)$ volume** (`38.605%` of $D_3$, plus `58.131%` $G_{\mathrm{sym}}$-pruned) to **universal ALL-STATE infeasibility** ($W_{\mathbb{C}}(\mathcal{F}(U)) = \emptyset$ for *every* positive semidefinite $G \succeq 0$, including arbitrary rank-deficient or non-maximal states), while closing the remaining `7.797%` non-pruned residual around the real viable islands at $G = I_3/3$.
> - Non-maximal viable states $G \in W_{\mathbb{C}}(\mathcal{F}(U)) \setminus \{I_3/3\}$ inside the small viable islands (`Cabello-5`, `Real-5`, `Cab_real`, `U_{2/3}`) and the `7.797%` real residual are covered by Phase A `[numerical]` / `[negative search]` screening (all sampled non-maximal viable points gave clique LB $\ge 9$, `0` alarms `< 45`), NOT by an all-state exact certificate inside the viable islands themselves.

---

## 2. Theorem F0 — Exact Rational Half-Angle Fundamental Domain `[exact]`

Using standard CKM/Euler factorization modulo left/right diagonal phases $U(1)^5$, every $U \in U(3)$ is represented in $Q_+ \cup Q_-$ by rational half-angle parameters $(t_1, t_2, t_3, t_4, \mathrm{sc})$ with
$$(t_1, t_2, t_3, t_4) \in \left[0, \tfrac{5}{12}\right] \times \left[0, \tfrac{1}{3}\right] \times \left[0, \tfrac{5}{12}\right] \times [0, 1], \qquad \mathrm{sc} \in \{+1, -1\},$$
with exact rational trigonometric substitutions $c(t) = \frac{1-t^2}{1+t^2}$, $s(t) = \frac{2t}{1+t^2}$, $\cos\delta = \mathrm{sc}\cdot c(t_4)$, $\sin\delta = s(t_4)$, and exact 4D domain volume
$$\mathrm{Vol}(Q_+ \cup Q_-) \;=\; 2 \cdot \frac{5}{12} \cdot \frac{1}{3} \cdot \frac{5}{12} \cdot 1 \;=\; \frac{25}{216}.$$

**Exact integer surjectivity and symmetry inequalities verified in Block 1 (`verify_family_4param_r10.py`):**
1. **Row/column canonicalization (`|G_sym| = 72`):** Permuting the minimum-modulus entry of $M_{rc} = |U_{rc}|^2$ into position $(0, 2)$ guarantees $M_{02} = s_2^2 \le 1/3$ and $M_{rc} \ge M_{02}$ for all $(r, c)$. Swapping columns $0 \leftrightarrow 1$ and rows $1 \leftrightarrow 2$ enforces $M_{00} \ge M_{01}$ ($\theta_{12} \le \pi/4$) and $M_{22} \ge M_{12}$ ($\theta_{23} \le \pi/4$). Complex conjugation maps $\delta \in [0, 2\pi)$ into $[0, \pi]$, covered seamlessly by $Q_+$ ($\delta \in [0, \pi/2]$) and $Q_-$ ($\delta \in [\pi/2, \pi]$) glued identically at $t_4 = 1$ ($\delta = \pi/2$).
2. **Exact rational over-coverage proofs (pure integer):**
   - At $t_1 = t_3 = 5/12$: $s(5/12) = 120/169$, and $2 \cdot 120^2 = 28800 > 28561 = 169^2 \implies s(5/12) > 1/\sqrt{2} \implies \theta_{12}, \theta_{23}$ strictly cover $[0, \pi/4]$.
   - At $t_2 = 1/3$: $s(1/3) = 3/5$, and $3 \cdot 3^2 = 27 > 25 = 5^2 \implies s(1/3) > 1/\sqrt{3} \implies \theta_{13}$ strictly covers $[0, \arcsin(1/\sqrt{3})]$.
3. **Real $O(3)$ slice:** Setting $t_4 = 0$ ($\sin\delta = 0, \cos\delta = \mathrm{sc} \in \{+1, -1\}$) gives an exact 3D rational fundamental domain of volume $2 \cdot \frac{5}{12} \cdot \frac{1}{3} \cdot \frac{5}{12} = \frac{25}{216}$ covering 100% of $O(3) / (\{\pm 1\}^5 \rtimes G_{\mathrm{sym}})$.
4. **Independent numerical surjectivity check (`[numerical]`):** Tested on `3,500` random $U(3)/O(3)$/boundary unitaries (`phaseA_global_map_r10.json`): `max_M_err = 1.67e-15`, `max_U_err = 1.55e-15`.
5. **Exact algebraic positive controls (`[exact]`, Block 1):**
   - **Cabello $5 \times 9 = 45$** ($U = F$, $G = I_3/3$): verified over exact Eisenstein ring $\mathbb{Z}[\omega]$ — all 243 words covered (`0` uncovered), exact completeness $\sum M_k = I_3$.
   - **Real $5 \times 11 = 55$** ($U = H_0 = \frac{1}{3}\begin{pmatrix}1&2&2\\2&1&-2\\2&-2&1\end{pmatrix}$, $G = I_3/3$): verified over exact $\mathbb{Q}$ — all 243 words covered (`0` uncovered), exact completeness $\sum M_k = I_3$.

---

## 3. Exact Zero-Float Verification Methodology `[exact]`

Every box certificate (`Thm F1a`, `Thm F1b`, `Thm F2`) is verified by `verify_family_4param_r10.py` with **zero floating-point operations or float literals** anywhere in the proof code (AST-enforced in `verify_all.sh`):

1. **Exact Box Partition & Disjointness:** Exact $O(N \log N)$ sweep-line disjointness check over rational box coordinates plus exact `Fraction` volume sum equal to `25/216` (ensuring 100.000% tiling of $Q_+ \cup Q_-$ with `0` gaps and `0` overlaps).
2. **Exact Interval Bounds on $U(t)$:** Monotonicity of $c(t), s(t)$ on $[0, 1]$ yields exact rational intervals for all entries of $U(t)$ and exact rational column-deviation bounds $\Delta_c^2 \in \mathbb{Q}_{<1}$ satisfying $\|U(t)_{:,c} - U(t_0)_{:,c}\|_2^2 \le \Delta_c^2$ uniformly across the box.
3. **Pure-Integer $\mathbb{Z}[i]$ Perturbation Kernels:** Clearing $U(t_0)$ to a common integer denominator $D_U$ converts all Hermitian quadratic forms and $2{\times}2$ / $3{\times}3$ Sylvester PD tests to pure exact Python `int` arithmetic:
   - **Type `P` ($G_{\mathrm{sym}}$-pruned):** Exact rational interval certificate proving $M_{rc}^{\max} < M_{02}^{\min}$ (for some $(r,c) \ne (0,2)$), or $M_{00}^{\max} < M_{01}^{\min}$, or $M_{22}^{\max} < M_{12}^{\min}$ on the entire box.
   - **Type `EI` (Single-Word $I_3/3 \notin K(w; U)$):** Integer Hermitian $H$ with $\mathrm{Tr}(H) \le -1$ satisfying, for every ray $r \in w$, $B_r^\dagger H B_r - \mu_{\mathrm{req}}(B_r^\dagger B_r) \succ 0$ via exact $2{\times}2$ Sylvester PD, where $\mu_{\mathrm{req}}$ accounts for worst-case ray perturbation $\|r(t) - r_0\|_2^2 \le \Delta^2$ using exact integer `isqrt_ceil` on $4(\|H r_0\|_2^2 - (r_0^\dagger H r_0)^2)\Delta^2$.
   - **Type `EA` (ALL-STATE $W_{\mathbb{C}}(\mathcal{F}(U)) = \emptyset$):** Exact Farkas bundle of $m$ integer Hermitian ray-separators $\{H_j\}_{j=1}^m$ (each strictly positive on its word's perturbed orthogonal planes over the entire box) such that $-\sum_{j=1}^m H_j \succ 0$ by exact $3{\times}3$ Sylvester PD — proving no nonzero $G \succeq 0$ can lie in $\bigcap_w K(w; U)$ anywhere on the box!
   - **Type `CI` (Uniform 9-Clique at $G = I_3/3$):** 9 distinct words $\{w_0, \dots, w_8\}$ and 36 integer Hermitian pair-separators $H_{ab}$ ($\mathrm{Tr}(H_{ab}) \le -1$), each strictly positive on all shared perturbed ray planes AND on every perturbed cross-product line $u(t) = \overline{r_1(t) \times r_2(t)}$ via exact integer check $u_0^\dagger H u_0 > 2\|H u_0\|_2 d_u + \|H\|_F d_u^2$ (with $d_u = d_1 + d_2 + d_1 d_2$), simultaneously proving $r_1(t) \not\parallel r_2(t)$ and pairwise incompatibility uniformly on the box.

---

## 4. Exact Certificate Breakdown (`family_4param_summary_r10.json`) `[exact]`

All three certificates tile the exact domain volume $25/216$ with **`0` unclosed boxes** and **`0` overlaps**, and every single leaf (`20,249` total across all three certificates) passed zero-float verification on stock `/usr/bin/python3 -B` in **`49.92 s`** total:

### Theorem F1a — 100.000% of 3D Real $O(3)$ at $G = I_3/3$ (`cert_3d_real_I3_100pct_r10.json.gz`, `25,181 B`)
- SHA-256: `dad6d8f4730ac099243028c1167309828ccfc3d70741ad65f36130e424fca35d`
- Total leaves: **`671`** (`0` unclosed)

| Leaf Type | Count | Exact Volume | % of $D_3$ | % of Non-Pruned |
| :--- | ---: | :--- | ---: | ---: |
| `P` ($G_{\mathrm{sym}}$-pruned) | `130` | `2166175/37748736` | `49.580%` | — |
| `EI` ($I_3/3 \notin W_{\mathbb{C}}$) | `460` | `13208875/226492416` | `50.388%` | `99.936%` |
| `CI` (9-clique at $I_3/3$) | `81` | `2825/75497472` | `0.032%` | `0.064%` |
| **Total** | **`671`** | **`25/216`** | **`100.000%`** | **`100.000%`** |

### Theorem F1b — 100.000% of 3D Real $O(3)$ Hybrid ALL-STATE (`cert_3d_real_allstate_r10.json.gz`, `209,167 B`)
- SHA-256: `811b3796c8ee28f499191177b080bf767687f31492ca321210b6e6b2a387c9a0`
- Total leaves: **`1,717`** (`0` unclosed)

| Leaf Type | Count | Exact Volume | % of $D_3$ | % of Non-Pruned |
| :--- | ---: | :--- | ---: | ---: |
| `P` ($G_{\mathrm{sym}}$-pruned) | `261` | `2539775/37748736` | `58.131%` | — |
| **`EA` (ALL-STATE $W_{\mathbb{C}} = \emptyset$)** | **`664`** | **`158125/3538944`** | **`38.605%`** | **`92.203%`** |
| `EI` ($I_3/3 \notin W_{\mathbb{C}}$) | `708` | `423575/113246208` | `3.232%` | `7.718%` |
| `CI` (9-clique at $I_3/3$) | `84` | `1075/28311552` | `0.033%` | `0.078%` |
| **Total** | **`1,717`** | **`25/216`** | **`100.000%`** | **`100.000%`** |

### Theorem F2 — 100.000% of 4D Complex $U(3)$ at $G = I_3/3$ (`cert_4d_I3_100pct_r10.json.gz`, `992,952 B`)
- SHA-256: `4d22e03ddfe32d9adfe8ed29c2c214b56389bff4354b1f9fd2a110bd5962d399`
- Total leaves: **`17,861`** (`0` unclosed)

| Leaf Type | Count | Exact Volume | % of $D_4$ | % of Non-Pruned |
| :--- | ---: | :--- | ---: | ---: |
| `P` ($G_{\mathrm{sym}}$-pruned) | `3,534` | `1525124425/28991029248` | `45.452%` | — |
| `EI` ($I_3/3 \notin W_{\mathbb{C}}$) | `10,986` | `914226775/14495514624` | `54.492%` | `99.898%` |
| `CI` (9-clique at $I_3/3$) | `3,341` | `1865225/28991029248` | `0.056%` | `0.102%` |
| **Total** | **`17,861`** | **`25/216`** | **`100.000%`** | **`100.000%`** |

---

## 5. Phase A Global Map & Discovery of the 4th Viable Island $U_{2/3}$ `[numerical]` / `[negative search]`

Archived in `results/phaseA_global_map_r10.json` (SHA-256 `34268739e52ce4ecaf893dfda685c87773450c5dd083a23765160dc5ea8ac6fe`):

- **Global grid & slice negative search:** `8,709` 4D grid points (`462` degenerate, `8,242` $W_{\mathbb{C}} = \emptyset$, `5` viable — all in the Cabello-5 ball), `2,996` dense 3D real $SO(3)$ points (`78` degenerate, `2,918` $W_{\mathbb{C}} = \emptyset$, `0` viable off the known real points), `42` degenerate boundary points (`0` viable), `342` symmetric-plane points (`4` with $I_3/3 \in W_{\mathbb{C}}$, `9` with $I_3/3 \notin W_{\mathbb{C}}$ but $W_{\mathbb{C}} \ne \emptyset$), `28` `rot111` 1° points (`1` viable, Real-5 at $60^\circ$).
- **All 4 viable islands in $Q_+ \cup Q_-$:**
  1. **Cabello-5 ($U = F$):** `t = [0.414214, 0.317837, 0.414214, 1.0], sc = +1`, $W_{\mathbb{C}}$ axis half-widths `[0.04527, 0.04083, 0.04592, 0.12653]`; exact $5{\times}9 = 45$ at $I_3/3$, and all 3 sampled non-maximal island screen points give `nm_min_lb = 9.0`.
  2. **Real-5 ($U = H_0$):** `t = [0.414214, 0.171573, 0.414214, 0.0], sc = -1`, $W_{\mathbb{C}}$ axis half-widths `[0.00147, 0.00797, 0.00147, 0.14999]`; exact $5{\times}11 = 55$ at $I_3/3$ (`9`-clique certified).
  3. **$\mathrm{Cab}_{\mathrm{real}}$ ($\mathbb{Q}(\sqrt{3})$):** `t = [0.326909, 0.106869, 0.326909, 0.0], sc = +1`, $W_{\mathbb{C}}$ axis half-widths `[0.0, 0.0, 0.0, 0.00016]` (`9`-clique certified).
  4. **Newly discovered 4th island $U_{2/3}$ (caught automatically by exact 4D branch-and-bound!):**
     $$|U_{2/3}|^2 \;=\; \begin{pmatrix} 2/3 & 1/6 & 1/6 \\ 1/6 & 2/3 & 1/6 \\ 1/6 & 1/6 & 2/3 \end{pmatrix}, \qquad t_1 = t_3 = \sqrt{5} - 2 \approx 0.236068,\quad t_2 = \sqrt{6} - \sqrt{5} \approx 0.213422,\quad \cos\delta = -\frac{\sqrt{6}}{16}\; (\mathrm{sc} = -1,\; t_4 \approx 0.857010).$$
     Because its $I_3/3$-viable half-widths are tiny (`[0.0003, 0.0003, 0.0003, 0.001]`), the coarse 4D grid stepped over it, while our exact 4D branch-and-bound detected it directly along the symmetric bistochastic curve $|U|^2 = a I_3 + \frac{1-a}{2}(J_3 - I_3)$ right at the exact crossing $a = 2/3$ where the 3 constant-column words and 24 off-diagonal words simultaneously turn feasible! It has `15` distinct rays, `69` lines (`21` extra collinearities vs. generic `90`), and a **`15`-clique at $G = I_3/3$** ($\ge 75$ total Bob outcomes, well above `45`), with its neighborhood fully closed by `CI` boxes in Theorem F2.
- **Alarms:** `alarms_lt45 = 0`, `alarms_real_lt49 = 0`, `alarms_new_5x9 = 0`.

---

## 6. Deliverables & Verification Integrity

All deliverables live exclusively inside `round10/family_4param/` (total size `~1.3 MiB <= 150 MiB`, zero `__pycache__`/`.pyc`/`.tmp`/Mach-O files):
- `certs/cert_3d_real_I3_100pct_r10.json.gz` (`25,181 B`)
- `certs/cert_3d_real_allstate_r10.json.gz` (`209,167 B`)
- `certs/cert_4d_I3_100pct_r10.json.gz` (`992,952 B`)
- `results/phaseA_global_map_r10.json` (`3,300 B`)
- `results/family_4param_summary_r10.json` (`1,902 B`)
- `verify_family_4param_r10.py` (`41,242 B`)
- `verify_all.sh` (`3,590 B`)
- `REPORT.md`
- `SHA256SUMS`

Verified end-to-end sandboxed via `bash verify_all.sh` on stock `/usr/bin/python3 -B` (Python 3.9.6): SHA-256 manifest PASS, tree hygiene & size PASS, AST stdlib-only / 0 float literals / 0 unused defs PASS, `-O` / `PYTHONOPTIMIZE=1` / `--bogus-flag` refusal PASS, all 6/6 exact zero-float verification blocks + 30/30 hostile negative controls PASS in `<= 120 s`.
