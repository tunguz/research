# PC-1816 Round 11 Line 2 (`round11/family_allstate/`): Hesse+B1 Full-Space Neighborhood, New Exact $\mathbb{Q}(i)$ `m = 5` Deviation Record, and All-State Upgrades of the 4-Parameter Family

Round 12 identified the Part C centre as **Hesse+B1**, the Hesse quadruple plus E57 basis 1. The archived certificate filename and internal v1 schema retain their historical spelling. The [genuine Cabello neighbourhood proof](../../round12/cabello_neighbourhood/PROOF.md) uses E57 `[0,10,13,18,21]`.

Every claim below carries an explicit epistemic label (`[exact]`, `[numerical]`, or `[negative search]`), and every `[exact]` theorem is independently replayed from scratch in **zero-float** pure-integer / rational arithmetic on stock `/usr/bin/python3 -B` (3.9.6, stdlib only) via [`verify_all.sh`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/verify_all.sh) and [`verify_family_allstate_r11.py`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/verify_family_allstate_r11.py).

---

## Executive Summary

| Deliverable | Scope & Epistemic Label | Headline Result | Exact Certificate / Receipt |
| :--- | :--- | :--- | :--- |
| **Part C (`Thm C-HB1`)** | **`[exact]`** all-state, all finite complex Bob POVMs, **all projective-basis directions** of $U(3)^4$ around Hesse+B1 | Explicit neighborhood ball **`rho_0 = 33/5000 = 0.006600`** around Hesse+B1 (`E57 [0,1,10,12,14]`) has **`min_POVM(A, G) >= 9`** for **every** $A$ in the full-space ball and **every** quantum state $G \succeq 0$ (`r_0^2 = 121/100000`, `r_0 = 0.034785`; `48` $\mathbb{Z}[\sqrt{-3}]$ duals, `9×9` rational $LDL^T$, `36` clique pairs). Plus `1,000/1,000` adversarial numerical check (`[numerical]`). | [`cert_partC_cabello_fullspace_r11.json.gz`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/certs/cert_partC_cabello_fullspace_r11.json.gz) (`1.2 KiB`), [`partC_cabello_ball_r11.json`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/results/partC_cabello_ball_r11.json) |
| **Part A (`Thm A-Rec` + 360-Start Study)** | **`[exact]`** $\mathbb{Q}(i)$ record + **`[numerical]`** 360-start ceiling + **`[negative search]`** on mixed/multi-POVM families | `360` multi-starts across `6` families (`27` viable) **shatter Round 10's `0.081624` record by `+40.1%`**, peaking at `d_F = 0.114384` (`6` independent starts `> 0.082` across `3` families; `0/60` on `mix_33334` and `multi_povm`). Exact zero-float $\mathbb{Q}(i)$ record certifies **`d_F^2 = 195969043/15000000000` (`d_F = 0.114300`, `+40.03%` vs R10)** with `15` strictly distinct rays, `243/243` exact decompositions, $I_3/3 \notin W_{\mathbb{C}}(A)$, and exact `9`-clique at $G$ (`min_POVM >= 9`; `0` `< 45` alarm). | [`cert_partA_new_m5_record_r11.json.gz`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/certs/cert_partA_new_m5_record_r11.json.gz) (`243 KiB`), [`partA_dev_ceiling_360starts_r11.json`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/results/partA_dev_ceiling_360starts_r11.json) |
| **Part B1 (`Thm B1`, 3D Real $O(3)$)** | **`[exact]`** hybrid all-state + $I_3/3$ partition of full `25/216` domain | **`99.4275%`** of total volume (`4170291/4194304`) and **`98.6221%`** of non-pruned volume (`1718675/1742688`) proven **ALL-STATE** (`550 P + 2,710 EA + 263 CA`, adding `263` Farkas all-state 9-clique `CA` leaves over real islands; up from R10's `92.203%` non-pruned). Remaining `0.5725%` of total (`1.3779%` non-pruned: `1,095 EI + 247 CI`) certified exact at $G = I_3/3$. | [`cert_3d_real_allstate_100pct_r11.json.gz`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/certs/cert_3d_real_allstate_100pct_r11.json.gz) (`1.1 MiB`, `4,865` leaves) |
| **Part B2 (`Thm B2`, 4D Complex $U(3)$)** | **`[exact]`** hybrid all-state + $I_3/3$ partition of full `25/216` domain | **`67.7259%`** of total volume (`90900133/134217728`) and **`40.0076%`** of non-pruned volume (`5777508/14441027`) proven **ALL-STATE** (`3,566 P + 444 EA`, up from **`0.0000%`** non-pruned all-state in Round 10). Remaining `32.2741%` of total (`59.9924%` non-pruned: `10,969 EI + 3,341 CI`) certified exact at $G = I_3/3$. | [`cert_4d_complex_allstate_100pct_r11.json.gz`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/certs/cert_4d_complex_allstate_100pct_r11.json.gz) (`1.0 MiB`, `18,320` leaves) |

---

## 1. Part C — Exact Full-Space All-State Neighborhood Theorem Around Hesse+B1 (`Thm C-HB1`)

### 1.1 Exact Statement (`[exact]`)
Fix gauge $A_0 = I_3$ and let $A^{\mathrm{HB1}} = (A_0^{\mathrm{HB1}}, A_1^{\mathrm{HB1}}, A_2^{\mathrm{HB1}}, A_3^{\mathrm{HB1}}, A_4^{\mathrm{HB1}})$ denote the canonical Hesse+B1 five-basis configuration (`E57 [0, 1, 10, 12, 14]`, `Hesse quadruple plus E57 basis 1`): the standard basis $I_3$, the $45^\circ$-rotated basis $\{e_2, (e_0 \pm e_1)/\sqrt{2}\}$, and the three Hesse MUBs over $\mathbb{Z}[\sqrt{-3}]$. Let $A = (I_3, A_1, A_2, A_3, A_4) \in \{I_3\} \times U(3)^4$ be **any** 5-tuple of orthonormal bases in $\mathbb{C}^3$. Each unfixed labelled projective basis has six real parameters. Four such bases have 24 parameters, or generically 22 modulo the residual diagonal unitary action. This includes perturbations splitting the shared ray $e_2$. Consider all tuples satisfying the ray-perturbation bound
$$
\min_{\theta \in \mathbb{R}} \| e^{i\theta} r_{s,o} - r_{s,o}^{\mathrm{HB1}} \|_2 \le \rho_0 := \frac{33}{5000} = 0.006600 \qquad \forall s \in \{1,2,3,4\},\; o \in \{0,1,2\}.
$$
*(Note: this is automatically implied by $\max_{s \in \{1..4\}} \|A_s - A_s^{\mathrm{HB1}}\|_F \le \rho_0$ or operator norm $\le \rho_0$ up to per-ray phases.)*

**Theorem C-HB1 (`[exact]`):** For every such 5-basis tuple $A$ and **every** positive semidefinite qutrit state $G \succeq 0$ ($\mathrm{Tr}(G)=1$) and **every** finite complex Bob POVM:
1. **Explicit state localization:** Every $G \in W_{\mathbb{C}}(A)$ satisfies
   $$
   d_F(G, I_3/3)^2 = \mathrm{Tr}\!\left((G - I_3/3)^2\right) < r_0^2 := \frac{121}{100000} \qquad \bigl(r_0 \approx 0.03478505\bigr).
   $$
2. **Uniform all-state 9-clique obstruction:** For every $G \in W_{\mathbb{C}}(A)$, all $\binom{9}{2} = 36$ pairs of the fixed `9`-word clique $\mathcal{C}_9$ are strictly pairwise incompatible under all rank-one/general finite complex Bob POVMs, hence
   $$
   \min_{\mathrm{POVM}}(A, G) \ge 9 \qquad \text{(so no } 5 \times 8 \text{ game exists anywhere in the full-space } \rho_0\text{-ball at any state } G\text{)}.
   $$

### 1.2 Proof Structure Verified Zero-Float (`verify_partC_hesse_b1_ball`)
1. **48 exact $\mathbb{Z}[\sqrt{-3}]$ traceless duals (`duals_48`):** For each dual $(w_i, H_i)$ with $\mathrm{Tr}(H_i) = 0$, every constant ray $r < 3$ satisfies exact $2\times 2$ Sylvester PD over $\mathbb{Z}[\sqrt{-3}]$, and every moving ray $r \ge 3$ satisfies the exact perturbation bound $\mu_r(1-\rho_0^2) + \min(0, d_r)\rho_0^2 - 2 c_r \rho_0 > 0$ (`c_r = \|P_{r^\perp} H_i r\|_2`), guaranteeing $H_i \in K(w_i; A)^*$ and hence $\mathrm{Tr}(H_i G) \ge 0$ for all $G \in W_{\mathbb{C}}(A)$ and all $A$ in the $\rho_0$-ball.
2. **Exact $9\times 9$ rational $LDL^T$ quadratic S-procedure (`state_ball_p_entries`, `44` positive weights, `den = 100000`):** Writing $G = I_3/3 + \Delta$ ($\Delta \in \mathcal{H}_0$, 8 real coordinates) and homogenization variable $t_0 = 1$, shifting each traceless Hesse+B1 dual $H_i \mapsto H_i + \eta_i I_3$ by the exact rational shift $\eta_i$ derived inside `verify_partC_hesse_b1_ball` from the worst-case perturbed ray margin ensures $H_i + \eta_i I_3 \in K(w_i; A)^*$ across the entire $\rho_0$-ball, giving $y_i := \mathrm{Tr}(H_i \Delta) + \eta_i t_0 \ge 0$. Summing $\sum_{i < j} p_{ij} y_i y_j \ge 0$ (`p_{ij} > 0`) yields an exact $9\times 9$ symmetric matrix $M \succ 0$ (verified by exact rational `LDL^T`) proving $r_0^2 t_0^2 - \|\Delta\|_F^2 > 0$ whenever $y \ge 0$.
3. **Uniform 9-clique with explicit `{0, 3}` ray-splitting guard (`clique_36_pairs_q3`):** Each of the `36` exact $\mathbb{Z}[\sqrt{-3}]$ pair separators $H_{ab}$ satisfies $\mathrm{Tr}(H_{ab}) < 0$ and the exact Cauchy–Schwarz all-state ball margin $\mathrm{Tr}(H_{ab})^2 > 9 \|H_{ab}^\circ\|_F^2 r_0^2$ (hence $\mathrm{Tr}(H_{ab} G) < 0$ for *every* $G$ with $d_F(G, I_3/3) \le r_0$). Whenever one word uses ray `0` ($e_2 \in A_0$) and the other uses ray `3` ($e_2 \in A_1$), ray `0` is explicitly added to `shared` so the certificate handles arbitrary splitting of $e_2$ across the full full-space $U(3)^4$ ball without collapsing any cross-product line!

### 1.3 Adversarial Numerical Check (`[numerical]`)
Archived in [`partC_cabello_ball_r11.json`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/results/partC_cabello_ball_r11.json): `1,000` independent random unitary perturbations $A_s = A_s^{\mathrm{HB1}} \exp(i \delta K_s)$ on the boundary of the $\rho_0$-ball gave `1,000/1,000` valid duals (`max_dual_violation = -0.003719402538 < 0`), `max_pair_worst_TrHG = -0.41269536 < 0`, and `0/50` viable perturbed $W_{\mathbb{C}}(A)$ sets (`adversarial_max_obs_dF = 0.0`).

---

## 2. Part A — 360-Start `m = 5` Non-Maximal Deviation Ceiling & New Exact $\mathbb{Q}(i)$ Record (`Thm A-Rec`)

### 2.1 360-Start Multi-Family Study (`[numerical]` + `[negative search]`)
Archived in [`partA_dev_ceiling_360starts_r11.json`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/results/partA_dev_ceiling_360starts_r11.json) (`elapsed = 2184.47 s`, `360` starts = `6` families × `60` starts, followed by deep polish of the top `8` starts):

| Family | Starts | Viable | Min $d_F$ | Median $d_F$ | Max raw $d_F$ | Starts `> 0.08` | Starts `> 0.082` | Label |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `rand_U3` (5 random complex ONBs) | 60 | 4 | 0.047995 | 0.079946 | **0.111923** | 1 | 1 | `[numerical]` |
| `pert_E57_MUB` (perturbed E57/MUB tuples) | 60 | 2 | 0.081964 | 0.103677 | **0.103677** | 2 | 1 | `[numerical]` |
| `pert_4islands` (perturbed $\mathcal{F}(U)$ islands) | 60 | 20 | 0.013584 | 0.054527 | **0.100800** | 2 | 2 | `[numerical]` |
| `rand_SO3` (5 random real ONBs) | 60 | 1 | 0.013890 | 0.013890 | 0.013890 | 0 | 0 | `[numerical]` |
| `mix_33334` (4 ONBs + 4-outcome rank-1 POVM) | 60 | 0 | — | — | — | 0 | 0 | `[negative search]` |
| `multi_povm` (multiple rank-1 POVMs) | 60 | 0 | — | — | — | 0 | 0 | `[negative search]` |
| **Total** | **360** | **27** | — | — | **0.111923** (raw) / **0.114384** (polished) | **5** (raw) | **4** (raw) / **6** (polished) | `[numerical]` |

**Key finding (`[numerical]`):** Round 10's putative `~0.08` ceiling (`0.081624`) is **decisively broken by `+40.1%`**: six independent polished starts exceed `0.082` across three independent families:
- `polish_0_rand_U3#050`: **`d_F = 0.114384`**, `d_inf = 0.090160`, $\lambda(G) \in [0.243174, 0.399515]$
- `polish_1_pert_E57_MUB#235`: **`d_F = 0.104117`**, `d_inf = 0.080495`, $\lambda(G) \in [0.252838, 0.397256]$
- `polish_2_pert_4islands#146`: **`d_F = 0.102240`**, `d_inf = 0.072534`, $\lambda(G) \in [0.260800, 0.405387]$
- `polish_3_pert_4islands#162`: `d_F = 0.093492` (`d_inf = 0.073523`)
- `polish_4_pert_E57_MUB#199`: `d_F = 0.082159` (`d_inf = 0.063402`)
- `polish_6_pert_4islands#134`: `d_F = 0.082115` (`d_inf = 0.065100`)

None of these produce a `< 45` game (`0` alarms; `polish_0_rand_U3#050` has Bob clique $\omega \ge 15$ numerically and $\ge 9$ exactly certified below).

### 2.2 Theorem A-Rec — Exact Zero-Float $\mathbb{Q}(i)$ Record (`[exact]`)
Certified in [`cert_partA_new_m5_record_r11.json.gz`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/certs/cert_partA_new_m5_record_r11.json.gz) (`243 KiB`) and replayed zero-float in `verify_partA_new_record`:
- **Exact unitary bases over $\mathbb{Q}(i)$:** $A_0 = I_3$ and $A_1, \dots, A_4 = (I_3 - S_k)(I_3 + S_k)^{-1} \in U(3) \cap \mathbb{Q}(i)^{3\times 3}$ (`cayley_den_S = 2000`), with all **`15` rays strictly pairwise non-collinear** ($|\langle u, v \rangle|^2 < 1$).
- **Exact non-maximal density matrix $G$:** `G_den = 100000`, $\mathrm{Tr}(G) = 1$, exact $3\times 3$ Hermitian Sylvester PD, with exact Frobenius deviation
  $$
  d_F(G, I_3/3)^2 = \frac{195969043}{15000000000} > \left(\frac{11}{100}\right)^2 \qquad \bigl(d_F = 0.114300,\; +40.03\% \text{ above R10's } 0.081624\bigr).
  $$
- **Exact viability ($G \in W_{\mathbb{C}}(A)$):** All **`243/243`** words $x \in \{0,1,2\}^5$ carry exact $\mathbb{Q}(i)$ positive semidefinite orthogonal-plane decompositions $\sum_{s=0}^4 M_{s, x_s} = G$ (`2×2` PSD in each ray's exact $\mathbb{Q}(i)$ orthogonal complement).
- **Exact exclusion of $I_3/3$:** Explicit $\mathbb{Z}[i]$ word dual `dead_I3_H_int9` proves $\mathrm{Tr}(H_I) < 0$ while $H_I \in K(w_{\mathrm{dead}}; A)^*$, so **$I_3/3 \notin W_{\mathbb{C}}(A)$**.
- **Exact Bob obstruction at $G$:** Explicit `9`-word clique with `36` exact $\mathbb{Z}[i]$ pair separators proves $\mathrm{Tr}(H_{ab} G) < 0$ and strict positivity on all shared planes and cross-product lines, establishing **$\min_{\mathrm{POVM}}(A, G) \ge 9$**.

---

## 3. Part B — All-State Upgrades of the 4-Parameter Family $\mathcal{F}(U)$ (`Thm B1` & `Thm B2`)

Over the exact fundamental domain $t_1 \in [0, 5/12],\, t_2 \in [0, 1/3],\, t_3 \in [0, 5/12],\, t_4 \in [0, 1]$ (with $t_4 = 0$ for 3D Real $O(3)$ and $\mathrm{sc} \in \{+1, -1\}$, total volume $25/432$ per sign), our unified zero-float verifier checks five exact leaf types:
- **`P`** (`[exact]`, **all-state**): exact rational interval $G_{\mathrm{sym}}$ symmetry pruning (valid for all $G \succeq 0$).
- **`EA`** (`[exact]`, **all-state**): multi-word Hermitian Farkas certificate $\{(w_k, H_k)\}$ with $H_k \in K(w_k; \mathcal{F}(U))^*$ uniformly over the box and $-\sum_k H_k \succ 0$ (exact $3\times 3$ Hermitian Sylvester PD) $\implies W_{\mathbb{C}}(\mathcal{F}(U)) = \emptyset$ for **every** $U$ in the box.
- **`CA`** (`[exact]`, **all-state**): Farkas all-state uniform `9`-clique over the box via shared box-valid word duals $\{D_j\}$ and `36` pair separators $H_{ab}$ satisfying $-(S_a H_{ab} + \sum_j w_j D_j) \succ 0$ ($S_a, w_j \in \mathbb{Z}_{>0}$, exact $3\times 3$ Hermitian Sylvester PD) $\implies \min_{\mathrm{POVM}}(\mathcal{F}(U), G) \ge 9$ for **every** $U$ in the box and **every** $G \in W_{\mathbb{C}}(\mathcal{F}(U))$.
- **`EI` / `CI`** (`[exact]`, **$G = I_3/3$ only**): exact single-word $I_3/3$ exclusion (`EI`) or uniform $I_3/3$ `9`-clique (`CI`), inherited on residual sub-boxes where all-state closure was not completed within the time/replay budget.

### 3.1 Exact Partition & All-State Volume Accounting (`[exact]`, from `family_allstate_summary_r11.json`)

| Family & Domain | Leaf Type | Count | Exact Volume (both signs sum to `25/216`) | % of Total `25/216` | Quantifier Scope |
| :--- | :---: | ---: | :--- | ---: | :--- |
| **3D Real $O(3)$ (`Thm B1`)** | `P` | 550 | `1915325 / 28311552` | 58.4511% | **All-state** ($G \succeq 0$) |
| (`4,865` leaves, `1.1 MiB`) | `EA` | 2,710 | `9546475 / 201326592` | 40.9690% | **All-state** ($W_{\mathbb{C}} = \emptyset$) |
| | `CA` | 263 | `15475 / 1811939328` | 0.0074% | **All-state** ($\min_{\mathrm{POVM}} \ge 9$) |
| | `EI` | 1,095 | `194125 / 301989888` | 0.5554% | $G = I_3/3$ only |
| | `CI` | 247 | `8975 / 452984832` | 0.0171% | $G = I_3/3$ only |
| | **All-State Subtotal** | **3,523** | **`4170291 / 4194304` of `25/216`** | **99.4275%** (**98.6221%** of non-`P`: `1718675/1742688`) | **All-state** (up from R10 `92.203%` non-`P`!) |
| **4D Complex $U(3)$ (`Thm B2`)** | `P` | 3,566 | `1550314825 / 28991029248` | 46.2030% | **All-state** ($G \succeq 0$) |
| (`18,320` leaves, `1.0 MiB`) | `EA` | 444 | `60182375 / 2415919104` | 21.5229% | **All-state** ($W_{\mathbb{C}} = \emptyset$) |
| | `CA` | 0 | `0 / 1` | 0.0000% | **All-state** |
| | `EI` | 10,969 | `540537325 / 14495514624` | 32.2185% | $G = I_3/3$ only |
| | `CI` | 3,341 | `1865225 / 28991029248` | 0.0556% | $G = I_3/3$ only |
| | **All-State Subtotal** | **4,010** | **`90900133 / 134217728` of `25/216`** | **67.7259%** (**40.0076%** of non-`P`: `5777508/14441027`) | **All-state** (up from R10 `0.0000%` non-`P`!) |

### 3.2 Honest Scope & Residual Open Frontier
- **3D Real $O(3)$:** Exact partition covers `100.0000%` of $O(3)/G_{\mathrm{sym}}$, with **`99.4275%`** of total volume (`98.6221%` of non-pruned volume) rigorously closed for **all quantum states** (including `263` brand-new exact Farkas all-state `CA` leaves covering parts of the `Real-5` and `Cab_real` islands); only a `0.5725%` boundary collar (`1.3779%` of non-pruned) remains certified at $G = I_3/3$ only.
- **4D Complex $U(3)$:** Exact partition covers `100.0000%` of $U(3)/G_{\mathrm{sym}}$, upgrading non-pruned all-state coverage from `0%` in Round 10 to **`40.0076%`** (`67.7259%` of total 4D volume); the remaining `32.2741%` (`59.9924%` of non-pruned, including the 4 complex island neighborhoods) remains certified at $G = I_3/3$ only. Closing the final `0.57%` 3D and `32.27%` 4D residuals to pure `100%` all-state requires deeper `EA` splitting on wide R10 `EI` boxes and localized dual-pool `CA` certification around the shifted non-maximal collars (while staying under verifier replay budgets).

---

## 4. Independent Zero-Float Verification & Controls

Running `bash verify_all.sh` inside `round11/family_allstate/` executes six automated checks under stock `/usr/bin/python3 -B` (3.9.6, stdlib only):
1. **SHA-256 manifest:** verifies all files in [`SHA256SUMS`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/SHA256SUMS).
2. **Tree hygiene & size budget:** confirms zero `__pycache__`, `.pyc`, `.tmp`, `.so`, `.dylib`, or Mach-O/ELF binaries, and total directory size `~2.5 MiB <= 150 MiB`.
3. **AST audit:** verifies stdlib-only imports, **`0` float literals**, **`0` `and False` dead branches**, and **`0` unused top-level definitions** in `verify_family_allstate_r11.py`.
4. **CLI & optimization refusal:** confirms `-O`, `PYTHONOPTIMIZE=1`, and `--bogus-flag` all exit non-zero.
5. **Full zero-float replay (`<= 90 s` budget):** independently verifies Blocks 1–5 (`Part C` full-space ball, `Part A` $\mathbb{Q}(i)$ record, `Part B1` 3D partition, `Part B2` 4D partition, receipt reconciliation + deterministic match against [`family_allstate_summary_r11.json`](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/family_allstate/results/family_allstate_summary_r11.json)) plus **`36/36` non-vacuous hostile negative controls** (positive baselines verified first, exact error-reason matching on every mutated control, covering JSON/type guards, `Part C` radius/ball/dual/clique mutations, `Part A` trace/PD/decomp/clique mutations, and `Part B` gap/overlap/prune/`EA`/`CA`/`EI`-guard mutations).
