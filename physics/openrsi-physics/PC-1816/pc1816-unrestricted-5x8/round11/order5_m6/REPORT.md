# Round 11 — Line 3 (`order5_m6`): Order-5 Diagonal Phase Families $H_{5,0}$ and $H_{5,1}$ ($m = 6$, target $6 \times 7 = 42 < 45$)

**Status:** COMPLETE — **`0` alarms** (`0` $6 \times 7 = 42$ games and `0` $< 49$ all-real games).
**Replay command (sandboxed, stock Python 3.9.6 stdlib only):** `cd round11/order5_m6 && bash verify_all.sh` (`~23 s`, `0` float literals, `0` `float()`, `0` unused defs, `3/3` refusal guards, `39/39` non-vacuous negative controls).

---

## 1. Executive Summary & Quantifier Scope

Up to $S_3$ row permutations and global phase shifts, there are exactly two order-5 diagonal phase subgroups $H \subset PSU(3)$ generating $m = 6$ bases $\{I_3\} \cup \{D U : D \in H\}$ for $U \in U(3)$:

1. **$H_{5,0} = \langle \mathrm{diag}(1, 1, \zeta_5) \rangle$** (unique 1-axis order-5 class; row stabilizer $\mathrm{Stab}_{S_3}^{\mathrm{row}} = \{\mathrm{id}, (0\,1)\}$ fixes row $2$, $|G_{\mathrm{sym}}| = 24$).
2. **$H_{5,1} = \langle \mathrm{diag}(1, \zeta_5, \zeta_5^2) \rangle$** (unique non-1-axis order-5 class; row stabilizer $\mathrm{Stab}_{S_3}^{\mathrm{row}} = \{\mathrm{id}, (0\,2)\}$ fixes row $1$, $|G_{\mathrm{sym}}| = 24$).

Both target the $6 \times 7 = 42 < 45$ threshold ($\min_{\mathrm{POVM}} \ge 8$ rules out any $6 \times 7$ zero-error strategy over all arbitrary finite complex Bob POVMs). Exact quantifier scopes achieved:

| Family | Regime / Claim | Scope | Tag | Verification Witness |
|---|---|---|---|---|
| $H_{5,0}(U)$ | All 4D complex $U(3)$ at $G = I_3/3$ | **$100.000\%$** of $U(3)$, $G = I_3/3$ | `[exact]` | `Thm S2` ($\mathbb{Z}$-poly) + `cert_h50_f3_allstate_r11.json.gz` |
| $H_{5,0}(U)$ | $U = F_3$ **and** 4D open box ($\rho = 1/100000$) | **ALL-STATE** ($\forall G \in W_{\mathbb{C}}$, all POVMs) | `[exact]` | `cert_h50_f3_allstate_r11.json.gz` (`Q25`, `435` tri + `0` quad, `max_cov7=21<25`) |
| $H_{5,1}(U)$ | $U = F_3$ **and** 4D open box ($\rho = 1/100000$) | **ALL-STATE** ($\forall G \in W_{\mathbb{C}}$, all POVMs) | `[exact]` | `cert_h51_f3_allstate_r11.json.gz` (`Q25`, `451` tri + `2` quad, `max_cov7=21<25`) |
| $H_{5,0}(U_{\mathbb{Q}(i),2021})$ | Strictly non-maximal-only viable witness | Exact $I_3/3 \notin W_{\mathbb{C}}$ + $\min(G_0) \ge 12$ | `[exact]` | `cert_h50_nonmax_witness_r11.json.gz` ($G_0 = \mathrm{diag}(3,3,4)/10$, `66/66` pairs) |
| $H_{5,0}(U)$ | All 3D real $O(3)$ (`vol = 25/216`, `25/432`/sign) | **$100.000\%$** global $O(3)$ (`0` `CI`); **`45.6421%`** ALL-STATE (`P+EA`), **`54.3579%`** `EI` | `[exact]` | `cert_h50_3d_real_allstate_r11.json.gz` (`776` boxes, `0` `CI`) + `Thm S2` |
| $H_{5,0}, H_{5,1}$ | Dense 4D $U(3)$ & 3D $O(3)$ scan + NM opt | $1{,}658$ configs + $6$ NM runs, `0` alarms | `[numerical]` / `[negative search]` | `results/phaseA_order5_scan_r11.json` |

---

## 2. Exact Zero-Float Theorems & Certificates (`[exact]`)

All algebraic constants ($\sqrt{3}, \sqrt{5}, \zeta_5^k, \omega^k$) are enclosed over pure integers at denominator $D_{\mathrm{ALG}} = 10^{12}$ and checked by exact integer square/cyclotomic inequalities inside `verify_order5_m6_r11.py` (stock Python 3.9.6 stdlib, zero float literals, zero `float()` calls).

### 2.1 Exact $G_{24}$ Fundamental Domains & `Thm S2` ($\mathbb{Z}$-Polynomial Proof)
- **Symmetry groups:** Direct enumeration over $S_3$ verifies conjugation closure ($-H = H$) and row stabilizers $\mathrm{Stab}(H_{5,0}) = \{\mathrm{id}, (0\,1)\}$ (fixing row $2$) and $\mathrm{Stab}(H_{5,1}) = \{\mathrm{id}, (0\,2)\}$ (fixing row $1$), giving $|G_{\mathrm{sym}}| = 6 \times 2 \times 2 = 24$ for both families.
- **Rational half-angle parameterization:** Using $U_{H_{5,0}} = P_{02} V_{\mathrm{CKM}}$ and $U_{H_{5,1}} = P_{01} V_{\mathrm{CKM}}$ in the exact half-angle box $Q_+^{(3)} \cup Q_-^{(3)} = [0, 5/12] \times [0, 1/3] \times [0, 5/12] \times \{+1, -1\}$ ($t_4 = 0$ for real $O(3)$):
  - Over-coverage holds strictly over integers: $2 s(5/12)^2 = 28800/28561 > 1$ and $3 s(1/3)^2 = 27/25 > 1$, $c(1/3) = 4/5 > 0$ (singularity-free).
  - Exact 3D domain volume is **`25/432` per sign** ($sc \in \{+1, -1\}$), summing to **`25/216` total** across both signs.
  - Valid $G_{24}$ pruning predicates: `M20<M21`, `M21<M22`, `M20<M22`, `M02<M12` for $H_{5,0}$; `M10<M11`, `M11<M12`, `M10<M12`, `M22<M02` for $H_{5,1}$.
- **`Thm S2` (1-axis necessity for $H_{5,0}$ at $I_3/3$):** For any unit column $v = (a, b, c)^T$ of $U$, the Hermitian dual $H^{(0,0)} = \mathrm{diag}(-|a|^2, 0, |c|^2) - a\bar b |0\rangle\langle 1| - \bar a b |1\rangle\langle 0|$ is PSD on $e_0^\perp$ and satisfies the exact 8-variable $\mathbb{Z}$-polynomial identity $w^\dagger H^{(0,0)} w = |b|^2 |w_1|^2 \ge 0$ for every $w \perp \mathrm{diag}(1, 1, \zeta_5^k) v$. Thus $I_3/3 \in W_{\mathbb{C}}(H_{5,0}(U)) \implies \mathrm{Tr}(H^{(0,0)}) = |c|^2 - |a|^2 \ge 0$ (and symmetrically $|c|^2 \ge |b|^2$) for all three columns, forcing $|U_{i,j}|^2 = 1/3$ for all $i,j$ (i.e., $U \sim F_3$; strictly `=>` necessity). As an immediate corollary, **no real $U \in O(3)$ has $I_3/3 \in W_{\mathbb{C}}(H_{5,0}(U))$** (since $\sum_{r=0}^2 (\pm 1)(\pm 1) \equiv 1 \pmod 2$ can never vanish).

### 2.2 ALL-STATE Proofs at $F_3$ & Explicit 4D Open Neighborhood Boxes (`[2/5]`)
For both $H_{5,0}$ and $H_{5,1}$, the phase generator $D \in H$ is an exact unitary symmetry of $\{I_3\} \cup \{D^k U : k = 0,\dots,4\}$ for **every** $U \in U(3)$, acting as a $C_5$ cyclic shift on bases $1,\dots,5$ and preserving $W_{\mathbb{C}}(U)$.
We construct a $C_5$-invariant 25-word set $Q_{25}$ ($5$ $C_5$-orbits; $\binom{25}{3}/5 = 460$ triple orbits) and certify via strict $\mathbb{Z}[i]$ perturbed-plane/perturbed-line Farkas bundles $-(H_{\mathrm{tri}} + \sum C_k) \succ 0$ that almost all triple orbits are $W_{\mathbb{C}}$-incompatible, AND every $4$-subset whose four triples all survive is certified $W_{\mathbb{C}}$-incompatible via an exact $K_4$ Farkas bundle $-(H_{\mathrm{quad}} + \sum C_k) \succ 0$. Consequently, at **every** quantum state $G \in W_{\mathbb{C}}$, every single finite complex Bob POVM covers at most $3$ words of $Q_{25}$, so any $7$ Bob POVMs cover at most $7 \times 3 = 21 < 25$ words, proving **$\min_{\mathrm{POVM}}(U, G) \ge 8$ over all states $G \in W_{\mathbb{C}}$ and all finite complex Bob POVMs**.

Both certificates verify identically at exact CKM-aligned $U = F_3$ **and** uniformly across the 4D open box $[t_{1,c}-\rho, t_{1,c}+\rho] \times [t_{2,c}-\rho, t_{2,c}+\rho] \times [t_{3,c}-\rho, t_{3,c}+\rho] \times [1-\rho, 1]$ ($sc \in \{+1, -1\}$, center $(4142136, 3178372, 4142136)/10^7$, strictly containing $t_1^* = t_3^* = \sqrt{2}-1$ and $t_2^* = \sqrt{3}-\sqrt{2}$ verified by exact integer square inequalities) with all non-coplanar ray triples proven strictly non-coplanar across the entire 4D box:

- **`certs/cert_h50_f3_allstate_r11.json.gz`** (`65,087 B`, SHA-256 `3208970a47d40da35204887cad4c1c6ac73ee47f6d6602de7b1895df2fdef774`):
  - `Q25` (`5` $C_5$-orbits), `60/816` coplanar ray triples (`756/816` proven strictly non-coplanar across the 4D box), **`435/460`** triple orbits certified `W_C`-incompatible (`25` surviving triple orbits containing **`0` surviving quads**), `max_cov_by_7 = 21 < 25`, 4D ALL-STATE box **`rho = 1/100000`**.
  - **Corollary (100.000% 4D $I_3/3$ closure of $H_{5,0}$):** Together with `Thm S2`, no $6 \times 7$ game exists for $H_{5,0}(U)$ at $G = I_3/3$ for **any** $U \in U(3)$; moreover, the explicit $\rho = 1/100000$ 4D open box proves ALL-STATE $\min_{\mathrm{POVM}} \ge 8$ throughout an open neighborhood of $F_3$ intersecting its strictly non-maximal `live_W_only` halo.
- **`certs/cert_h51_f3_allstate_r11.json.gz`** (`57,192 B`, SHA-256 `4f8b054c7fa70b5f3a3b96b173de48094afff7b9724e871b5a0cdeae961394be`):
  - `Q25` (`5` $C_5$-orbits), **`0/816`** coplanar ray triples (all `816/816` proven strictly non-coplanar across the 4D box), **`451/460`** triple orbits + **`2/2`** surviving quad orbits certified `W_C`-incompatible (`9` surviving triple orbits, `0` compatible quads), `max_cov_by_7 = 21 < 25`, 4D ALL-STATE box **`rho = 1/100000`**.

### 2.3 Strictly Non-Maximal-Only Witness $H_{5,0}(U_{\mathbb{Q}(i),2021})$ (`[3/5]`)
- **`certs/cert_h50_nonmax_witness_r11.json.gz`** (`1,168 B`, SHA-256 `472544b7159bcff4328d850f20af78da4c8b58d994a3096b92c709770bab73af`):
  - Exact Gaussian-rational unitary $U_{\mathbb{Q}(i),2021}$ ($\mathrm{den} = 4205$, from Pythagorean angles $\arctan(20/21), \arctan(3/4), \arctan(20/21), \delta = \pi/2$), exact $\mathbb{Z}[i]$ unitarity $U_{\mathrm{int}}^\dagger U_{\mathrm{int}} = 4205^2 I_3$.
  - Exact `Thm S2` dual $H^{(0,0)}$ has $\mathrm{Tr}(H^{(0,0)}) = -183{,}767 < 0$, proving $I_3/3 \notin W_{\mathbb{C}}(H_{5,0}(U_{\mathbb{Q}(i),2021}))$.
  - At the strictly non-maximal diagonal state $G_0 = \mathrm{diag}(3/10, 3/10, 4/10) \in W_{\mathbb{C}}$, a **`12`-clique** (`66/66` strict $\mathbb{Z}[i]$ pair separators with $\mathrm{Tr}(H G_0) < 0$) proves $\min_{\mathrm{POVM}}(G_0) \ge 12 > 7$.

### 2.4 100.000% Exact 3D Real $O(3)$ Box Closure of $H_{5,0}(U)$ (`[4/5]`)
- **`certs/cert_h50_3d_real_allstate_r11.json.gz`** (`5,583 B`, SHA-256 `f3303bdb6821fd1c051c1ee3b9632b7ffd04e6bbd38b85340c0430af4700de43`):
  - `776` pairwise interior-disjoint 3D rational boxes summing to exact volume **`25/216`** (`25/432` per sign $sc \in \{+1, -1\}$), with **`0` `CI` leaves**:
    - `P` ($G_{24}$ pruning): `85` leaves, exact volume `65075/1769472` (**`31.7749%`**),
    - `EA` (ALL-STATE $W_{\mathbb{C}} = \emptyset$ Farkas bundles): `52` leaves, exact volume `1775/110592` (**`13.8672%`** of total; `20.3256%` of non-`P`),
    - **Combined ALL-STATE (`P + EA`)**: `137` leaves, exact volume `93475/1769472` (**`45.6421%`** of total),
    - `EI` ($I_3/3 \notin W_{\mathbb{C}}$ single-word strict separators): `639` leaves, exact volume `111325/1769472` (**`54.3579%`**).
  - Total `P + EA + EI = 25/216` (**`100.0000%`** global $O(3)$ closure; every $U \in O(3)$ is excluded at $I_3/3$, and `45.6421%` of $Q_+^{(3)} \cup Q_-^{(3)}$ is additionally certified ALL-STATE $W_{\mathbb{C}} = \emptyset$).

---

## 3. Phase A Dense 4D/3D Scan & Clique-Minimization Search (`[numerical]` / `[negative search]`)

Executed in `phaseA_order5_scan_r11.py` (`912.89 s`, saved to `results/phaseA_order5_scan_r11.json`): **`1,658`** configurations (`829` per family across 8 strata) plus **`6`** targeted Nelder-Mead clique-minimization runs. **Zero alarms** (`0` $6 \times 7$ games, `0` $< 49$ all-real games; `0` points required `kpart(7)` because every single viable point achieved $\omega(\bar J) \ge 8$ directly!).

| Stratum | $H_{5,0}$ (`W_empty` / `live_I` / `live_W_only` / `min ω`) | $H_{5,1}$ (`W_empty` / `live_I` / `live_W_only` / `min ω`) |
|---|---|---|
| `algebraic` (8) | `7 / 1 / 0 / 20` | `0 / 7 / 1 / 10` |
| `fourier_slice` (19) | `16 / 1 / 2 / 14` | `14 / 3 / 2 / 9` |
| `f3_nbhd` (40) | `8 / 0 / 32 / 13` | `12 / 20 / 8 / 8` |
| `grid_4d` (162) | `160 / 0 / 2 / 17` | `142 / 7 / 13 / 10` |
| `rand_4d` (240) | `240 / 0 / 0 / —` | `232 / 2 / 6 / 12` |
| `real_3d_grid` (200) | `200 / 0 / 0 / —` | `168 / 12 / 20 / 8` |
| `real_3d_rand` (100) | `100 / 0 / 0 / —` | `90 / 7 / 3 / 10` |
| `boundary` (60) | `60 / 0 / 0 / —` | `60 / 0 / 0 / —` |
| **Total (829 each)** | **`791 / 2 / 36 / [13, 18, 20]`** (`38` viable) | **`718 / 58 / 53 / [8, 12, 20]`** (`111` viable) |

- **Key structural contrast:**
  - For **$H_{5,0}$**, `300/300` real $O(3)$ points, `240/240` random 4D points, and `60/60` boundary points are `W_empty`; viability is strictly confined to $F_3$ (`live_I`, $\omega = 20$ in scan / $28$ deep) and a narrow complex non-maximal `live_W_only` halo around $F_3$ ($\omega \in [13, 20]$; NM optimization reached $\omega = 10$ at `near_F3_nonmax_1`).
  - For **$H_{5,1}$**, genuine viable islands exist both in 4D complex $U(3)$ and on 3D real $O(3)$ (`19 live_I + 23 live_W_only` among `300` real $O(3)$ samples), with $\omega \in [8, 20]$ (median `12`) across all `111` viable points. In `clique_min_opt`, `H_5_1/near_F3_I` saw `6` on its fast `hard[:90]` surrogate, then `full_check` verified $\omega = 9$, `excluded_K7 = True`, `alarm = False`.
  - Deep $F_3$ diagnostics (`f3_allstate_diagnostic`): $H_{5,0}(F_3)$ has `nr=18, nl=111`, $\omega(I_3/3) = 28$, `milp_ub = 246`; $H_{5,1}(F_3)$ is generic (`nr=18, nl=153`), $\omega(I_3/3) = 14$, `milp_ub = 137`.

---

## 4. Verification & Reproducibility

Running `cd round11/order5_m6 && bash verify_all.sh` inside the sandbox on stock `/usr/bin/python3 -B` (Python 3.9.6 stdlib only):
1. Confirms `0` cache/binary/temp files in `round11/order5_m6/`.
2. Verifies `shasum -a 256 -c SHA256SUMS` across all track files.
3. Audits `verify_order5_m6_r11.py` AST (`0` float literals, `0` `float()` calls, `0` `and False`, `0` unused top-level defs).
4. Confirms `3/3` refusal guards (`-O`, `PYTHONOPTIMIZE=1`, `--bogus`).
5. Replays all `[1/5]`–`[5/5]` exact zero-float checks + `39/39` non-vacuous hostile negative controls (with explicit positive baselines for `P`, `EA`, `EI`, triple bundle, quad bundle, and non-maximal witness) in `~23 s`.
