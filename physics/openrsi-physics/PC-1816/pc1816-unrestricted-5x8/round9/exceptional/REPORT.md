# Round 9 Line 2 — Two Untouched Exceptional 3D Reflection-Group Structures: Klein $G_{24}$ and Valentiner $G_{27}$

**Scope:** `/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/`  
**Headline verdict:** **No `< 45` two-qutrit zero-error game (and no non-Hesse viable `m = 4` configuration)** exists across our exact algebraic closures and general-POVM screens of the Klein group $G_{24} = 2 \times \mathrm{PSL}(2,7)$ over $\mathbb{Q}(\sqrt{-7})$ and the Valentiner group $G_{27} = \langle -I_3, 3\cdot A_6 \rangle$ over $\mathbb{Q}(\omega, \sqrt{5})$. The global PC-1816 minimum remains **OPEN** (current record: Cabello $5 \times 9 = 45$; best all-real in repo: $7 \times 7 = 49$).

Every claim below carries an explicit rigor label: **`[exact]`** (machine-verified zero-float algebraic proof in stock `/usr/bin/python3 -B` 3.9.6 stdlib), **`[numerical]`** (Clarabel/HiGHS general-POVM screening with `mu_cut = 1e-9` applied strictly before summing), **`[negative search]`** (non-exhaustive sampled orbit screens), or **`[literature]`** (known group/KS context).

---

## 1. Exact First-Principles Algebraic Structures (`[exact]`)

All combinatorial counts below are independently re-derived from the $4$ exact reflection generators and verified with zero floats by both [verify_exceptional_r9.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/verify_exceptional_r9.py) (Sylvester minors) and the zero-shared-import [independent_verify_exceptional_r9.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/independent_verify_exceptional_r9.py) (`Fraction` reverse `LDL^†` + reverse Schur complement), backed by [cert_klein_val_structure_r9.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/certs/cert_klein_val_structure_r9.json.gz) (`2,951 B`).

### 1.1 Klein Reflection Group $G_{24} = 2 \times \mathrm{PSL}(2,7)$ over $\mathbb{Z}[\alpha]$, $\alpha = \frac{1 + i\sqrt{7}}{2}$ (`[exact]`)
- **Ring & generators:** $\alpha^2 = \alpha - 2$, $\bar\alpha = 1 - \alpha$, $|\alpha|^2 = 2$. Order-2 unitary reflections $I_3 - 2\frac{|v\rangle\langle v|}{\|v\|^2}$ along $v \in \{(1,0,0), (1,-1,0), (0,1,-1), (1,1,\alpha)\}$ generate exact $|G_{24}| = 336$ (`[exact]`).
- **21 reflection rays (`Klein_21`) & 14 ONBs (`Klein_14`):**
  - Pairwise overlap histogram on `Klein_21` (`210` pairs): $\{0: 42,\; \tfrac{1}{4}: 84,\; \tfrac{1}{2}: 84\}$.
  - Exactly **`14` ONBs**, each ray lying in `2` ONBs ($21 \times 2 / 3 = 14$). The ONB ray-sharing graph is bipartite $3$-regular, partitioning `Klein_14` into **two pairwise-disjoint 7-ONB partitions** $A \sqcup B$ (`part_A`, `part_B`), each covering all `21` rays.
  - **Arithmetic obstruction on `Klein_21`:** Because all overlaps on `Klein_21` are multiples of $\tfrac{1}{4}$, a uniform $k$-outcome tight frame on `Klein_21` requires $\frac{k}{3} - 1 \in \frac{1}{4}\mathbb{Z}$, forcing $3 \mid k$; hence `Klein_21` hosts **`0` uniform `4`-frames, `0` uniform `5`-frames, and `0` `7`-ETFs**. Exhaustive check over $\binom{21}{4} = 5{,}985$ quadruples and $\binom{21}{5} = 20{,}349$ quintuples confirms **`0` minimal `4`- or `5`-outcome rank-one POVMs** (even with non-uniform positive weights, `[numerical]` on non-uniform rank check), while `Klein_21` hosts **`14` ONB-free minimal uniform `6`-outcome tight frames** (`Klein_u6_14`, `[exact]`).
- **49 special lines (`Klein_21` + `Klein_28`) & non-projective Klein frames:**
  - Special lines $(v_i \times v_j)^*$ of `Klein_21`: **`49` total** = `21` original (incidence `4`) + **`28` new lines (`Klein_28`, incidence `3`, single $G_{24}$-orbit)**.
  - Pairwise overlap histogram on `Klein_28` (`378` pairs): $\{\tfrac{1}{9}: 84,\; \tfrac{2}{9}: 168,\; \tfrac{4}{9}: 84,\; \tfrac{7}{9}: 42\}$ (zero internal orthogonalities, so `Klein_49` has only the same `14` ONBs).
  - **`Klein_28` hosts exactly `14` regular-tetrahedral `4`-outcome tight frames** (`Klein_tet14`, $|\langle u|v\rangle|^2 = \tfrac{1}{9}$, $\sum \frac{3}{4}|v\rangle\langle v| = I_3$) **and `8` seven-outcome equiangular tight frames** (`Klein_etf8`, $|\langle u|v\rangle|^2 = \tfrac{2}{9}$, $\sum \frac{3}{7}|v\rangle\langle v| = I_3$).
- **Projective automorphism group & KS colorability:**
  - Exact antiunitary involution $U_{\mathrm{klein}} = \begin{pmatrix} 1 & 0 & 0 \\ 0 & -\bar\alpha/2 & \bar\alpha/2 \\ 0 & \bar\alpha/2 & \bar\alpha/2 \end{pmatrix} \in M_3(\mathbb{Z}[\alpha][\tfrac{1}{2}])$ satisfies $U_{\mathrm{klein}} U_{\mathrm{klein}}^\dagger = I_3$, $U_{\mathrm{klein}} U_{\mathrm{klein}}^* = I_3$, swaps $A \leftrightarrow B$, and generates exact $|\mathrm{Aut}_{\mathrm{proj}}(\mathrm{Klein})| = |\mathrm{PGL}(2,7)| = 336$ (`168` unitary + `168` antiunitary).
  - `Klein_21` (`14` ONBs, `42` edges) and `Klein_49` (`14` ONBs, `126` edges) are **`0-1` KS-colorable** (explicit exact `0-1` coloring verified on all `14` ONBs and `126` edges).
  - Exact `PGL(2,7)` orbit counts of `Klein_14` ONBs for $m = 4\dots 11$: **`(12, 15, 24, 24, 24, 15, 12, 5)`** = **`131` orbits (`15,808` configs)**; exact `Klein_36` (`14` ONBs + `14` tet4 + `8` etf7) $m = 4$ count: **`291` orbits (`58,905` configs)**.

### 1.2 Valentiner Reflection Group $G_{27} = \langle -I_3, 3\cdot A_6 \rangle$ over $\mathbb{Z}[\omega, \phi]$, $\omega = e^{2\pi i/3}, \phi = \frac{1+\sqrt{5}}{2}$ (`[exact]`)
- **Ring & generators:** $\omega^2 = -1 - \omega$, $\phi^2 = 1 + \phi$. Order-2 reflections along $v \in \{(1,0,0), (0,1,0), (1, \phi-1, \phi), (0, 1, -\omega)\}$ (whose squared norms are exact integers `1, 1, 4, 2`!) generate exact $|G_{27}| = 2{,}160$ (`[exact]`).
- **45 reflection rays (`Val_45`), 30 ONBs, and 10 Hesse 9-SICs (resolving the round-brief check note):**
  - Pairwise overlap histogram on `Val_45` (`990` pairs): $\{0: 90,\; \tfrac{3-\sqrt{5}}{8}: 180,\; \tfrac{1}{4}: 360,\; \tfrac{1}{2}: 180,\; \tfrac{3+\sqrt{5}}{8}: 180\}$.
  - Exactly **`30` reflection ONBs** (`2` per ray), with **`0` MUB pairs** among them ($\tfrac{1}{3}$ does not occur on `Val_45`!).
  - **`Val_45` hosts exactly `10` Hesse `9`-outcome SIC-POVMs** (`Val_sic10`, $|\langle u|v\rangle|^2 = \tfrac{1}{4}$, $\sum \frac{1}{3}|v\rangle\langle v| = I_3$). Each ray lies in `2` SICs and every pair of SICs intersects in **exactly `1` ray** (`{1: 45}`, realizing the line graph of $K_{10}$).
- **201 special lines = `45` original + `120` Hesse-MUB lines (`Val_120`) + `36` icosahedral lines (`Val_36`):**
  - Special lines $(v_i \times v_j)^*$ of `Val_45`: **`201` total** = `45` original (inc `4`) + **`120` new lines (`Val_120`, inc `3`)** + **`36` new lines (`Val_36`, inc `5`)**.
  - **`Val_120` hosts exactly `40` ONBs partitioning into `10` pairwise-disjoint copies of the `4` Hesse MUBs** (`10 × 4 = 40` ONBs, `10 × 12 = 120` rays). Each copy has exact $|\langle u|v\rangle|^2 = \tfrac{1}{3}$ across distinct bases and exact $\mathbb{Q}(\omega)$ 3-cycle Bargmann invariants $27\,\mathrm{tr}(P_a P_b P_c)^2 \in \{-\omega^k\}$ confirming unitary equivalence to the standard Hesse 4-MUBs; its stabilizer in $G_{27}$ is the order-`216` Hessian group, and under the unitary map to $E_{57}$ (`[numerical]` check), exactly `12` rays of `Val_120` (the copy) and `9` rays of `Val_45` (its dual `9`-SIC!) land in $E_{57}$.
  - **`Val_36` hosts exactly `12` icosahedral `6`-outcome ETFs** (`|\langle u|v\rangle|^2 = \tfrac{1}{5}`, $\sum \frac{1}{2}|v\rangle\langle v| = I_3$).
  - Cross-orthogonalities: `(Val_45, Val_120) = 360`, `(Val_45, Val_36) = 180`, `(Val_120, Val_36) = 0`; `Val_165 = Val_45 ∪ Val_120` and `Val_201` have **`0` mixed ONBs** (`70 = 30 + 40` total ONBs).
- **Projective automorphism group & KS-uncolorability:**
  - Exact symmetric antiunitary involution $U_{\mathrm{val}} = \begin{pmatrix} 1 & 0 & 0 \\ 0 & \frac{\phi + \omega(\phi-1)}{2} & \frac{\phi-1-\omega}{2} \\ 0 & \frac{\phi-1-\omega}{2} & \frac{1+\omega\phi}{2} \end{pmatrix} \in M_3(\mathbb{Z}[\omega, \phi][\tfrac{1}{2}])$ satisfies $U_{\mathrm{val}}^T = U_{\mathrm{val}}$, $U_{\mathrm{val}} U_{\mathrm{val}}^\dagger = I_3$, $U_{\mathrm{val}} U_{\mathrm{val}}^* = I_3$, and generates exact $|\mathrm{Aut}_{\mathrm{proj}}(\mathrm{Val})| = |S_6| = 720$ (`360` unitary + `360` antiunitary).
  - Individually, `Val_45` (`30` ONBs) and `Val_120` (`40` ONBs) are **`0-1` KS-colorable** (`[exact]` explicit colorings). Together, **`Val_165` is KS-UNCOLORABLE** (consistent with `[literature]` Waegell–Aravind 2017 on $G_{27}$ KS sets): we certify an exact **`39`-ray, `13`-ONB (`4` Hesse MUBs + `9` `Val_45` ONBs) KS-UNSAT subset** over $\mathbb{Z}[\omega, \phi]$ in `72` deterministic unit-propagation backtracking nodes (`[exact]`, independently confirmed with reverse 0-first branching).

---

## 2. Exact All-State Theorems (`[exact]`)

### Theorem E1 (Universal 24-Matrix Klein Rigidity & 8-Clique Bound over $\mathbb{Z}[\alpha]$) `[exact]`
Let $H_0 = \begin{pmatrix} 1 & 3-2\alpha & 1-\alpha \\ 1+2\alpha & -3 & -3+\alpha \\ \alpha & -2-\alpha & 2 \end{pmatrix} \in M_3(\mathbb{Z}[\alpha])$. Its $G_{24}$-conjugation orbit $\mathcal{O}(H_0) = \{M H_0 M^\dagger : M \in G_{24}\}$ has size **`24`** with every entry coordinate in $\{-3,-2,-1,0,1,2,3\}$, satisfies $\operatorname{tr}(H)=0$, $\sum_{H \in \mathcal{O}(H_0)} H = 0$, $\operatorname{rank}_{\mathbb{Q}}\mathcal{O}(H_0) = 8$, and for every $H \in \mathcal{O}(H_0)$, the set $R(H) = \{v \in \mathrm{Klein}_{21} : P_v^\perp H P_v^\perp \succeq 0\}$ has size `7` and hits **all `14` Klein ONBs in exactly `1` ray each**.
1. **Universal singleton viability:** For **every** nonempty subset $S \subseteq \mathrm{Klein}_{14}$ ($1 \le m \le 14$, all $16{,}383$ subsets simultaneously), $W_{\mathbb{C}}(S) \subseteq \{I_3/3\}$ (since every $G \in W_{\mathbb{C}}(S)$ satisfies $\langle H, G\rangle \ge 0$ for all $H \in \mathcal{O}(H_0)$ with sum $0$ and rank $8$, forcing $G = I_3/3$).
2. **Universal 8-clique lower bound:** Eight of the `24` universal words form an exact pairwise-incompatible **`8`-clique** at $G = I_3/3$ (`28` exact $\mathbb{Z}[\alpha]$ pair separators with $\operatorname{tr}(H_{ab}) < 0$, PSD on shared ray planes, and $\ge 0$ on every cross-product special line), proving $\min_{\mathrm{POVM}}(S) \ge 8$ over **all** states and **all** finite complex Bob POVMs whenever $W_{\mathbb{C}}(S) = \{I_3/3\}$ (product $\ge 7\times 8 = 56 > 45$ for all $m \ge 7$).

### Theorem E2 (Complete Exact All-State Closure of `Klein_14` $m = 4\dots 11$ and `Klein_36` $m = 4$) `[exact]`
Certified in [cert_klein_allstate_r9.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/certs/cert_klein_allstate_r9.json.gz) (`41,615 B`) over $\mathbb{Z}[\alpha]$:
- **100% of all `131/131` `PGL(2,7)`-orbits (`15,808` configurations) of `Klein_14` ONBs ($m = 4\dots 11$):**
  - **`120` orbits (`15,435` configs, including 100% of $m=4,5,6$):** exact $W_{\mathbb{C}} = \emptyset$ ($\sum H_k = -M \prec 0$).
  - **`11` live orbits (`373` configs: `1` at $m=7$ [size `2` = $A, B$], `1` at $m=8$ [`14`], `2` at $m=9$ [`42+14`], `4` at $m=10$ [`56+21+56+14`], `3` at $m=11$ [`84+56+14`]):** exact $W_{\mathbb{C}} = \{I_3/3\}$ and exact universal `8`-clique ($\min_{\mathrm{POVM}} \ge 8 > T(m)$).
  - Moreover, for the unique live $m = 7$ partition $A$, **`5` Klein ONBs + all `8` seven-outcome Klein ETFs form an exact `7 × 13 = 91` zero-error cover** over all `2,187/2,187` words (`[exact]` in structure cert; numerically CG gives `LP* = 11.5`, `MILP = 13`, and no projective-only cover exists).
- **100% of all `291/291` `PGL(2,7)`-orbits (`58,905` configurations) of `Klein_36` $m = 4$ pure & hybrid quadruples** (mixing `14` ONBs + `14` tet4 + `8` etf7): **exact $W_{\mathbb{C}} = \emptyset$**.

### Theorem E3 (Complete Exact All-State Non-Hesse $m = 4$ Closure of Valentiner `Val_45` & `Val_120`) `[exact]`
Certified in [cert_val_m4_exact_r9.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/certs/cert_val_m4_exact_r9.json.gz) (`18,252 B`) over $\mathbb{Z}[\omega, \phi]$ (with dual matrices in $\mathbb{Z}[\omega] \subset \mathbb{Z}[\omega, \phi]$):
- Among **all `64` $S_6$-orbits (`27,405` configs) of `Val_45` $m = 4$ reflection ONBs** and **all `184` $S_6$-orbits (`91,390` configs) of `Val_120` $m = 4$ Hesse-MUB ONBs** (total **`248` orbits, `118,795` quadruples**):
  - **`247 / 248` orbits (`118,785 / 118,795` quadruples — 100% of `Val_45` and all `183` cross-copy `Val_120` orbits) have exact $W_{\mathbb{C}} = \emptyset$**.
  - The **unique** viable orbit is the `1` orbit of the `10` single Hesse `4`-MUB copies (`W_{\mathbb{C}} = \{I_3/3\}`, Titov `4 × 12 = 48`).

---

## 3. Live Positive Controls & General-POVM Screening Results (`[numerical]` / `[negative search]`)

### 3.1 Live Positive Controls (`[numerical]`, [positive_controls_r9.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/results/positive_controls_r9.json))
All `6/6` controls passed (`4.853 s`) using `povm_core_r8.run_cg_rigorous` (`mu_cut = 1e-9` strictly before summing, AST-verified position `5 < 6`, synthetic `200,000 × 5e-10` dual test `4.0001 -> 4.0`):
- `Cabello 5×9 = 45`: `LP = 9.0, LB = 9.0, MILP = 9`, `0/243` uncov (`comp = True`).
- `Titov 4×12 = 48`: `proj_uncov = 81/81` $\to$ unseeded CG recovers `LP = 12.0, LB = 12.0, MILP = 12` (`[4]*12` outcomes, `comp = True`).
- `Fourier F7 7×7 = 49`: `proj_uncov = 84/2187` $\to$ unseeded CG recovers `LP = 7.0, LB = 7.0, MILP = 7` (`[3,3,3,3,3,3,4]` outcomes, `comp = True`).
- `Real 5×11 = 55`: `proj_uncov = 3/243` $\to$ unseeded CG recovers `LP = 10.5, LB = 10.5, MILP = 11` (`comp = True`).
- `Negative W_empty` (`E57 m=8 [0..6,10]`): `w_status = W_empty, alarm = False`.

### 3.2 Exhaustive Klein Pure & Hybrid General-POVM Screen (`[numerical]`, [klein_summary_r9.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/results/klein_summary_r9.json), [klein_live11_deep_r9.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/results/klein_live11_deep_r9.json))
Total screened: **`1,362` `PGL(2,7)`-orbits (`299,459` configurations), `1,362/1,362` `comp = True`, `0` alarms, `0` live $m = 4$** (plus `8` `k7 + 1..2` tet/etf hybrid orbits in `klein_live11_deep_r9.json`, `0` alarms):

| Family | $m$ | Orbits | Configs | `comp=True` | `W_empty` | `live_at_I` | `min_lb_I` | Alarms | Status |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `klein_onb14` | 4–6 | 51 | 6,006 | 51 | 51 | 0 | — | 0 | `[exact]` Thm E2 |
| `klein_onb14` | 7–11 | 80 | 9,802 | 80 | 69 | 11 | 4.23–7.00 (exact $\ge 8$) | 0 | `[exact]` Thm E1/E2 |
| `klein_tet14` | 4–7 | 75 | 9,438 | 75 | 75 | 0 | — | 0 | `[numerical]` (`m=4` `[exact]`) |
| `klein_etf8` | 4–8 | 6 | 163 | 6 | 6 | 0 | — | 0 | `[numerical]` (`m=4` `[exact]`) |
| `klein_u6_14` | 4 | 12 | 1,001 | 12 | 12 | 0 | — | 0 | `[numerical]` |
| `klein_hyb36_m4` (mixed) | 4 | 265 | 56,833 | 265 | 265 | 0 | — | 0 | `[exact]` Thm E2 |
| `klein_hyb_*` (3–4 ONB + 1–2 tet/etf) | 5 | 425 | 106,106 | 425 | 425 | 0 | — | 0 | `[numerical]` |
| `klein_hyb_*` (5 ONB + 1 tet/etf) | 6 | 181 | 44,044 | 181 | 181 | 0 | — | 0 | `[numerical]` |
| `klein_hyb_*` (6 ONB + 1 tet/etf) | 7 | 267 | 66,066 | 267 | 267 | 0 | — | 0 | `[numerical]` |
| `k7 + 1..2 {tet4, etf7}` (`deep`) | 8–9 | 8 | — | 2 | 0 | 8 | 4.053–5.167 (`> T(m)`) | 0 | `[numerical]` |

Every one of the `11` live `Klein_14` orbits has `nr = 21`, `W = {I_3/3}`, `LP* ∈ [11.0, 11.5]`, and `MILP = 13` (product `91..143`, achieved by `5` ONBs + `8` `7`-ETFs).

### 3.3 Valentiner Pure & Hybrid General-POVM Screen (`[numerical]` / `[negative search]`, [valentiner_summary_r9.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/results/valentiner_summary_r9.json))
Total screened: **`1,091` $S_6$-orbits (`561,624` configurations), `0` live non-Hesse $m = 4$** (`0` alarms across all `961` $m \le 8$ orbits [`484,302` configs] and all `422` `Val_45` orbits [`233,578` configs]):

| Family | $m$ | Orbits | Configs | `comp=True` | `W_empty` | `live_at_I` | `deadI_liveW` | Alarms | Scope / Label |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `val45_onb` | 4 | 64 | 27,405 | 64 | 64 | 0 | 0 | 0 | 100% `[exact]` Thm E3 |
| `val120_onb` | 4 | 184 | 91,390 | 184 | 183 | 1 (Hesse-4, `LB=12`) | 0 | 0 | 100% `[exact]` Thm E3 |
| `val36_etf6` / `val_sic10` | 4 | 7 | 705 | 7 | 7 | 0 | 0 | 0 | 100% `[numerical]` |
| `val_hyb_{h3_p1,3v45_1etf,2v45_2etf,1onb_3etf}` | 4 | 211 | 94,910 | 211 | 211 | 0 | 0 | 0 | 100% `[numerical]` |
| `val45_onb` | 5 | 244 | 142,506 | 244 | 244 | 0 | 0 | 0 | 100% `[numerical]` |
| `val36_etf6` (`m=5,6`) / `val_hyb_4v45_1etf` (`m=5`) | 5–6 | 52 | 24,816 | 48 | 52 | 0 | 0 | 0 | `[numerical]` / `[neg search]` |
| `hesse4_plus1` (`V45/V120/V36/SIC10`) | 5 | 6 | 880 | 6 | 0 | 6 (`LB ∈ {9,12}`) | 0 | 0 | 100% `[numerical]` |
| `hesse4_plus2` (`V45/V120/V36`) | 6 | 61 | 30,030 | 61 | 0 | 61 (`LP ≥ 12.0`) | 0 | 0 | 100% `[numerical]` |
| `hesse4_plus3_{c1,v36,v45}` | 7 | 77 | 43,160 | 71 | 0 | 77 (`LP ≥ 12.0`) | 0 | 0 | 100% `[numerical]` |
| `hesse4_plus4_c1` & `hesse4_plus_v45ks` | 8 | 16 | 10,485 | 10 | 0 | 16 (`LP ≥ 12.0`) | 0 | 0 | `[negative search]` |
| `val45_dense` | 6–10 | 94 | 49,767 | 94 | 94 | 0 | 0 | 0 | `[negative search]` |
| `val45_dense` | 11 | 20 | 13,800 | 20 | 19 | 0 | **1** (`LB=5.0>4`) | 0 | `[negative search]` |
| `hesse4_plus_v45ks` / `hesse8_plus_*` | 9–11 | 55 | 31,770 | 0 | 0 | 55 | 0 | **33** (`UNRESOLVED_TIGHT`) | `[negative search]` (see note) |

- **Notable `Val_45` non-maximal standout (`[numerical]`):** `val45_dense` $m = 11$ orbit `rep = [0,1,2,3,4,5,6,10,11,14,21]` (`size = 720`, `nr = 22, nl = 112, nw = 1187, comp = True`) is a genuine **`dead_at_I_live_W`** configuration ($I_3/3 \notin W$, $W \neq \emptyset$ with verified extreme states at $\|G - I_3/3\|_F \in \{0.1049, 0.1202\}$, eigenvalues `[0.238, 0.363, 0.400]`), cleanly excluded at both probed non-maximal states by an immediate **`5`-clique (`best_lb = 5.0 > 4 = T(11)`)**.
- **Transparent note on the `33` sampled $m = 9\dots 11$ `UNRESOLVED_TIGHT` rows (`[negative search]`):** All `33` raw timeout flags occur strictly in the sampled (`comp = False`, `nw = 2600`, `nl = 212..365`) $m \in \{9, 10, 11\}$ `hesse4_plus_v45ks` (`11`) and `hesse8_plus_{c2,v36,v45hit}` (`22`) orbits where `contains_hesse4 = True` (only $I_3/3$ was tested), `milp_val = None`, and `lp_restricted ∈ [6.44049, 342.0]` (median `19.1724`) vs `T(m) = 4`. Round 10 later certified all 33 at $I_3/3$. Other marginals remain open. CG pricing hit its node/time cap because `27..33` disjoint rays produce `212..365` special lines and require large $4$-partition cut sets (`|S| > 30`).

---

## 4. Verification & Reproducibility

Run sandboxed with stock `/usr/bin/python3 -B` (3.9.6, stdlib-only, zero floats in AST, refuses `-O`/`PYTHONOPTIMIZE=1`/`--bogus`, `32/32` built-in hostile negative controls, ~`12 s` total):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional && bash verify_all.sh
```
This verifies:
1. `SHA256SUMS` across all deliverables (`61.3 KiB` compressed certs total).
2. CLI/optimization guards (`-O`, `PYTHONOPTIMIZE=1`, `--bogus`) on both verifiers.
3. [verify_exceptional_r9.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/verify_exceptional_r9.py): exact group closures (`336`, `2160`), ray/ONB/frame/orbit counts, `Val_165` `39`-ray KS-UNSAT, `410/410` Klein + `247/247` Valentiner $m=4$ exact algebraic certificates, receipt reconciliation, and `32/32` hostile negative controls.
4. [independent_verify_exceptional_r9.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/exceptional/independent_verify_exceptional_r9.py): zero-shared-import independent replay over $\mathbb{Q}(\sqrt{-7})$ and $\mathbb{Q}(\sqrt{5}, \sqrt{-3})$ using exact `Fraction` reverse `LDL^†` and reverse Schur complement, plus reverse-branch KS-UNSAT.
