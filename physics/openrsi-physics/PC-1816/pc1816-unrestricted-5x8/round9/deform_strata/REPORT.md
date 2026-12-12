# PC-1816 Round 9 (Line 3: `deform_strata`): Exact Sweeps Along Deformation Families (`Cabello-5 / Real-5` Unified Variety $\mathcal{F}(U)$ & `Peres-33 P7(z)`)

**Track:** `round9/deform_strata/` (Line 3 — exact nonlinear deformation varieties, complete extra-incidence stratum enumeration, exact algebraic `W = ∅` Farkas certificates, and `Peres-33 P7(z)` circle factorization)  
**Owner:** `rigidity_c2`  
**Status:** Complete — **no `< 45` overall game, no `< 49` all-real game, and no new inequivalent `5×9` game found (`0` alarms across all `20` extra-incidence strata, `345` reproducible stratum points, `8` exact zero-float `W = ∅` Farkas certificates, and the `P7(z)` circle)**. Global PC-1816 minimum remains **OPEN** (`Cabello 5×9 = 45` `[literature]`; repo all-real best remains `Peres-33 7×7 = 49` `[exact]`).  
**Standalone verification command (sandboxed, stock `/usr/bin/python3 -B` 3.9.6, stdlib-only):**
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/deform_strata
bash verify_all.sh
```

---

## 1. Convention & Claim-Label Policy

- **Deformation family $\mathcal{F}(U)$:** For $U \in U(3)$ (complex) or $U \in SO(3)$ (real), define the five-basis Alice configuration
  $$\mathcal{F}(U) = \{I_3,\; U,\; D_z U,\; D_y U,\; D_x U\}, \qquad D_z = \operatorname{diag}(1,1,-1),\; D_y = \operatorname{diag}(1,-1,1),\; D_x = \operatorname{diag}(-1,1,1),$$
  modulo left/right diagonal phases $U(1)^2 \times U(1)^3$ (`4D` real parameters in $\mathbb{C}^3$, globally parameterized by CKM $(\theta_{12}, \theta_{13}, \theta_{23}, \delta)$; `3D` in $\mathbb{R}^3$, globally rationally parameterized by unit quaternions $q \in \mathbb{RP}^3$ since $-U$ leaves $\mathcal{F}(U)$ invariant).
- **Antidistinguishability feasibility set $W$:** For Alice settings $S_0,\dots,S_{m-1}$ and minimal ray-set words $R(w)$, $W = \{G \succeq 0,\, \operatorname{Tr} G = 1 : G \in K(w) = \sum_{r \in R(w)} \mathrm{PSD}(r^\perp)\ \forall w\}$. An exact Farkas dual certificate proves $W = \emptyset$ over **all** two-qutrit quantum states (pure or mixed, maximal or non-maximal, rank-deficient or full-rank) and **all** finite complex Bob POVMs by exhibiting Hermitian matrices $H_w = H_w^\dagger$ ($w \in S$) with $B_r^\dagger H_w B_r \succ 0$ ($2\times 2$ strictly PD for every $r \in R(w)$) and $-\sum_{w \in S} H_w \succ 0$ ($3\times 3$ strictly PD).
- **Claim labels:** `[exact]` (zero-float arithmetic over $\mathbb{Z}, \mathbb{Q}, \mathbb{Q}(\sqrt{p}, i\sqrt{q}), \mathbb{Z}[\mathbf{u}], \mathbb{Q}(\sqrt{2})[z]$ replayed by `verify_deform_strata_r9.py`), `[numerical]`, `[negative search]`, `[literature]`.

---

## 2. Executive Summary

| Result | Label | Summary | Artifact / Verifier |
|---|---|---|---|
| **Theorem D1 (Exact Unification of `Cabello-5` & `Real-5`)** | `[exact]` | `Cabello-5` ($U = F \in \mathbb{Q}(\sqrt{3}, i)$, $|J|^2 = 1/108$) and `Real-5` ($U = H_0 = \frac{1}{3}\begin{psmallmatrix}1&2&2\\2&1&-2\\2&-2&1\end{psmallmatrix} \in \mathbb{Q}$) have **set-identical `18` baseline coplanar triples (`69` special lines)** and lie on the **exact same `4D` complex / `3D` real nonlinear variety $\mathcal{F}(U)$** (`0` secondary branch at $u_{00} = 0$: flag Jacobian `rank = 18, null = 12 = 8 + 4, sv_18/sv_19 = 0.953 / 5.24e-10` `[numerical]`). Live exact positive controls pass `0/243` uncovered for `Cabello 5×9 = 45` and `Real 5×11 = 55`. | `verify_deform_strata_r9.py` `[1/7]` |
| **Theorem D2 (Exact `455`-Triple & `105`-Pair Factorization)** | `[exact]` | Over $\mathbb{Z}[u_{00},\dots,u_{22}]$, ALL `C(15,3) = 455` determinants (`0` unmatched) partition into `18` baseline zeros + `5` ONBs + `228` Type-Z + `36` Type-H + `144` Type-P + `24` Type-Q, yielding **exactly `33` irreducible extra-incidence hypersurfaces** in `4` orbits of $G_{\mathrm{sym}} = (S_3 \times S_3) \rtimes \mathbb{Z}_2$ ($|G_{\mathrm{sym}}| = 72$ in $\mathbb{C}^3$, `36` in $\mathbb{R}^3$): `9 Z + 9 H + 9 P + 6 Q`. ALL `105` pairwise overlaps partition into `15` baseline orth + `18` Type-H + `72` Type-Z. | `verify_deform_strata_r9.py` `[2/7]` |
| **Theorem D3 (Universal Reality & Complex Classification)** | `[exact]` | Exact 6-variable polynomial identities over $\mathbb{Z}[a_0,a_1,a_2,b_0,x_1,y_1]$ prove: (i) **`Im(Q_π(U)/det(U)) = -4 J(U)` identically for ALL `6` $\pi \in S_3$**, (ii) **`P_{rc}(U) = 0 ⇒ J(U) = 0`** (plus exact `2D` real formula $M_{10} = \frac{a(1-a-b)}{a+b-4ab}$), and (iii) **`Z_{rc} = 0 ⇒ J = 0`**. Hence there are **EXACTLY THREE** genuinely complex ($J \neq 0$) non-degenerate extra-incidence strata (`C1` `dim 3`, `C2` `dim 2`, `C3` `dim 1`) and **ZERO `0D` complex strata**. Also proves exact collapse `Z00+H10+H20 ⇒ P01=P02=Q012=Q021=0`. | `verify_deform_strata_r9.py` `[3/7]` |
| **Complete `20`-Stratum Catalog (`nb = 5`) & `4` Exact Real `0D` Points** | `[exact]` + `[numerical]` | `3` complex (`C1..C3`) + `17` real $SO(3)$ strata (`4` `2D` + `9` `1D` + `4` `0D` isolated points: `U_ico` in $\mathbb{Q}(\sqrt{5})$ [`70` copl, `31` lines], `H3_real` quartic `16t⁴-16t³+28t²-12t+1`, `H00_P01_P10` over $\mathbb{Q}(\sqrt{2})$, and `H00_H11_P01` cubic `16a³-16a²+8a-1`). | `verify_deform_strata_r9.py` `[4/7]`, `results/stratum_catalog_r9.json` |
| **`8` Exact Zero-Float `W = ∅` Farkas Certificates** | `[exact]` | One exact certificate per major stratum family (`0d_u_ico`, `c1_pt`, `c2_pt`, `c3_mid`, `r2d_z00`, `r2d_h00`, `r2d_p00`, `r2d_q012`) replayed over $\mathbb{Q}(\sqrt{p}, i\sqrt{q})$ via exact `2×2` & `3×3` Sylvester minors (`7,487 B` total compressed; `0` floats). | `certs/cert_w_empty_*.json.gz`, `verify_deform_strata_r9.py` `[5/7]` |
| **Dense Extra-Incidence Stratum Screening & Interior Islands** | `[negative search]` + `[numerical]` | **`345/345` tested points across ALL `20` extra-incidence strata are `W = ∅` (`0` viable, `0` alarms)**. Viable interior probes: `Cabello-5` (`W_dev = 0.063757`, `LP* = 9.0`, nonmax `lb = 9.0`), `Real-5` (`W_dev = 0.004114`, `LP* = 10.5, MILP = 11`, nonmax `lb = 18.81 / 26.11`), new exact real interior point **`Cab_real` over $\mathbb{Q}(\sqrt{3})$** (`W = {I_3/3}`, `LP* = 14.0`), complex sliver `δ = 0.0982` (`dead_at_I_live_W`, `lb = 9.0`). | `results/stratum_catalog_r9.json` |
| **Bonus #3: Exact `Peres-33 P7(z)` Factorization & Unique `z*` Orbit** | `[exact]` + `[numerical]` | Exact palindromic `gcd` over $\mathbb{Q}(\sqrt{2})[z]$ across ALL `C(21,3) = 1,330` triples (`76` baseline zeros) and `C(21,2) = 210` pairs (`30` baseline orths) proves **`z* = (±√2 ± i√14)/4`** (`±0.384973π, ±0.615027π`) is the **UNIQUE extra-incidence orbit on $|z| = 1$** (missed by Round 8's 12-angle grid!). Over $\mathbb{Q}(\sqrt{2}, i\sqrt{7})$, `P7(z*)` gains **`+36` coplanar triples (`112` total)** and **`+12` orth pairs (`42` total)**, collapsing special lines `85 → 49`, shrinking `W` to `{I_3/3}` (`W_dev = 0.0`), and raising exact general-POVM `LP*` from `7.0` up to **`11.5`** (`excluded_vs_T6 = True, alarm = False`). | `verify_deform_strata_r9.py` `[6/7]`, `results/stratum_catalog_r9.json` |
| **Self-Test, Audit Hygiene & Replay** | `[exact]` | `30/30` hostile negative controls rejected; `-O`, `PYTHONOPTIMIZE=1`, and unknown flags refused; AST stdlib-only & zero unused defs; `verify_deform_strata_r9.py` runs in **`~13 s`** (`<= 120 s`); compressed certs `7.3 KiB` (`<= 150 MiB`). | `verify_all.sh`, `SHA256SUMS` |

---

## 3. Exact Theorems on $\mathcal{F}(U)$ (`[exact]`)

### 3.1 Theorem D1: Unification of `Cabello-5` and `Real-5` (`[exact]`)
Both `Cabello-5` (`E57 [0, 10, 13, 18, 21]`, $U = F = \frac{1}{\sqrt{3}}\begin{psmallmatrix}1&1&1\\1&\omega&\omega^2\\1&\omega^2&\omega\end{psmallmatrix}$, CKM $(\frac{\pi}{4}, \arcsin\frac{1}{\sqrt{3}}, \frac{\pi}{4}, \frac{\pi}{2})$) and `Real-5` (`followup/real-analogue-game.json`, $U = H_0 = \frac{1}{3}\begin{psmallmatrix}1&2&2\\2&1&-2\\2&-2&1\end{psmallmatrix}$, CKM $(\arctan 2, \arcsin\frac{2}{3}, \arctan 2, 0)$) lie on the exact nonlinear variety $\mathcal{F}(U) = \{I_3, U, D_z U, D_y U, D_x U\}$. Exact verification in `verify_deform_strata_r9.py [1/7]` confirms:
- Both configurations have `nr = 15` distinct rays, `orth = 15` orthogonal pairs, `nl = 69` special lines (`51` deg-2 + `18` deg-3), and **set-identical `18` baseline coplanar triples**.
- Exact live positive controls: `Cabello 5×9 = 45` (`9` ONBs in $\mathbb{Q}(\sqrt{3}, i)$) and `Real 5×11 = 55` (`9` ONBs + `2` eight-outcome POVMs in $\mathbb{Q}$) satisfy exact POVM completeness $\sum w_b |v_b\rangle\langle v_b| = I_3$ and cover **`243/243` (`0` uncovered)** words.
- **Boundary non-branching `[numerical]`:** At a generic $Z_{00}$ boundary point ($u_{00} = 0$, remaining 8 entries nonzero), the `36 × 30` flag-manifold Jacobian preserving the `18` baseline coplanar triples has `rank = 18`, `null_dim = 12 = 8 (SU(3)) + 4 (F(U))`, with singular-value gap `σ_18 / σ_19 = 0.953023 / 5.24e-10` — no secondary nonlinear branch bifurcates off $\mathcal{F}(U)$ at $u_{00} = 0$.
- **Exact `nb = 5` non-degeneracy criterion:** All five bases of $\mathcal{F}(U)$ are pairwise distinct iff no entry has $|u_{rc}|^2 = 1$ and no row contains two entries with $|u_{rj}|^2 = |u_{rk}|^2 = 1/2$.

### 3.2 Theorem D2: Complete `455`-Triple & `105`-Pair Factorization (`[exact]`)
Over $\mathbb{Z}[u_{00},\dots,u_{22}]$, every `3×3` determinant of the `15` rays of $\mathcal{F}(U)$ (`C(15,3) = 455` total, `0` unmatched) factors into:
- `18` identically zero baseline coplanar triples, `1` standard ONB ($\pm 1$), `4` sign-flipped ONBs ($\pm \det U$),
- `228` pure **Type-Z** triples (`u_{rc}`, `u²`, `u³`, `Minor_{rc} = ±(det U) u*_{rc}`, `u·Minor`),
- `36` **Type-H** triples ($\det U - 2 u_{rc}\operatorname{Minor}_{rc} = \det(U)(1 - 2|u_{rc}|^2)$ on $U(3)$),
- `144` **Type-P** triples ($P_{rc} = u_{aj}u_{bk} + u_{ak}u_{bj}$ and $u \cdot P_{rc}$),
- `24` **Type-Q** triples ($\pm Q_\pi$ where $Q_\pi = \operatorname{perm}(U) - 2 u_{0\pi(0)}u_{1\pi(1)}u_{2\pi(2)}$, `4` per $\pi \in S_3$).

All `C(15,2) = 105` pairwise overlaps partition into `15` baseline orthogonal pairs, `18` same-column Type-H overlaps ($\pm(1 - 2|u_{rc}|^2)$), `36` $I_3$-vs-$U$ Type-Z overlaps, and `36` different-column Type-Z overlaps. Thus $\mathcal{F}(U)$ admits **exactly `33` irreducible extra-incidence hypersurfaces** (`9 Z + 9 H + 9 P + 6 Q`), forming **`4` orbits** under $G_{\mathrm{sym}} = (S_3^{\mathrm{row}} \times S_3^{\mathrm{col}}) \rtimes \mathbb{Z}_2^{\mathrm{conj}}$ of order **`72`** (`36` on $SO(3)$).

### 3.3 Theorem D3: Universal Reality & Exact Complex (`J ≠ 0`) Classification (`[exact]`)
Working in canonical diagonal phase gauge ($r_0 = (a_0, a_1, a_2) \in \mathbb{R}^3$, $r_1 = (a_2 b_0, a_2(x_1 + i y_1), -(a_0 b_0 + a_1 x_1) - i a_1 y_1)$, $r_2 = (r_0 \times r_1)^*$, so $\langle r_p, r_q\rangle = 0$ identically and $\det(U) = \|r_0\|^2 \|r_1\|^2 > 0$), exact integer multivariate polynomial arithmetic in `verify_deform_strata_r9.py [3/7]` proves:
1. **Type-Q Reality:** For **all `6`** permutations $\pi \in S_3$,
   $$\operatorname{Im}\!\left(\frac{Q_\pi(U)}{\det U}\right) = -4\, J(U) \qquad \forall\, U \in U(3),$$
   where $J(U) = \operatorname{Im}(u_{00} u_{11} u_{01}^* u_{10}^*)$ is the Jarlskog invariant. Hence $Q_\pi(U) = 0 \implies J(U) = 0$ (real up to diagonal phases!).
2. **Type-P Reality & Exact Rational `2D` Parameterization:** $\operatorname{Im}(P_{22} (u_{01}u_{10})^*) = J(U)$ identically, so $P_{rc}(U) = 0 \implies J(U) = 0$. On the real $P_{22} = 0$ slice with $M_{00}=a, M_{01}=b$, exact polynomial simplification gives $M_{10} = \frac{a(1-a-b)}{a+b-4ab}$.
3. **Type-Z Reality:** $Z_{rc}(U) = 0 \implies J(U) = 0$ directly.
4. **Complete Complex ($J \neq 0$) Classification:** Only Type-H equations ($|u_{rc}|^2 = 1/2$) admit complex ($J \neq 0$) solutions, and at most one `1/2` can appear in any row or column without forcing a `0` entry ($Z \implies J = 0$). Modulo $G_{\mathrm{sym}}$, there are **EXACTLY THREE** genuinely complex ($J \neq 0$) non-degenerate extra-incidence strata — and **ZERO `0D` complex strata**:
   - **`C1` (`dim_ℂ = 3`):** `{H00}` (`nr=15, orth=17, copl=22, nl=61`),
   - **`C2` (`dim_ℂ = 2`):** `{H00, H11}` (`nr=15, orth=19, copl=26, nl=53`),
   - **`C3` (`dim_ℂ = 1`):** `{H00, H11, H22}` (`nr=15, orth=21, copl=30, nl=45`; exact circulant $M = \operatorname{circ}(\frac{1}{2}, t, \frac{1}{2}-t)$ for $t \in (\frac{1-\sqrt{8\sqrt{2}-11}}{4}, \frac{1+\sqrt{8\sqrt{2}-11}}{4})$).
5. **Exact `1D` Collapse Identity:** On $Z_{00} = H_{10} = H_{20} = 0$, orthogonality of columns forces $P_{01} = P_{02} = Q_{012} = Q_{021} = 0$ identically (`verify_deform_strata_r9.py [3/7]`), collapsing the apparent `10` numerical `1D` curves in $SO(3)$ to **exactly `9` genuine `1D` strata**.

---

## 4. Complete `20`-Stratum Catalog & `8` Exact Zero-Float `W = ∅` Farkas Certificates

Modulo $G_{\mathrm{sym}}$, $\mathcal{F}(U)$ (`nb = 5`) has **`20` non-degenerate extra-incidence strata** (`results/stratum_catalog_r9.json`):
- **`3` genuinely complex ($J \neq 0$):** `C1` (`H00`), `C2` (`H00+H11`), `C3` (`H00+H11+H22`).
- **`4` real `2D` hypersurfaces in $SO(3)$:** `H00` (`nl=61`), `Q012` (`nl=61`), `P00` (`nl=59`), `Z00` (`nr=13, nl=39`).
- **`9` real `1D` curves in $SO(3)$:** `H00+H11` (`nl=53`), `Q012+Q120` (`nl=53`), `H00+P00` (`nl=51`), `H00+P01` (`nl=51`), `H00+P10` (`nl=51`), `P00+Q012` (`nl=51`), `P00+P11` (`nl=49`), `Z00+H11+Q102` (`nr=13, nl=31`), `Z00+H10+H20+P01+P02+Q012+Q021` (`nr=13, nl=29`).
- **`4` real `0D` isolated maximal-incidence points in $SO(3)$** (exhaustively checked across all `120` `(1D-curve + 3rd equation)` triples `[numerical]` and verified algebraically in `verify_deform_strata_r9.py [4/7]` `[exact]`):
  1. **`0D-1` (`U_ico`):** `P00+P11+P22+Q012` (`nr=15, orth=15, copl=70, nl=31`), $U_{\mathrm{ico}} = \frac{1}{2}\operatorname{circ}(1, -\varphi^{-1}, \varphi) \in \mathbb{Q}(\sqrt{5})$ (icosahedral compound of five cubes!).
  2. **`0D-2` (`H3_real`):** `H00+H11+H22` (`nr=15, orth=21, copl=30, nl=45`), real endpoint of `C3`, exact quartic minimal polynomial $16t^4 - 16t^3 + 28t^2 - 12t + 1 = 0$.
  3. **`0D-3` (`H00_P01_P10`):** `H00+P01+P10` (`nr=15, orth=17, copl=54, nl=41`), exact $M = \frac{1}{4}\begin{psmallmatrix}2&\sqrt{2}&2-\sqrt{2}\\\sqrt{2}&3-2\sqrt{2}&1+\sqrt{2}\\2-\sqrt{2}&1+\sqrt{2}&1\end{psmallmatrix}$ over $\mathbb{Q}(\sqrt{2})$.
  4. **`0D-4` (`H00_H11_P01`):** `H00+H11+P01` (`nr=15, orth=19, copl=42, nl=43`), exact cubic minimal polynomial $16a^3 - 16a^2 + 8a - 1 = 0$ ($M_{10} \approx 0.176101$).

### 4.1 Exact Zero-Float `W = ∅` Farkas Dual Certificates (`[exact]`, `7,487 B` total)
Replayed with zero floats in `verify_deform_strata_r9.py [5/7]` (every $H_w$ Hermitian over $\mathbb{Q}(i\sqrt{q})$ with denominator `H_den`, exact $2\times 2$ Sylvester PD on $B_r^\dagger H_w B_r \succ 0$ for all $r \in R(w)$, and exact $3\times 3$ Sylvester PD on $-\sum_{w \in S} H_w \succ 0$):

| Certificate (`certs/cert_w_empty_*.json.gz`) | Stratum | Exact Field | Active Eqs | `J ≠ 0` | `nr / orth / copl / nl` | `|S|` words | `H_den` | Bytes |
|---|---|---|---|---:|---|---:|---:|---:|
| `0d_u_ico` | `0D-1 (U_ico)` | `ℚ(√5)` | `P00, P11, P22, Q012` | No | `15 / 15 / 70 / 31` | `36` | `128` | `790` |
| `c3_mid` | `C3 (3-Half)` | `ℚ(√2, i√7)` | `H00, H11, H22` | **Yes** | `15 / 21 / 30 / 45` | `48` | `2048` | `1240` |
| `c2_pt` | `C2 (2-Half)` | `ℚ(√2, i√161)` | `H00, H11` | **Yes** | `15 / 19 / 26 / 53` | `48` | `4096` | `1133` |
| `c1_pt` | `C1 (1-Half)` | `ℚ(√2, i)` | `H00` | **Yes** | `15 / 17 / 22 / 61` | `48` | `1024` | `1027` |
| `r2d_z00` | `Real 2D Z00` | `ℚ` | `Z00` | No | `13 / 17 / 32 / 39` | `36` | `128` | `828` |
| `r2d_h00` | `Real 2D H00` | `ℚ(√2)` | `H00` | No | `15 / 17 / 22 / 61` | `48` | `1024` | `901` |
| `r2d_p00` | `Real 2D P00` | `ℚ` | `P00` | No | `15 / 15 / 34 / 59` | `48` | `128` | `862` |
| `r2d_q012` | `Real 2D Q012` | `ℚ(√290)` | `Q012` | No | `15 / 15 / 22 / 61` | `36` | `64` | `706` |

### 4.2 Dense Stratum Screening & Interior Viable Probes (`[negative search]` + `[numerical]`)
From `results/stratum_catalog_r9.json`:
- **Dense extra-incidence sweep (`seed = 42`):** **`345/345` points returned `W = ∅` (`0` viable, `0` alarms)**: `C1_H00` (`60`), `C2_H00_H11` (`50`), `C3_H00_H11_H22` (`35`), `R2D_Z00` (`40`), `R2D_H00` (`40`), `R2D_P00` (`40`), `R2D_Q012` (`40`), `R1D_all9` (`36`), `R0D_all4` (`4`). Extra incidences on $\mathcal{F}(U)$ systematically reduce the special-line budget (`69 → 29..61`) and destroy $W$-feasibility everywhere tested.
- **Interior viable islands (`nl = 69`, `0` extra equations):**
  - **`Cabello-5` ($U = F$):** `I_3/3 ∈ W`, `W_max_dev_F = 0.063757`, exact `at_I: best_lb = 9.0, lp = 9.0`, `4/4` extreme non-maximal states give `best_lb = 9.0` (`lp = 57.0..67.0`, `0` alarms).
  - **`Real-5` ($U = H_0$):** `I_3/3 ∈ W`, `W_max_dev_F = 0.004114`, exact `at_I: best_lb = 10.5, lp = 10.5, milp = 11`, extreme non-maximal states give `best_lb = 18.81 / 26.111111` (`lp = 31.0 / 33.454545`, strictly harder away from $I_3/3$, `0` alarms).
  - **`Cab_real` (new exact real interior point in $\mathbb{Q}(\sqrt{3})$, CKM $(\frac{\pi}{4}, \arcsin\frac{1}{\sqrt{3}}, \frac{\pi}{4}, 0)$):** Verified exact in `verify_deform_strata_r9.py [1/7]`; `I_3/3 ∈ W`, `W_max_dev_F = 0.000000` ($W = \{I_3/3\}$ rigid), exact `at_I: best_lb = 14.0, lp = 14.0` (`0` alarms).
  - **Complex sliver (`cab_delta_0p0982`, CKM $\delta = 0.0982$):** `I_3/3 ∉ W`, `W_feas = True` (`W_max_dev_F = 0.001967`, `eig = [0.331727, 0.334136, 0.334136]`), `best_lb = 9.0` (`lp = 55.5`, `0` alarms) — an explicit `dead_at_I_live_W` point in the $\mathcal{F}(U)$ interior!

---

## 5. Bonus #3: Exact Factorization of `Peres-33 P7(z)` & Unique `z*` Orbit (`[exact]` + `[numerical]`)

Round 8 `Thm P1` proved `Peres-33 p7` is infinitesimally coplanarity-rigid in $\mathbb{R}^3$ (`nontriv = 0`) and has a unique `1D` complex deformation circle `P7(z)` ($|z| = 1$), while Round 8 `Thm P2` proved `76` baseline coplanar triples and `30` baseline orthogonal pairs identically for all $z \in U(1)$ (sampling only `12` multiples of $\pi/12$).

In `verify_deform_strata_r9.py [6/7]`, we factor **all `C(21,3) = 1,330` determinants** and **all `C(21,2) = 210` pairwise overlaps** over $\mathbb{Q}(\sqrt{2})[z]$ using exact palindromic `gcd(p(z), z^d p(1/z))`:
- **Exact Uniqueness Theorem (`[exact]`):** Across all `1,254` non-identically-zero determinants and `180` non-identically-orthogonal pairs, the **ONLY** nontrivial self-reciprocal unit-circle factors are $z^2 \mp \frac{\sqrt{2}}{2} z + 1$ (`72` triples and `24` pairs total). Hence the **4-point orbit**
  $$z_* = \frac{\pm\sqrt{2} \pm i\sqrt{14}}{4} \in \mathbb{Q}(\sqrt{2}, i\sqrt{7}) \qquad \big(\arg z_* = \pm 0.384973\pi,\; \pm 0.615027\pi\big)$$
  is the **UNIQUE extra-incidence orbit on the entire `P7(z)` circle**!
- **Exact Incidence Jump at $z_*$ (`[exact]` over $\mathbb{Q}(\sqrt{2}, i\sqrt{7})$):** At $z_* = (\sqrt{2}+i\sqrt{14})/4$, orthogonal pairs jump `30 → 42` (`+12`) and coplanar triples jump `76 → 112` (`+36`).
- **Effect on $W$ and General-POVM Cover (`[numerical]`, `results/stratum_catalog_r9.json`):**

| `P7(z)` point | `arg(z)/π` | `nr / orth / copl / nl` | `I_3/3 ∈ W` | `W_max_dev_F` | Exact general-POVM `LP*` |
|---|---:|---|---:|---:|---|
| `z = 1` (`Peres-33`) | `0.000000` | `21 / 30 / 76 / 85` | Yes | `0.116011` | `7.0` *(R8 exact `7×7 = 49`)* |
| `z = e^{iπ/6}` | `0.166667` | `21 / 30 / 76 / 85` | Yes | `0.098519` | — |
| `z = e^{iπ/4}` | `0.250000` | `21 / 30 / 76 / 85` | Yes | `0.115358` | — |
| `z = e^{iπ/3}` | `0.333333` | `21 / 30 / 76 / 85` | Yes | `0.021004` | — |
| **`z* = (√2+i√14)/4`** | **`0.384973`** | **`21 / 42 / 112 / 49`** | **Yes** | **`0.000000`** | **`best_lb = 11.5, lp = 11.5`** (`excluded_vs_T6`, `0` alarms) |
| `z = i` (`P7(i)`) | `0.500000` | `21 / 30 / 76 / 85` | Yes | `0.105056` | `7.0` *(R8 exact `7×7 = 49`)* |

Just as on $\mathcal{F}(U)$, extra Alice-ray incidences at `P7(z*)` collapse special lines (`85 → 49`), pinch $W$ down to the singleton $\{I_3/3\}$, and strictly **worsen** the optimal general-POVM cover (`LP* = 7.0 → 11.5`, i.e., `7 × 12 = 84` vs `7 × 7 = 49`).

---

## 6. Deliverables & Verification Manifest

- `verify_deform_strata_r9.py` — standalone stock `/usr/bin/python3 -B` (3.9.6, stdlib-only, zero floats in proof steps, `7/7` exact blocks + `30/30` hostile negative controls).
- `certs/cert_w_empty_{0d_u_ico,c1_pt,c2_pt,c3_mid,r2d_h00,r2d_p00,r2d_q012,r2d_z00}.json.gz` — `8` exact zero-float `W = ∅` Farkas dual certificates (`7,487 B` total).
- `results/stratum_catalog_r9.json` — archived complete `20`-stratum catalog, `345`-point dense screening log, `4` interior probes, and `P7(z)` circle sweep.
- `results/deform_summary_r9.json` — deterministic exact summary replayed & byte-checked by `verify_deform_strata_r9.py`.
- `verify_all.sh` & `SHA256SUMS` — self-contained audit script & cryptographic manifest.
