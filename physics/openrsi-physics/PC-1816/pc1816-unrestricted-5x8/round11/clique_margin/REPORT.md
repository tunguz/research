# Round 11 — Line 1: Clique-Margin Descent on Two-Qutrit `m = 5` Games

**Claim-label convention:** Every result below carries an explicit epistemic tag: **`[exact]`** (computer-verified algebraic proof in `Z[sqrt(-3)]` / `Z` / `Q` with zero floats), **`[numerical]`** (double-precision optimization / conic projection / sampling logs), **`[negative search]`** (unsuccessful finite-budget search; not a nonexistence proof), or **`[literature]`** (external benchmark).

---

## Executive Summary

Following the Round 10 verdict that continuous pattern-free search fails its unaided rediscovery gate (`0/144` on `5x9`, `0/160` on `7x7`, `0/120` on `4x12`), Round 11 Line 1 replaces Bob-side pattern-free parametrization with **Alice+state-only clique-margin descent**: optimizing directly over Alice's `m = 5` bases `A = (B_0, ..., B_4)` and Bob's reduced state `G = Tr_A(|psi><psi|) in W_C(A)` while minimizing the exact continuous `k`-clique incompatibility margin `Phi_k(A, G)`.

| Component | Claim label | Key Result |
|---|---|---|
| Exact Moreau conic duality (`mu = dist_F`) & `Phi_k = 0 <=> omega(bar J) <= k - 1` | **`[exact]`** | Proved in §1; 3 controls certified with zero floats in [exact_clique_controls_r11.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/certs/exact_clique_controls_r11.json.gz) |
| Control 1: `Cabello 5x9` at `G = I_3/3` (`Z[sqrt(-3)]`) | **`[exact]`** | `omega(bar J) = 9`, `36/36` exact duals (`min mu^2_lb = 1/1971`, `Phi_9 > 0`), `9` exact Bob ONBs (`243/243`, `Phi_10 = 0`) |
| Control 2: `Real 5x11` at `G = I_3/3` (`Z`) | **`[exact]`** | `omega(bar J) = 10`, `45/45` exact duals (`min mu^2_lb = 2/23875`, `Phi_10 > 0`), exact `O(3,Z)` fractional `10`-clique cover (`48` auts, `322` rank-1 `Z^3` `K_2` POVMs, `Phi_11 = 0`) |
| Control 3: `E57 [0,10,11,16,21]` at `G = I_3/3` (`Z[sqrt(-3)]`) | **`[exact]`** | `omega(bar J) = 15`, `105/105` exact duals (`min mu^2_lb = 8/311913`, `Phi_15 > 0`), `15` exact `Z[sqrt(-3)]` rank-1 Bob POVMs (`9` ONBs + `6` special-line/`e_0^perp` POVMs, `243/243`, `Phi_16 = 0`) |
| Stage 1: Viable `m = 5` pool (`344` starts across `6` families) | **`[numerical]`** | **`211/344` genuinely viable** (`nu < 1e-9`); complex `omega in [39, 59]`, real `SO(3)` free-`G` `omega in [21, 27]` (`0/60` viable for `SO(3)` at `I_3/3`) |
| **Stage 2: Mandatory `k = 10` Rediscovery Gate (`124` unaided runs)** | **`[negative search]`** | **GATE FAILED: `0/124` hits (`omega <= 9`)**; `min omega = 22`, best `Phi_10 = 0.0607475046` (`rand_SO3_freeG`), complex best `Phi_10 = 0.0887872114` |
| Diagnostic: Cabello local `Phi_10` basin (`eps in [0.002, 0.05]`, `20` runs) | **`[numerical]`** / **`[negative search]`** | **`0/20` hits (`omega <= 9`)** despite analytical gradient cutting `Phi_10` by **`7.7x`–`41.4x`** (`0.04764 -> 0.00115`, min `3.94e-5`); `eps = 0.002` already jumps `omega: 9 -> >= 20` |
| **Stage 3: `k = 9` (`5x8` target, `72` descent runs)** | **`[negative search]`** | **`0/72` hits (`omega <= 8`)**, **0 `< 45` games found**; `min omega = 23`, best `Phi_9 = 0.0677018268` (`from_stage2`, real free-`G`, `d_F(G, I_3/3) = 0.03362`) |

**Verdict:** Even after eliminating all Bob POVM variables via exact conic projection, **continuous clique-margin descent FAILS the mandatory `k = 10` unaided rediscovery gate (`0/124`)** and does not reach `omega <= 8` on `5x8` (`0/72`). The failure mechanism is completely diagnosed (§5): breaking Cabello's `18` algebraic coplanarities by even `eps = 0.002` causes a discontinuous combinatorial explosion (`omega: 9 -> >= 20`, `C(20, 10) = 1.85e5` to `C(45, 10) = 3.19e9` competing `10`-cliques), and `Phi_9` is non-monotone in `omega` (`Phi_9(generic SO(3), omega=24) = 0.0677 < Phi_9(Cabello, omega=9) = 0.0782`). Continuous black-box descent over `(A, G)` cannot bridge this codimension-18 algebraic barrier; future `< 45` work should remain algebraic / combinatorial.

---

## 1. Exact Mathematical Formulation (`[exact]`)

Let `A = (B_0, ..., B_4)` be `m = 5` orthonormal bases of `C^3`, with `B_x = (|v_{x,0}>, |v_{x,1}>, |v_{x,2}>)`, and let `G in H_+^3` (`G >= 0`, `Tr(G) = 1`, invertible) be Bob's reduced state `G = Tr_A(|psi><psi|)` (for `|psi> = (I x sqrt(3G)) |Phi_3>`, with `G = I_3/3` corresponding to the maximally entangled state `|Phi_3>`).

### 1.1 Viability Cone `K(w)` and Pair-Compatibility Cone `K_2(w, w')`

For an Alice word `w = (w_0, ..., w_4) in {0, 1, 2}^5`, a Bob POVM `{F_b}` excludes `w` on state `G` iff every `F_b` is supported on `v_{x, w_x}^perp` for at least one `x in {0, ..., 4}`, while summing to `I_3` on `supp(G)`. Equivalently (via the `G^{1/2}` congruence `M_b = G^{1/2} F_b G^{1/2}`), word `w` is excludable on `G` iff `G in K(w)`, where the **single-word convex cone** is:
$$K(w) := \sum_{x=0}^{4} \mathrm{PSD}\!\left(v_{x, w_x}^{\perp}\right) \subset \mathcal{H}_+^3,$$
and the **viability set** is `W_C(A) := {G in H_+^3 : Tr(G) = 1, G in K(w) for all w in {0,1,2}^5}`.

Similarly, a single Bob POVM `{F_b}` jointly excludes BOTH words `w` and `w'` iff every `F_b` is supported on `v_{x, w_x}^perp cap v_{y, w'_y}^perp` for some `(x, y) in {0, ..., 4}^2`. Thus `(w, w')` is an edge of the **pair-compatibility graph `J(A, G)`** iff `G in K_2(w, w')`, where the **pair convex cone** is:
$$K_2(w, w') := \sum_{\substack{0 \le x, y \le 4 \\ v_{x, w_x} \parallel v_{y, w'_y}}} \mathrm{PSD}\!\left(v_{x, w_x}^{\perp}\right) + \sum_{\substack{0 \le x, y \le 4 \\ v_{x, w_x} \nparallel v_{y, w'_y}}} \mathbb{R}_{\ge 0}\,\bigl|\ell_{x,y}\bigr\rangle\bigl\langle\ell_{x,y}\bigr|, \qquad \ell_{x,y} := \left(v_{x, w_x} \times v_{y, w'_y}\right)^*.$$
Here `<v_{x, w_x}, ell_{x,y}> = <v_{y, w'_y}, ell_{x,y}> = 0`, so `C * ell_{x,y} = v_{x, w_x}^perp cap v_{y, w'_y}^perp` whenever `v_{x, w_x} \nparallel v_{y, w'_y}`. Both `K(w)` and `K_2(w, w')` are closed pointed convex cones in the `9`-dimensional real Hilbert space `(H^3, <X, Y> = Tr(X Y))`.

### 1.2 Theorem 1 — Exact Moreau Conic Duality for the Pair-Incompatibility Margin (`[exact]`)

Define the dual cone `K_2(w, w')^* := {H in H^3 : Tr(H X) >= 0 for all X in K_2(w, w')}`, which holds iff `H|_{r^perp} >= 0` on every shared plane `r^perp` and `<ell_{x,y}, H ell_{x,y}> >= 0` on every cross-line `ell_{x,y}`. Define the **pair-incompatibility margin**:
$$\mu(w, w'; A, G) := \max_{\substack{H = H^\dagger,\ \|H\|_F \le 1 \\ H \in K_2(w, w')^*}} \bigl(-\mathrm{Tr}(H G)\bigr).$$

**Theorem 1 (`[exact]`):** For every `(A, G)` and pair `(w, w')`,
$$\mu(w, w'; A, G) = \mathrm{dist}_F\bigl(G, K_2(w, w')\bigr) := \min_{X \in K_2(w, w')} \|G - X\|_F \ge 0.$$
Moreover, `mu(w, w'; A, G) = 0` iff `G in K_2(w, w')` (i.e., `(w, w') in E(J(A, G))`), and whenever `mu > 0`, the unique optimal dual maximizer is `H^* = (X^* - G) / \|X^* - G\|_F` where `X^* = Pi_{K_2(w, w')}(G)` is the unique Frobenius projection of `G` onto `K_2(w, w')`.

*Proof:* By Moreau's orthogonal decomposition for closed convex cones in the Euclidean space `(H^3, Tr(X Y))`, any `G in H^3` decomposes uniquely as `G = X^* - R^*` with `X^* = Pi_{K_2}(G) in K_2`, `R^* = X^* - G in K_2^*`, and `Tr(X^* R^*) = 0`.
- *Upper bound:* For any `H in K_2^*` with `\|H\|_F <= 1`, since `X^* in K_2` implies `Tr(H X^*) >= 0`, we have `-Tr(H G) = Tr(H (X^* - G)) - Tr(H X^*) <= Tr(H R^*) <= \|H\|_F \|R^*\|_F <= \|R^*\|_F = dist_F(G, K_2)`.
- *Attainment:* If `R^* = 0` (`G in K_2`), taking `H = 0` achieves `0 = dist_F(G, K_2)`. If `R^* != 0`, taking `H^* = R^* / \|R^*\|_F in K_2^*` has `\|H^*\|_F = 1` and `-Tr(H^* G) = -Tr(R^*(X^* - R^*))/\|R^*\|_F = \|R^*\|_F = dist_F(G, K_2)`. Since `K_2` is closed, `dist_F(G, K_2) = 0 <=> G in K_2`. `QED.`

The exact same Moreau duality applies to the single-word viability deficit `nu(w; A, G) := dist_F(G, K(w)) = max_{H in K(w)^*, \|H\|_F <= 1} (-Tr(H G))`, and by Danskin's envelope theorem, wherever `mu > 0`, `mu(w, w'; A, G)` is differentiable in `(A, G)` with exact analytical gradient obtained from the primal-dual pair `(X^*, H^*)`:
$$\nabla_G \mu = -H^*, \qquad \delta \mu = -\sum_{s} \mathrm{Tr}\!\left(H^*\, \delta X^*_s\right)$$
where each active generator component `X^*_s` contributes the exact first-order variation of `v_{x, w_x}^perp` or `|ell_{x,y}><ell_{x,y}|` (`cm_engine.c` verifies analytical vs central-FD gradients to relative error `5.07e-10` on `pair_mu` and `3.81e-6` on `viab`).

### 1.3 Theorem 2 — Exact Zero-Set Equivalence of the `k`-Clique Margin `Phi_k` (`[exact]`)

Define the **`k`-clique margin** on the `243`-word incompatibility graph `bar J(A, G)`:
$$\Phi_k(A, G) := \max_{\substack{S \subset \{0,1,2\}^5 \\ |S| = k}} \min_{\substack{u, v \in S \\ u \ne v}} \mu(u, v; A, G) \ge 0.$$

**Theorem 2 (`[exact]`):** For every viable `(A, G)` and integer `k >= 2`:
$$\Phi_k(A, G) = 0 \iff \omega\bigl(\bar J(A, G)\bigr) \le k - 1.$$
In particular:
- **`k = 10` (Cabello / `5x9` threshold):** `Phi_10(A, G) = 0 <=> omega(bar J(A, G)) <= 9` (necessary for any `5x9` game; exact for Cabello `5x9`).
- **`k = 9` (`5x8` target threshold):** `Phi_9(A, G) = 0 <=> omega(bar J(A, G)) <= 8` (strictly necessary for any `5x8` zero-error game!).
- **Dual lower bound certificate:** Exhibiting `k` distinct words `S` and exact dual matrices `H_{u,v} in K_2(u, v)^*` with `Tr(H_{u,v} G) < 0` for all `C(k, 2)` pairs `{u, v} subset S` certifies `mu(u, v; A, G) >= -Tr(H_{u,v} G)/\|H_{u,v}\|_F > 0`, hence `Phi_k(A, G) >= min_{u<v} (-Tr(H_{u,v} G)/\|H_{u,v}\|_F) > 0` and `omega(bar J) >= k`.
- **Primal upper bound certificate:** Exhibiting either `k` exact Bob POVMs covering all `243` words (so `chi(bar J) <= k`) OR an exact fractional clique cover of `J` of total weight `<= k` (so `chi_f(bar J) <= k`) proves `omega(bar J) <= chi_f(bar J) <= k`, hence every `(k+1)`-subset `S` contains an edge of `J` with `mu = 0`, proving `Phi_{k+1}(A, G) = 0`.

*Proof:* Since `\{0,1,2\}^5` is finite, `Phi_k(A, G) > 0` iff there exists a `k`-subset `S` such that `mu(u, v; A, G) > 0` for all distinct `u, v in S`. By Theorem 1, `mu(u, v; A, G) > 0 <=> (u, v) not in E(J) <=> (u, v) in E(bar J)`. Thus `Phi_k(A, G) > 0` iff `bar J(A, G)` contains a `k`-clique, i.e., `omega(bar J(A, G)) >= k`. Taking contrapositives gives `Phi_k(A, G) = 0 <=> omega(bar J(A, G)) <= k - 1`. `QED.`

---

## 2. Exact Zero-Float Verification of Three Clique-Margin Controls (`[exact]`)

All three exact controls at `G = I_3/3` are stored in [exact_clique_controls_r11.json.gz](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/certs/exact_clique_controls_r11.json.gz) (`32,697 B`, 100% self-contained with zero floats and zero opaque indices) and independently verified from scratch by [verify_clique_margin_r11.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/verify_clique_margin_r11.py) in `0.2 s` on stock `/usr/bin/python3 -B`:

| Control (`G = I_3/3`) | Ring | Exact `omega(bar J)` | Lower Bound (`Phi_omega > 0`) `[exact]` | Exact `min mu^2_lb` (`sqrt`) | Upper Bound (`Phi_{omega+1} = 0`) `[exact]` | Numerical `Phi_omega` `[numerical]` |
|---|---|---|---|---|---|---|
| **Cabello `5x9`** | `Z[sqrt(-3)]` | **`9`** | `36/36` exact duals `H in K_2^*`, `Tr(H) < 0` | `1/1971` (`~0.022525`) | `9` exact Bob ONBs covering `243/243` words | `0.078185` (`Phi_10 = 0`) |
| **Real `5x11`** | `Z` | **`10`** | `45/45` exact duals `H in K_2^*`, `Tr(H) < 0` | `2/23875` (`~0.009153`) | Exact `O(3,Z)` fractional `10`-clique cover of `J` (`48` auts, `322` rank-1 `Z^3` `K_2` POVMs, `4` orbit reps, wt `10/1`) | `0.010158` (`Phi_11 = 0`) |
| **E57 `[0,10,11,16,21]`** | `Z[sqrt(-3)]` | **`15`** | `105/105` exact duals `H in K_2^*`, `Tr(H) < 0` | `8/311913` (`~0.005064`) | `15` exact `Z[sqrt(-3)]` rank-1 Bob POVMs (`9` ONBs + `6` special-line/`e_0^perp` POVMs) covering `243/243` words | `0.057897` (`Phi_16 = 0`) |

**Notable exact byproduct on `E57 [0, 10, 11, 16, 21]` (`[exact]`):** The `9` Cabello Bob ONBs cover `231/243` words of `E57 [0,10,11,16,21]`, leaving `12` residual words all sharing `e_0` (`w_0 = 0`). Exact `5`-equation rational simplex plus exact `LDL^T` rank-1 decomposition of the residual `2x2` PSD block on `e_0^perp` reveals a **unique perfect `6`-matching** of those `12` residual words into `6` exact `Z[sqrt(-3)]` rank-1 POVMs (`9 + 6 = 15` Bob POVMs total), certifying both `Phi_16 = 0` and a tight exact `5x15` two-qutrit zero-error game (`min_POVM = omega(bar J) = 15`).

---

## 3. Stage 1 — Sampling Diverse Viable `m = 5` Configurations (`[numerical]`)

Using [cm_engine.c](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/cm_engine.c) (exact 9D conic Frobenius projection with cyclic Gauss-Seidel warm-start + Nesterov-accelerated FISTA + certified dual lower bounds `nu_lb`, `mu_lb`, bitset Tomita max-clique `omega(bar J)`, and binary-search `Phi_k`), we drove `344` diverse non-Cabello starts (`6` families: Haar random `U(3)^5` and `SO(3)^5` at both `G = I_3/3` and free `G in W_C`, plus `eps = 0.25` complex perturbations of `Real-5` and `E57 [0,10,11,16,21]`) onto the exact viability manifold `W_C(A)` (`max_{w in 243} nu(w; A, G) < 1e-9`). Full log: [stage1_viable_pool_r11.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/results/stage1_viable_pool_r11.json) (reconciled in [summary_r11.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/results/summary_r11.json)).

| Stage 1 Family | State `G` | Attempted | Viable (`nu < 1e-9`) | `omega(bar J)` range | `min Phi_10` | `min Phi_9` | `max d_F(G, I_3/3)` |
|---|---|---:|---:|:---:|---:|---:|---:|
| `rand_U3_I3` | Fixed `I_3/3` | `80` | **`73`** (`91.3%`) | `[40, 59]` | `0.0816524159` | `0.0913690941` | `0.00000000` |
| `rand_SO3_I3` | Fixed `I_3/3` | `60` | **`0`** (`0.0%`) | `—` | `—` | `—` | `—` |
| `rand_U3_freeG` | Free `G in W_C` | `80` | **`63`** (`78.8%`) | `[40, 58]` | `0.0967230993` | `0.105903674` | `0.0591413561` |
| `rand_SO3_freeG` | Free `G in W_C` | `60` | **`18`** (`30.0%`) | **`[21, 27]`** | **`0.0589812231`** | **`0.0738643547`** | `0.0362939757` |
| `pert_Real5_I3` | Fixed `I_3/3` | `32` | **`26`** (`81.3%`) | `[39, 59]` | `0.0968330695` | `0.0990417961` | `0.00000000` |
| `pert_E57_I3` | Fixed `I_3/3` | `32` | **`31`** (`96.9%`) | `[39, 54]` | `0.0934480892` | `0.0961542860` | `0.00000000` |
| **Total** | **Both** | **`344`** | **`211`** (`61.3%`) | **`[21, 59]`** | **`0.0589812231`** | **`0.0738643547`** | **`0.0591413561`** |

**Key Stage 1 observations (`[numerical]`):**
1. **Complex viability is generic, real `I_3/3` viability is not:** `73/80` random complex `U(3)^5` starts quickly land on `I_3/3 in W_C(A)`, whereas `0/60` random real `SO(3)^5` starts achieve `I_3/3 in W_C(A)`! Freeing `G` unlocks `18/60` strictly non-maximally-entangled real `SO(3)^5` viable points (`max d_F(G, I_3/3) = 0.03629`).
2. **Real viable points have half the clique number of complex generic ones:** Complex generic viable points (`rand_U3_I3`, `rand_U3_freeG`, `pert_Real5_I3`, `pert_E57_I3`) all sit in `omega(bar J) in [39, 59]` (`Phi_10 >= 0.0817`), whereas real `SO(3)^5` free-`G` viable points sit much lower at `omega in [21, 27]` (`Phi_10 >= 0.0590`, `Phi_9 >= 0.0739`) — already **lower in `Phi_9`** than Cabello `5x9` (`Phi_9 = 0.0782`, `omega = 9`)!

---

## 4. Stage 2 (Mandatory `k = 10` Gate) and Stage 3 (`k = 9`, `5x8` Target) (`[negative search]`)

### 4.1 Descent Solvers Implemented (`cm_engine.c`)

We tested two distinct viability-preserving continuous descent modes on `(A, G)` (exact `U(3)^5` / `SO(3)^5` polar retraction + simplex/PSD `G` parametrization + augmented viability barrier `lambda_viab * sum_w nu(w; A, G)^2` maintaining `end_nu < 3e-5` on all runs, `0.0` on `>95%` of runs):
- **Mode 0 (Active-Set `Phi_k` Cutting-Plane L-BFGS):** At each outer round, computes the full `243 x 243` pair-margin matrix `M_lb`, finds exact `Phi_k` and a diverse active set of worst `k`-cliques / bottleneck edges `(u, v)` attaining `mu(u, v) ~ Phi_k`, and minimizes the smooth softmax cutting-plane envelope `log-sum-exp(beta * mu(u, v))` over the active bottlenecks using analytical Danskin/Envelope gradients with L-BFGS.
- **Mode 1 (Motzkin–Straus Spectral/QP Clique Descent + Active-Set `Phi_k` Polish):** First minimizes the smooth Motzkin–Straus weighted-clique objective `max_{x in Delta_{243}} x^T M x` (which correlates globally with `1 - 1/omega`) before switching to Mode 0 Active-Set `Phi_k` polish.

### 4.2 Stage 2 — Mandatory `k = 10` Unaided Rediscovery Gate (`124` Runs, NO Cabello Seed)

Full log: [stage2_k10_gate_r11.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/results/stage2_k10_gate_r11.json). Equal split: `62` Mode 0 runs + `62` Mode 1 runs across all `5` viable Stage-1 families.

| Stage 2 Family | Runs | `hits (omega <= 9)` | `min init omega` | `min end omega` | `best init Phi_10` | `best end Phi_10` | `best end Phi_9` | `max end nu` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `rand_U3_I3` | `40` | **`0`** | `42` | `42` | `0.0925217904` | `0.0888326603` | `0.0961741066` | `1.77e-6` |
| `rand_U3_freeG` | `32` | **`0`** | `41` | `42` | `0.107138765` | `0.0940838802` | `0.102915981` | `2.56e-5` |
| `rand_SO3_freeG` | `12` | **`0`** | `22` | **`22`** | `0.0619607447` | **`0.0607475046`** | `0.0732130430` | `0.0` |
| `pert_Real5_I3` | `20` | **`0`** | `46` | `48` | `0.101099541` | `0.0887872114` | `0.0942315698` | `0.0` |
| `pert_E57_I3` | `20` | **`0`** | `44` | `45` | `0.0970901534` | `0.0890878825` | `0.0963401959` | `0.0` |
| **Total (Gate)** | **`124`** | **`0 / 124`** | **`22`** | **`22`** | **`0.0619607447`** | **`0.0607475046`** | **`0.0732130430`** | **`2.56e-5`** |

Mode comparison: Mode 0 (`n=62`): `min end omega = 22`, `best end Phi_10 = 0.0607475046`, mean `Delta Phi_10 = -0.003583`. Mode 1 (`n=62`): `min end omega = 23`, `best end Phi_10 = 0.0616515738`, mean `Delta Phi_10 = -0.005679`. **Mandatory `k = 10` Rediscovery Gate verdict: FAIL (`0/124`).**

### 4.3 Stage 3 — `k = 9` (`5x8` Target) Clique-Margin Descent (`72` Runs)

Full log: [stage3_k9_5x8_r11.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/results/stage3_k9_5x8_r11.json). Run across `4` seed classes: `24` top Stage-2 endpoints (`from_stage2`, including real free-`G` and complex), `24` fresh viable `rand_U3_I3` starts, `12` perturbed Cabello-5 starts at fixed `G = I_3/3` (`eps in {0.02, 0.08, 0.20}`), and `12` perturbed Cabello-5 starts with free `G in W_C` (`eps in {0.02, 0.08, 0.20}`).

| Stage 3 Family | Runs | `hits (omega <= 8)` | `min init omega` | `min end omega` | `best init Phi_9` | `best end Phi_9` | `best end Phi_10` | `max end nu` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `from_stage2` | `24` | **`0`** | `22` | **`23`** | `0.0729413518` | **`0.0677018268`** | `0.0658460644` | `0.0` |
| `rand_U3_I3` | `24` | **`0`** | `43` | `42` | `0.0908408531` | `0.0842896202` | `0.0763454925` | `0.0` |
| `pert_Cabello_I3` (`eps = 0.02, 0.08, 0.20`) | `12` | **`0`** | `32` | `42` | `0.0824840142` | `0.0816647732` | `0.0171724719` | `0.0` |
| `pert_Cabello_freeG` (`eps = 0.02, 0.08, 0.20`) | `12` | **`0`** | `46` | `47` | `0.0897055137` | `0.0854795819` | `0.0344730866` | `0.0` |
| **Total (`5x8` target)** | **`72`** | **`0 / 72`** | **`22`** | **`23`** | **`0.0729413518`** | **`0.0677018268`** | **`0.0171724719`** | **`0.0`** |

The single lowest `Phi_9` point achieved anywhere (`run 2`, `from_stage2`, real `SO(3)^5` free-`G`, `d_F(G, I_3/3) = 0.03362`, `end_nu = 0.0`) reduced `Phi_9` from `0.078386 -> 0.067702`, while `omega(bar J)` *increased* from `22 -> 24`. Perturbing Cabello-5 at `eps = 0.02` immediately destroyed its `omega = 9` structure (`init_omega in [32, 37]`, `end_omega in [42, 55]` at `I_3/3`; `init_omega in [46, 54]` with free `G`). **Zero `< 45` games were found.**

---

## 5. Sharp Mechanistic Diagnosis: Why Clique-Margin Descent Fails

To distinguish optimizer weakness from genuine landscape geometry, we ran a controlled **Cabello-5 local `Phi_10` basin probe** ([cabello_local_basin_r11.json](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/results/cabello_local_basin_r11.json)): `20` trials (`4` per perturbation radius `eps in {0.002, 0.005, 0.010, 0.020, 0.050}` around Cabello-5, re-projected onto `W_C(A)` and descended with Mode 0 Active-Set `Phi_10` L-BFGS).

| Local Perturbation `eps` | Trials | `hits (omega <= 9)` | `min init omega` | `min end omega` | `avg init Phi_10` | `avg end Phi_10` | Reduction Factor | `min end Phi_10` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.0020` | `4` | **`0`** | `20` | `21` | `0.00253759` | `0.00032832` | **`7.7x`** | `9.8741e-5` |
| `0.0050` | `4` | **`0`** | `26` | `21` | `0.00580953` | `0.00070732` | **`8.2x`** | **`3.9432e-5`** |
| `0.0100` | `4` | **`0`** | `27` | `22` | `0.01195374` | `0.00095706` | **`12.5x`** | `8.0848e-5` |
| `0.0200` | `4` | **`0`** | `33` | `24` | `0.02522304` | `0.00085112` | **`29.6x`** | `2.2188e-4` |
| `0.0500` | `4` | **`0`** | `37` | `22` | `0.04763996` | `0.00115029` | **`41.4x`** | `1.1478e-4` |

This diagnostic pinpoints **three fundamental geometric obstructions** explaining why clique-margin descent fails:

1. **Discontinuous combinatorial explosion off the coplanar algebraic variety:** Cabello-5's `15` rays satisfy `18` exact triple coplanarities (`det(r_a, r_b, r_c) = 0`), collapsing the `105` generic special lines down to `69` (`18` coincident triple-intersections that create its `9` Bob ONBs). Perturbing Cabello-5 by even `eps = 0.002` breaks all `18` algebraic equations simultaneously, causing `omega(bar J)` to jump discontinuously from `9` to `>= 20` (`C(20, 10) = 184,756` competing `10`-cliques; at `eps = 0.05`, `omega >= 37` gives `C(37, 10) = 3.48e8` competing `10`-cliques).
2. **Accurate gradient inside the local cone, yet trapped by the `C(omega, k)` minimax wall:** Inside `eps <= 0.05`, the analytical Danskin/Envelope gradient is extraordinarily effective — crushing `Phi_10` by **`7.7x`–`41.4x`** (down to `3.94e-5`)! This rules out gradient/implementation error. Yet once `Phi_10 ~ 1e-4`, hundreds of thousands of competing `10`-cliques exchange active status on every step, preventing continuous L-BFGS from simultaneously restoring all `18` codimension-1 complex coplanarities (`0/20` hit `omega <= 9`). Far from Cabello-5 (`omega in [40, 59]`, `C(45, 10) = 3.19e9` competing `10`-cliques), the active minimax wall stalls descent at a massive plateau (`Phi_10 >= 0.0888` complex, `>= 0.0607` real free-`G`).
3. **Non-monotonicity of `Phi_9` with respect to `omega(bar J)`:** For `k = 9`, generic real free-`G` configurations with `omega = 24` have `Phi_9 = 0.0677` — **strictly smaller** than Cabello-5's `Phi_9 = 0.0782` at `omega = 9`! Minimizing `Phi_9` near Cabello-5 (`pert_Cabello_I3`, `pert_Cabello_freeG`) therefore actively pushes `(A, G)` *away* from low-`omega` algebraic structure (`omega: 32 -> 42..55`) toward flatter, higher-`omega` configurations.

**Engineering Conclusion (`[negative search]`):** Continuous clique-margin descent over `(A, G)` fails its `k = 10` validation gate (`0/124`) for deep geometric reasons (codimension-18 algebraic coplanarity + `C(omega, k)` minimax combinatorial explosion + non-monotonicity of `Phi_9`), not optimizer tuning. Continuous black-box optimization (both pattern-free in Round 10 and Alice+state clique-margin in Round 11) should now be closed out in favor of algebraic / symmetry-constrained / combinatorial-SAT methods.

---

## 6. Reproducibility & Independent Verification

Run sandboxed on stock macOS `/usr/bin/python3 -B` (Python 3.9.6, stdlib only, zero external packages, zero compiled binaries):

```bash
cd round11/clique_margin
bash verify_all.sh
```

[verify_all.sh](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/verify_all.sh) checks:
1. Clean tree (`0` `__pycache__`, `.pyc`, `.tmp`, Mach-O/ELF binaries).
2. `shasum -a 256 -c SHA256SUMS` across all deliverables.
3. Static AST hygiene on [verify_clique_margin_r11.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/verify_clique_margin_r11.py) (stdlib-only imports, `0` float literals, `0` `float()` calls, `0` `'and False'`, `0` unused top-level functions).
4. `3/3` guard checks (`-O`, `PYTHONOPTIMIZE=1`, and `--bogus` all rejected with nonzero exit).
5. Full execution of [verify_clique_margin_r11.py](file:///Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round11/clique_margin/verify_clique_margin_r11.py) (`< 1 s`): exact verification of all `3` controls (`36 + 45 + 105 = 186` exact duals, `9 + 15 = 24` exact `Z[sqrt(-3)]` POVMs covering `243/243` words each, `48` `O(3,Z)` auts + `322` exact rank-1 `Z^3` `K_2` POVMs + `4`-rep fractional `10`-clique cover for Real-5), exact `Decimal` reconciliation of all `5` JSON logs, and `32/32` non-vacuous built-in hostile negative controls.
