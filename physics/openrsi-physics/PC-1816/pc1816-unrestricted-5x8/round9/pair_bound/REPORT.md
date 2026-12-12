# Round 9 · Line 4 (`round9/pair_bound/`): Pair-of-Words and `k`-Tuple Word Bounds

## 1. Headline Verdict

- **Uniform / Born pair-of-words bound (`P_joint ≥ 1/n`) — FAILS CATASTROPHICALLY (`exact`):** Over two independent uniform / Born-random Alice words at `G = I₃/3`,
  - **Four Hesse MUBs** (`m = 4, n = 12`, target `< 1/11 ≈ 0.0909`): **`P_joint = 1,377 / 6,561 = 17 / 81 ≈ 0.209877`** (`1/P = 81/17 ≈ 4.7647`, **`2.31×`** above `1/11`).
  - **Cabello's 5 bases** (`m = 5, n = 9`, target `< 1/8 = 0.1250`): **`P_joint = 31,041 / 59,049 = 3,449 / 6,561 ≈ 0.525682`** (`1/P = 6,561/3,449 ≈ 1.9023`, **`4.21×`** above `1/8`).
  - **Real Analogue 5 bases** (`m = 5, n = 11`, target `< 1/8 = 0.1250`): **`P_joint = 45,777 / 59,049 = 15,259 / 19,683 ≈ 0.775238`** (`1/P ≈ 1.2899`, **`6.20×`** above `1/8`).
  - **Fourier `F7`** (`m = 7, n = 7`, `numerical`): `P_joint = 4,549,803 / 4,782,969 ≈ 0.951251` (`1/P ≈ 1.0512`).
  - **Peres-33 `p7`** (`m = 7, n = 7`, `numerical`): `P_joint = 4,742,217 / 4,782,969 ≈ 0.991480` (`1/P ≈ 1.0086`).
- **Uniform / Born `k`-tuple word bounds (`P_k ≥ 1/n^{k-1}`) — FAIL FOR EVERY `k ≥ 2` (`exact` asymptotics & `k = 3` lower bounds):**
  - If a single Bob POVM excludes `M` out of `N` words, then `P_k(unif) ≥ (M/N)^k` for all `k ≥ 2`, forcing **`lim_{k→∞} P_k(unif)^{-1/(k-1)} = N / M_max ≤ N / M`**.
  - On **Hesse-4**: every Titov 4-outcome POVM excludes `12 / 81` words (`exact`; `M_max = 12` numerically), capping **every** asymptotic uniform `k`-tuple bound at **`81/12 = 27/4 = 6.75 ≪ 11`**. For `k = 3`: **`P_triple ≥ 18,873 / 531,441 = 233 / 6,561 ≈ 0.035513`** (`exact`, matching the full `531,441`-triple numerical count identically; `1/√P_3 ≈ 5.3065 ≪ 11`, `4.30×` above `1/121`).
  - On **Cabello-5**: every Cabello Bob basis excludes `50 / 243` words (`exact`), capping asymptotic uniform `k`-tuple bounds at **`≤ 243/50 = 4.86 ≪ 8`**. For `k = 3`: **`P_triple ≥ 1,076,247 / 14,348,907 ≈ 0.075006`** (`exact` from the 9 Cabello bases alone, already `4.80×` above `1/64`; full exact-symmetry numerical count **`1,953,135 / 14,348,907 ≈ 0.136117`**, `1/√P_3 ≈ 2.7106 ≪ 8`, `8.71×` above `1/64`).
- **Optimal adversarial weighting `min_{q ∈ Δ} P_joint(A, G; q)` — EXACTLY REDUCES TO CLIQUE NUMBER `1 / α(J)` (`exact` theorem, Motzkin–Straus):**
  - Since `P_joint(A, G; q) = q^T A_J q = 1 - q^T A_{\bar J} q` on the reflexive joint-excludability graph `J(A, G)`, the Motzkin–Straus theorem (`literature` / `exact`) yields **`min_{q ∈ Δ} P_joint(A, G; q) = 1 / ω(\bar J) = 1 / α(J)`**.
  - Optimizing `q` over the simplex therefore adds **zero** power beyond pairwise-incompatible word cliques:
    - **Sharp** on **Hesse-4** (`exact`: `α(J) = ϑ(J) = χ_f(\bar J) = χ(\bar J) = n_POVM = 12`), **Cabello-5** (`exact`: `α(J) = ϑ(J) = χ_f(\bar J) = χ(\bar J) = n_POVM = 9`), and numerically on `F7` (`7`), `Peres-33 p7` (`7`), and all `7` viable `E57` `m = 5` orbits (`α = n_POVM ∈ {9, 12, 15, 19, 21, 23}`).
    - **Strictly loses** on **Real-5** (`exact`): **`α(J) = ϑ(J) = χ_f(\bar J) = 10 < 10.5 = f_cov < 11 = n_POVM`** — certified via an exact `10`-word independent set in `J` AND an exact `O(3, ℤ)`-invariant rational fractional `10`-clique cover of `J` (`4` clique orbits, denominator `D = 1`), proving that even the **entire pair-graph hierarchy** (`α ≤ ϑ ≤ χ_f`) falls strictly short of general-POVM cover `f_cov` and `n_POVM`.

---

## 2. Exact Mathematical Equivalence (`exact`)

Let Alice measure `m` rank-1 projective bases (or finite rank-1 POVMs) `S_0, ..., S_{m-1}` in `ℂ³`, and let `ρ` be any shared two-qutrit state (pure or mixed, including rank-deficient marginals) with `G = Tr_B(ρ) ⪰ 0`, `Tr(G) = 1`. A single finite complex Bob POVM `{E_b}` induces steered operators `F_b = Tr_B((I ⊗ E_b) ρ) ⪰ 0` with `∑_b F_b = G`. Spectrally refining each nonzero `F_b = ∑_r λ_r u_r u_r^†` (`λ_r > 0`) preserves all zero-error orthogonalities `a^† F_b a = 0 ⇔ a^† u_r = 0 ∀ r`.

Therefore, a single finite complex Bob POVM excludes **both** Alice words `w` and `w'` (with ray sets `R(w), R(w')`) **if and only if** every rank-1 component `u_r` annihilates some `a ∈ R(w)` AND some `a' ∈ R(w')`:
- If `a ∥ a'`, then `a ∈ R(w) ∩ R(w')` and `u_r ∈ a^⊥` contributes `PSD(a^⊥)`.
- If `a ∦ a'`, then `a^⊥ ∩ (a')^⊥` is the unique 1D special line spanned by `u = (a × a')^*`, contributing `ℝ_{≥0} u u^†`.

Hence `{w, w'}` is jointly excludable at `G` **iff**
$$G \in C(\{w, w'\}) = \operatorname{cone}\!\left(\{\mathrm{PSD}(a^\perp) : a \in R(w) \cap R(w')\} \cup \{\mathbb{R}_{\ge 0}\, u u^\dagger : u = (a \times a')^*,\; a \in R(w),\; a' \in R(w'),\; a \not\parallel a'\}\right).$$

Define the symmetric reflexive adjacency matrix `A_J` (`(A_J)_{w,w'} = 1` iff `G ∈ C({w, w'})`). If `n` Bob POVMs cover all words (`⋃_{y=1}^n C_y = W`, disjointified to `D_y ⊆ C_y`), then `⨆_y (D_y × D_y) ⊆ J`, so for every distribution `q ∈ Δ`,
$$P_{\mathrm{joint}}(A, G; q) = q^T A_J q \;\ge\; \sum_{y=1}^n q(D_y)^2 \;\ge\; \frac{1}{n}.$$
Writing `A_J = \mathbf{1}\mathbf{1}^T - A_{\bar J}` (where `\bar J` is the simple incompatibility graph with `0` diagonal) and applying the Motzkin–Straus theorem (`max_{q ∈ Δ} q^T A_{\bar J} q = 1 - 1/ω(\bar J)`) gives the exact identity:
$$\min_{q \in \Delta} P_{\mathrm{joint}}(A, G; q) \;=\; \frac{1}{\omega(\overline{J}(A, G))} \;=\; \frac{1}{\alpha(J(A, G))}.$$

---

## 3. Exact Two-Sided Pair-Graph Certificates (`exact`)

All three exact certificates are verified from scratch in stock `/usr/bin/python3 -B` (Python 3.9.6 stdlib only, zero floats in proof steps, `30/30` hostile negative controls) by [`verify_pair_bound_r9.py`](verify_pair_bound_r9.py):

| Config (`G = I₃/3`) | Field / Ring | `|W|` | `|Aut|` | Pair Orbits (`+` / `−`) | Exact `P_joint` (unif = Born) | `1 / P_joint` (Turán) | Caro–Wei (exact) | Hoffman `χ(\bar J)` LB *(num.)* | Exact `α = ϑ = χ_f` | True `f_cov` / `n_POVM` | Cert Size |
|---|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| **Hesse-4** (`E57 [0,10,12,14]`) | `ℤ[√−3]` / `ℚ(√−3)` | `81` | `108` | `51` (`17` / `34`) | **`17 / 81`** (`0.209877`) | `4.7647` | **`117 / 19`** (`6.1579`) | `9.1835` | **`12`** (`= χ = n`) | `12 / 12` | `1,252 B` |
| **Cabello-5** (`E57 [0,10,13,18,21]`) | `ℤ[√−3]` / `ℚ(√−3)` | `243` | `144` | `288` (`171` / `117`) | **`3,449 / 6,561`** (`0.525682`) | `1.9023` | **`29,541,227 / 11,676,925`** (`2.5299`) | `3.9602` | **`9`** (`= χ = n`) | `9 / 9` | `27,586 B` |
| **Real-5** (`real-analogue-game.json`) | `ℤ` / `ℚ` | `243` | `48` | `1,332` (`1,040` / `292`) | **`15,259 / 19,683`** (`0.775238`) | `1.2899` | `1.6619` *(exact frac)* | `2.7074` | **`10`** (`< 10.5 < 11`!) | `10.5 / 11` | `130,382 B` |

- **Exact primal witnesses (`J[w, w'] = 1`):** Positive integer weights `w_g > 0` on eligible special lines `u_g ∈ C({w, w'})` and exact PSD `2×2` integer matrices `Y_a ⪰ 0` on shared ray planes `a ∈ R(w) ∩ R(w')` summing identically to `D · I₃` (`D ∈ ℤ_{>0}`).
- **Exact dual witnesses (`J[w, w'] = 0`):** Exact integer Hermitian (`ℤ[√−3]^9`) or real symmetric (`ℤ^6`) matrices `H` with `Tr(H) < 0`, `u_g^† H u_g ≥ 0` on every eligible special line, and `H|_{a^⊥} ⪰ 0` on every shared ray plane.
- **Exact pair-graph degree histograms (`exact`):**
  - Hesse-4: `{12: 72, 57: 9}` (every one of the 72 generic words has inclusive degree `12`; the 9 special words have inclusive degree `57`).
  - Cabello-5: `{50: 72, 122: 36, 155: 36, 171: 72, 183: 9, 195: 18}`.
  - Real-5: `{50: 12, 54: 24, 195: 12, 203: 24, 207: 21, 211: 30, 212: 24, 216: 24, 217: 12, 218: 48, 221: 12}`.
- **Exact `k`-tuple bounds (`exact` lower bounds + `numerical` Monte Carlo `k = 2..6`):**
  - Hesse-4: `M_max ≥ 12` (`exact` via Titov-12; `M_max = 12` numerically) `⇒ lim_{k→∞} P_k(unif)^{-1/(k-1)} ≤ 27/4 = 6.75`. Triple bound from Titov-12 alone: `P_triple ≥ 18,873 / 531,441 = 233 / 6,561 ≈ 0.035513` (`exact`, equal to the full numerical count!). Monte Carlo `P_k^{-1/(k-1)}`: `k=2: 4.79, k=3: 5.42, k=4: 5.56, k=5: 6.69, k=6: 5.70`.
  - Cabello-5: `M_max ≥ 50` (`exact` via Cabello-9 ONBs) `⇒ lim_{k→∞} P_k(unif)^{-1/(k-1)} ≤ 243/50 = 4.86`. Triple bound from Cabello-9 alone: `P_triple ≥ 1,076,247 / 14,348,907 ≈ 0.075006` (`exact`; full numerical exact-symmetry count `1,953,135 / 14,348,907 ≈ 0.136117`). Monte Carlo `P_k^{-1/(k-1)}`: `k=2: 1.90, k=3: 2.75, k=4: 3.26, k=5: 3.67, k=6: 3.93`.
  - Real-5: Monte Carlo `P_k^{-1/(k-1)}`: `k=2: 1.28, k=3: 1.52, k=4: 1.82, k=5: 2.16, k=6: 2.49`.

---

## 4. Broader Benchmarks & Adversarial Probes (`numerical` / `negative search`)

From [`results/pair_bound_summary.json`](results/pair_bound_summary.json):

| Benchmark | `m` | `|W|` | Dead words | `P_joint` (unif) | `1 / P_joint` | `α(J)` (`1/min_q P`) | True `n_POVM` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Fourier `F7` (`I₃/3`)** | `7` | `2,187` | `0` | `0.951251` | `1.0512` | `7` *(sharp)* | `7` |
| **Peres-33 `p7` (`I₃/3`)** | `7` | `2,187` | `0` | `0.991480` | `1.0086` | `7` *(sharp)* | `7` |
| **All `7` viable `E57` `m=5` orbits (`219` cfgs)** | `5` | `243` | `0` | `0.522024 – 0.670037` | `1.49 – 1.92` | `9 – 23` *(all `= n`)* | `9 – 23` |
| **Unique viable `real2` `m=5` orbit (`1/2,928` orbs)** | `5` | `243` | `0` | `0.775238` | `1.2899` | `10` | `11` |
| **Cabello-5 at extreme non-max `G ∈ W`** | `5` | `243` | `0` | `0.424072` (`Born: 0.412424`) | `2.3581` (`2.4247`) | `45` | `≥ 45` |
| **`Cab(z)` (`θ = 175°`, `I₃/3`)** | `5` | `243` | `0` | `0.418077` | `2.3919` | `54` | `≥ 54` |
| **Perturbed Cabello-5 (`ε = 10⁻⁴..10⁻²`, `I₃/3`)** | `5` | `243` | `0` | `0.3820 – 0.4000` | `2.50 – 2.62` | `50 – 52` | `≥ 50` |
| **Perturbed Real-5 (`ε = 10⁻⁴..10⁻³`, `I₃/3`)** | `5` | `243` | `0` | `0.7373 – 0.7516` | `1.33 – 1.36` | `28 – 32` | `≥ 28` |
| **Haar complex `m = 4, 5` (`I₃/3`)** | `4, 5` | `81, 243` | `18, 20` | `0.2062, 0.5564` | `4.85, 1.80` | `20, 26` | `∞` (`I₃/3 ∉ W`) |
| **Haar real `m = 4, 5` (`I₃/3`)** | `4, 5` | `81, 243` | `14, 14` | `0.5275, 0.8105` | `1.90, 1.23` | `9, 12` | `∞` (`I₃/3 ∉ W`) |

**Takeaway:** Uniform/Born `k`-tuple averaging cannot approach `n = 8` (`m = 5`) or `n = 11` (`m = 4`) for **any** `k ≥ 2` because typical word pairs/tuples share rays or dense special-line cones. Conversely, worst-case distribution weighting `min_q P_joint = 1/α(J)` recovers **only** pairwise-incompatible word cliques (already used throughout Rounds 2–8) and is provably strictly weaker than `f_cov` and `n_POVM` on Real-5 (`10 < 10.5 < 11`). Global PC-1816 minimum remains **OPEN** (`5 × 9 = 45`).

---

## 5. Reproduction & Verification

Run sandboxed on stock `/usr/bin/python3 -B` (Python 3.9.6 stdlib only):
```bash
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round9/pair_bound && bash verify_all.sh
```
Checks `SHA256SUMS`, clean tree (zero `__pycache__`/`.pyc`/`.tmp`/`.so`/Mach-O), AST stdlib-only / zero-float / zero-unused-defs, `-O` and `PYTHONOPTIMIZE=1` rejection, all three exact certificates (`159,220 B` = `0.152 MiB`), JSON summary reconciliation, and `30/30` hostile negative controls (~`2.5 s`).
