# PC-3461 · Depth program, piece 1: the collar for K up to 0.034 (17 December 2026)

This folder is piece 1 of the four-part depth program. The goal was a computer-assisted proof that, for K ∈ [K_lo, ≈0.034], every order n ≥ 4 is a single graph over the extreme arc of the stable curve, inside a stated tube. The crux is control of the passage near the saddle-focus E₊ that holds uniformly in n, with explicit constants.

Rigor labels used below:
- **CERTIFIED**: every number enclosed by arb ball arithmetic (python-flint 0.9, outward rounding).
- **WRITTEN ARGUMENT**: a proof with explicit constants.
- **FLOATING POINT**: double precision, nothing enclosed.

## 1. Verdict and exact statement

**Verdict.**
- The full collar statement is **not proved at any K**.
- What is proved is the crux: a passage lemma near E₊ whose constants do not depend on the passage time, and hence not on the order. It is a WRITTEN ARGUMENT whose constants are CERTIFIED. It holds for **every K ∈ [10⁻⁶, 0.034]** (229 K-intervals, all checks pass).
- The lemma shows that in the deep part of every normal family the exit-section phase I_mid is strictly monotone in the depth. One bound serves all orders. It replaces the hand estimates of research/detached/general/effective_shadow.md (Chebyshev bound ≈10¹³, Gronwall factor e^{15000H}) in the deep regime.

  *(Reviewer correction, after [the radial-phase study](../../new-lines-2026-12-17/radial-phase/README.md), §4.2 and §7, finding 7: the lemma is stated for I_mid, the exit-section phase. That phase is a depth only along these normal families. Along rays from c(K) across the whole region it decreases on most rays (see the reviewer note under "The real phase I" in [the depth-experiments README](../../depth-experiments-2026-12-17/README.md)). To serve the radial chart, or the superlevel statement S(K) of the radial-phase study, the lemma must be restated for a mid-section phase.*

  *With the section at the half-time point, the mean angle of the two directions is stationary through the passage near E₊. The radial-phase study finds the slope in log depth inside an explicit band [1/λ, λ]·ω/(πγ), with 1/λ = ω/√(10m) ≥ 0.61. That band would take the place of the exit-chart hypothesis H1. Its derivation there is a leading-order argument, checked in floating point to three digits. The restated lemma has not been written or certified. The certified constants below are unaffected.)*
- Two further finite hypotheses would turn the lemma into the graph property for all orders n ≥ n₁(K):
  - (H1) a bound on the gradient of the exit chart;
  - (H2) an entrance check for the normal families.

  Both were verified in FLOATING POINT only, with margins of about 1.5 (H1) and 20–40 (H2). In floating point, n₁ is 11 at K = 10⁻⁴, 12 at 0.01, 14 at 0.02, 16 at 0.03 and 17 at 0.034.
- The orders 4 ≤ n < n₁(K) (hypothesis H3) are covered only by the floating-point evidence of Experiment 1. No certified statement is made about them.

### Theorem A (passage lemma; WRITTEN ARGUMENT with CERTIFIED constants)

**Coordinates.**
- Write X = (r, G, A, u, v) for the state of UNIFORM_SHOT.md (6). Let E₊ = (2γ, m, 0, 0, 0).
- Put X = E₊ + P c with c = (ℓ, x, ξ₁, ξ₂, w):
  - ℓ is the unstable coordinate. It equals the coordinate l·(X − E₊) of the depth-experiments README, with A-component 1.
  - x is the strong-stable coordinate.
  - ξ = S⁻¹(u, v) is the focus coordinate, with S = [[1, 0], [5γ/(2m), ω/m]].
  - w is the neutral coordinate.
- The columns of P are the exact eigenvectors given in `block_lemma.py` (`basis`).
- φ is the angle of S⁻¹Γ for the divided mode Γ = (u, v)/d₀ of UNIFORM_SHOT §3.
- On the exit face ℓ = −L, ϑ_req(x, ξ) is the angle, in the same frame, of the regular right-axis direction (1, h_R/32) at the cut r = −32, carried back along the trajectory by the mode equation. The exit-section phase is I_mid = (φ − ϑ_req)/π, lifted continuously.
- On a normal family, the integer level sets of I_mid coincide with those of the phase I of UNIFORM_SHOT (7) (proof in §3.4). So {I_mid = n + 1} is the order-n set.

**Block and cone.**
- Let K ∈ [10⁻⁶, 0.034].
- L = X_b = 10⁻³, Ξ = 5·10⁻³ and B = {|ℓ| ≤ L, |x| ≤ X_b, ‖ξ‖ ≤ Ξ, |w| ≤ W_b} ∩ {K(X) = K}, with W_b ≤ 3.8·10⁻⁴ given per interval in `cover_block.json`.
- The cone is C = {|δx| ≤ 2|δℓ|, ‖δξ‖ ≤ |δℓ|}.

**Statement.**
1. **Isolation.** Every point of B satisfies |w| ≤ w_max < W_b, so the faces |w| = W_b are never reached. On B the faces ℓ = ±L are strict exits and the faces |x| = X_b, ‖ξ‖ = Ξ are strict entrances. Trajectories therefore leave B only through ℓ = ±L.
2. **Passage estimate.** Take a trajectory segment X(t), t ∈ [t₀, T], lying in B with ℓ(T) = −L. Take any variation (δX, δφ) along a one-parameter family at fixed K. Suppose (δx, δξ)(t₀) lies in the cone C and |δφ(t₀)| ≤ q_φ|δℓ(t₀)|. Suppose also that the exit chart satisfies |∂_x ϑ_req| ≤ 20 and ‖∇_ξ ϑ_req‖ ≤ 33 on the exit face (hypothesis H1). Then the cone holds on all of [t₀, T], |δℓ(T)| ≥ e^{g_ℓ(T−t₀)}|δℓ(t₀)|, and

   sign(δℓ(t₀)) · π δI_mid ≥ Q |δℓ(T)| − E |δφ(t₀)| > 0,   and   π |δI_mid| ≤ Q⁺ |δℓ(T)| + E |δφ(t₀)|.

   δI_mid is the derivative of the exit-section phase along the family, with the exit time varying.
3. **Constants.** The following hold for every K in the range:
   - Q ≥ 752 and q_φ ≥ 255;
   - E = exp(∫|∂_φ e| dt) ≤ 3.44;
   - g_ℓ ≥ 0.319.

   At K = 0.02: Q ≥ 1334, Q⁺ ≤ 3761, q_φ ≥ 965, and the main term ω₋/(γL + ν_L) ≥ 2092. None of the constants depends on T − t₀.

Because nothing depends on T − t₀, the estimate holds for all orders at once.

### Corollary B (conditional collar in the deep regime; WRITTEN ARGUMENT, hypotheses FLOATING POINT)

Fix K and a point σ of an extreme arc. Assume:
- **(H1)** The exit chart bound above holds. At every point of the exit face, the trajectory reaches the cut r = −32 inside the domain of UNIFORM_SHOT.
- **(H2)** There are a time t₀ and a normal segment D_σ = {A(σ) + d ν(σ) : |d − d_c| ≤ d₁} with the following properties. At t₀ all its states lie in B. Its tangents ∂_d lie in the cone, with |∂_dφ| ≤ q_φ|∂_dℓ|. Its two ends leave B through opposite faces ℓ = ±L.

Then:
- D_σ meets the stable set in exactly one point d_s.
- On the return side of D_σ, I_mid is strictly monotone in d and tends to +∞ at d_s.
- Hence every order n with n + 1 > I_mid at the return end of D_σ meets D_σ in exactly one point, and these points depend smoothly on σ.

In floating point, (H1) and (H2) hold at K = 10⁻⁴, 0.01, 0.02, 0.03 and 0.034 on both signs along the whole extreme arc, and the resulting n₁ is the one listed in §2.

### What is not proved

1. Orders 4 ≤ n < n₁(K), i.e. depths between d₁ and the edge of the tube (H3).
2. Certified versions of H1 and H2.
3. The extreme-arc end towards A_dbl and the interior slope range.
4. K < 10⁻⁶.

The table of §4 gives the cost of each.

## 2. Interface quantities (for piece 4)

| quantity | value | label |
|---|---|---|
| K range of the passage lemma | [10⁻⁶, 0.034], 229 intervals | CERTIFIED constants |
| block (a fixed neighbourhood of E₊) | \|ℓ\| ≤ 10⁻³, \|x\| ≤ 10⁻³, ‖ξ‖ ≤ 5·10⁻³ (eigen-coordinates above) | CERTIFIED |
| exit-chart budget needed | \|∂ₓϑ\| ≤ 20, ‖∇_ξϑ‖ ≤ 33 | requirement |
| exit-chart gradients | max 8.5–13.2 and 15.5–21.7 at 8 values of K from 10⁻⁶ to 0.034 (291 sample points each) | FLOATING POINT |
| entrance ratios \|∂_d x\|/\|∂_d ℓ\|, ‖∂_d ξ‖/\|∂_d ℓ\|, \|∂_d φ\|/\|∂_d ℓ\| | ≤ 0.094, ≤ 0.040, ≤ 6.5 (needed: 2, 1, q_φ ≥ 255) | FLOATING POINT |
| n₁(K), deep threshold of the lemma (worst point of the arc, both signs) | 11 (K = 10⁻⁴), 12 (0.01), 14 (0.02), 16 (0.03), 17 (0.034) | FLOATING POINT entrance + CERTIFIED lemma |
| depth ε_{n₁} = e^{−(n₁+1)πγ/ω} | 3.6·10⁻⁹, 6.7·10⁻⁹, 5.9·10⁻⁹, 1.9·10⁻⁸, 4.5·10⁻⁸ | arithmetic |
| deep half-width d₁ along the normal (A-units) | ≥ 2.1·10⁻⁸ (K = 10⁻⁴) … 9·10⁻⁷ (K = 0.034) | FLOATING POINT |
| n₀ (all orders ≥ n₀ single graphs in the tube) | 4 for K ≤ 0.034 (Experiment 1, up to order 14) | FLOATING POINT, not reproduced here |
| tube | Experiment 1's d ≤ min(0.3, ½ radius of curvature) | definition (FLOATING POINT curve) |
| μ(K) = min \|∇Φ~\| on the extreme arc | 0.0197 … 0.0126 (Experiment 1) | FLOATING POINT, not certified here |
| normalization | none needed: the graph property is stated through the monotonicity of I_mid along normals. If a depth is wanted, ε = e^{−πγ I_mid/ω} (Experiment 1's real depth). | — |

**For piece 4.**
- The certified collar reaches only depth ≈ 10⁻⁸ (orders ≥ n₁). Between that and the hand-over depth 10⁻² nothing is certified.
- The floating-point picture of Experiment 1 (n₀ = 4 up to K ≈ 0.034) is unchanged.
- The passage lemma itself needs no smallness of K − K_*: its constants are certified up to K = 0.034 and degrade smoothly (Q₀ ≥ 1344 everywhere on the cover). It can probably be continued above 0.034 with the same method (not tried).

## 3. Method and reliability

### 3.1 Exact structure (symbolic, `symcheck.py`, `kformula.py`)

- **The quadratic system.** In deviation variables (ρ, g, a, u, v) = X − E₊ the system UNIFORM_SHOT (6) is exactly quadratic:

  ρ' = −2γρ + 6g − ρ²/2,  g' = a,  a' = γa + u + ρa/2,  (u, v)' = N_X (u, v),  N_X = [[r, −G], [10, −3r/2]].

  The mode equation is linear in (u, v), with coefficients (r, G) only.
- **Eigenbasis.** The eigenvectors are in closed form in γ, ω, m (`basis` in `block_lemma.py`).
  - sympy verifies M P = P D exactly, with D = diag(γ, −2γ, [[−γ/2, −ω], [ω, −γ/2]], 0) and S⁻¹N₀S = −γ/2·I + ωJ.
  - One entry of each check reduces to 5(8 − 7γ² − |7γ² − 8|)/…, which is zero because 7γ² < 8.
  - So in the c-coordinates the linear part is exactly D, ξ' = (−γ/2 + ωJ + Ẽ)ξ with Ẽ = S⁻¹ diag-part(ρ, g) S linear in (ρ, g), and φ' = ω + e(φ; ρ, g) with e linear in (ρ, g).

  There are no residual linear terms, so nothing grows linearly in the passage time.
- **Conserved quantity.** K is a polynomial of degree 6 in X with 39 terms (`kformula.py`; sympy checks dK/ds = 0). Its gradient at E₊ is a left null vector of M, so in c-coordinates K − K₀ = κ_w w + (terms of degree ≥ 2). This slaves w: |w| ≤ ω₀(|ℓ| + |x| + √2‖ξ‖), and |δw| ≤ ω₁ Σ|δc_j| for δK = 0.

### 3.2 Certified constants (`block_lemma.py`, `cover_block.py`)

- The upper root m(K) is enclosed by one arb ball per K-interval. γ, ω, P, P⁻¹ and S⁻¹ are enclosed from it, and so is the expansion of K(E₊ + P c) in c.
- All suprema over B are bounded by Σ|coefficient|·(box size)^α, using monomial magnitudes with |ξᵢ| ≤ ‖ξ‖. Matrix norms are Frobenius norms; the angle derivatives use the sharper ν(A) = √((A₁₁−A₂₂)² + (A₁₂+A₂₁)²).
- Full list at K = 0.02: `block_K0.02.txt`. Per interval: `cover_block.json` and `cover_block.log`.

| constant (meaning) | K = 0.02 | worst over [10⁻⁶, 0.034] |
|---|---|---|
| W_b (bound for \|w\| in B) | 9.9·10⁻⁵ | 3.8·10⁻⁴ |
| ν_L = sup\|N̂_ℓ\| (vs γL = 6.1·10⁻⁴) | 8.0·10⁻⁵ | — (B1 holds everywhere) |
| a_ξ = γ/2 − sup‖sym Ẽ‖ (decay of ‖ξ‖) | 0.246 | 0.183 |
| g_ℓ = γ − β_ℓ (growth of \|δℓ\| in the cone) | 0.524 | 0.319 |
| E = exp(∫\|∂_φe\|) | 1.38 | 3.44 |
| Q₀ (before the exit chart) | 1970 | 1344 |
| A_x, A_ξ (exit-chart weights) | 4.90, 16.3 | 6.52, 24.9 |
| Q = Q₀ − 20A_x − 33A_ξ | 1334 | 752 |
| q_φ = Q/E | 965 | 255 |

### 3.3 Proof of Theorem A (WRITTEN ARGUMENT)

All suprema are over B on the level set; the constants are those certified in §3.2.

**(a) Slaving.** Write K(c) − K₀ = κ_w w + R₀(ℓ, x, ξ) + w R₁(c). Then |w|(|κ_w| − sup|R₁|) ≤ |R₀|.
- The bound |w| ≤ w_max < W_b holds on B. A trajectory that starts with |w| ≤ W_b cannot reach |w| = W_b, because the level set has no points there.
- Differentiating K = const along the family gives |δw| ≤ ω₁(|δℓ| + |δx| + |δξ₁| + |δξ₂|).

**(b) Isolation.**
- On ℓ = ±L: ±ℓ' ≥ γL − ν_L > 0 (check B1).
- On |x| = X_b: sign(x)·x' ≤ −2γX_b + sup|N̂_x| < 0 (check B2).
- Everywhere in B: d‖ξ‖/dt ≤ −a_ξ‖ξ‖ with a_ξ > 0 (check B3), because N̂_ξ = Ẽξ exactly.

**(c) Cone.** Let u = |δℓ|, a = |δx| and b = ‖δξ‖. In the cone, |δw| ≤ ω₁(1 + α_x + 2α_ξ)u.
- The growth of δℓ: d⁻u/dt ≥ (γ − β_ℓ)u, where β_ℓ bounds |DN̂_ℓ·δc|/u in the cone.
- The ξ-part: d⁺b/dt ≤ −a_ξ b + ‖δẼ‖ Ξ with ‖δẼ‖ ≤ k_E u.
- The x-part: d⁺a/dt ≤ −2γa + β_x u.
- On the cone boundary, checks C1 (−a_ξα_ξ + Ξk_E < α_ξ g_ℓ) and C2 (−2γα_x + β_x < α_x g_ℓ) make the boundary strictly repelling for the outward direction. So the cone is forward invariant and u' ≥ g_ℓ u.
- In particular ∫_{t₀}^T u dt ≤ u(T)/g_ℓ.

**(d) Uniform integrals.** Let h = |ℓ| + |x| + √2‖ξ‖.
- From d|ℓ|/dt ≥ γ|ℓ| − |N̂_ℓ|: ∫|ℓ| ≤ (L + ∫|N̂_ℓ|)/γ.
- From d|x|/dt ≤ −2γ|x| + |N̂_x|: ∫|x| ≤ (X_b + ∫|N̂_x|)/(2γ).
- From (b): ∫‖ξ‖ ≤ Ξ/a_ξ.
- With |N̂_i| ≤ n_i(h + |w|) and |w| ≤ ω₀h, these close to ∫(h + |w|) ≤ Σ. Here Σ is finite and **independent of T** (0.038 at K = 0.02).
- Then ∫|∂_φ e| ≤ Σ_j k_j ∫|c_j|, where |∂_φe| ≤ ν(Ẽ_ρ)|ρ| + ν(Ẽ_g)|g| and (ρ, g) = P₀,₁ c. This gives E.

**(e) Angle.** δφ' = ∂_φe δφ + ∂_c e·δc, with |∂_c e·δc| ≤ k_c u in the cone. By Gronwall,

  |δφ(T)| ≤ E (|δφ(t₀)| + k_c u(T)/g_ℓ).

**(f) Exit.**
- The exit time T(d) solves ℓ = −L. Hence δI_mid·π = δφ(T) − φ'(T) δℓ(T)/ℓ'(T) − ∂_xϑ δ^Σx − ∇_ξϑ·δ^Σξ, where δ^Σ denotes the derivative along the exit face.
- Here −ℓ'(T) ∈ [γL − ν_L, γL + ν_L] and φ'(T) ≥ ω₋ = ω − sup|e|.
- The face derivatives satisfy
  - |δ^Σx| ≤ (α_x + x'_max/(γL − ν_L)) u(T) = A_x u(T);
  - ‖δ^Σξ‖ ≤ (α_ξ + (|λ| + E_max)Ξ/(γL − ν_L)) u(T) = A_ξ u(T), with |λ| = √(γ²/4 + ω²).
- Collecting terms gives the two-sided bound of Theorem A with

  Q = ω₋/(γL + ν_L) − E k_c/g_ℓ − 20A_x − 33A_ξ.

  The upper constant Q⁺ is obtained the same way with the opposite signs.
- Since u(T) ≥ u(t₀) and |δφ(t₀)| ≤ q_φ u(t₀) = (Q/E) u(t₀), the right side is positive. ∎

**Sanity check (FLOATING POINT, `check_lemma_float.py`, `check_lemma.txt`).**
- On actual deep shots at K = 0.02 (d = 10⁻⁹, 10⁻⁸, 10⁻⁷ on one normal), π|dI_mid/dd| / |δℓ(T)| = 2488–2496.
- The lemma's main term ω/(γL) is 2487, and its certified lower bound Q = 1334 is 0.54 of the observed value.
- The fractional parts of I_mid agree with Experiment 1's mid-section phase to 3–4 digits. The exit face is the same section l·(X − E₊) = −10⁻³; the integer parts differ by a lift convention.

### 3.4 From the lemma to the graph property (WRITTEN ARGUMENT)

**Why I_mid counts orders.**
- Along a trajectory, the cut angle is an increasing lift Θ(φ_Σ) of the face angle, because the mode equation is linear and orientation-preserving.
- Θ(ϑ_req + jπ) is the regular target plus jπ.
- So I_mid ∈ (k, k+1) exactly when I ∈ (k, k+1). The integer level sets coincide on each normal family, with matching labels by continuity.

**Why (H2) gives the conclusion.**
- At t₀, ℓ(t₀; d) is strictly monotone in d. The x- and ξ-faces are entrances.
- So, at every time, the members of D_σ between d_s and d lie between those two in ℓ. Exactly one member, d_s, never leaves B. Every d on the return side leaves through ℓ = −L, after a time T(d) → ∞ as d → d_s.
- Theorem A applies to each such d. Hence I_mid is strictly monotone on the return side, and I_mid ≥ ω₋(T − t₀)/π + const → ∞.
- So each order n with n + 1 above the value at the return end of D_σ is met exactly once.

What is not given by the lemma is the number of orders that fall into D_σ: this is n ≥ n₁. The orders below n₁ need H3.

### 3.5 Floating-point evidence for H1 and H2

**H1 (`exit_float.py`, `exit_float.json`).**
- The exit chart was computed on the exit face at K = 10⁻⁶, 10⁻⁴, 0.004, 0.01, 0.02, 0.026, 0.03 and 0.034. At each K: 3 values of x, 4 radii × 24 angles in ξ, central differences.
- max|∂ₓϑ| = 8.5–13.2 and max‖∇_ξϑ‖ = 15.5–21.7, largest at K = 0.034. The budget (20, 33) is therefore met with factor 1.5.
- h_R comes from the right-end series of `exp1_shoot.cpp`, in double precision. *(Reviewer correction: this said "long-double". The code declares `long double`, which is the 64-bit double on the arm64 machine used; see [the radial-phase study](../../new-lines-2026-12-17/radial-phase/README.md), §7, finding 1. The arb checks of §3.2 are unaffected.)*
- A certified version could take h_R's derivative from UNIFORM_SHOT §2 (holomorphic in the data on the polydisk (5), with |h + 10/3| < 0.2) by Cauchy estimates. Backward transport from the cut contracts the regular cone by about 10⁻⁶–10⁻⁹, so even a crude bound suffices.

**H2 (`entrance_float.py`, `entrance_summary.txt`).**
- For every second point of the extreme arc (Experiment 1 traces, both signs, K = 10⁻⁴, 0.01, 0.02, 0.03, 0.034), the normal family was followed. t₀ was taken as the first time after which the stable shot stays in 0.9·B (t₀ ∈ [5.7, 21.8]). The tangent at t₀ was obtained by central differences, and d₁ = 0.5·L/|∂_dℓ(t₀)|.

| K | max \|∂x\|/\|∂ℓ\| | max ‖∂ξ‖/\|∂ℓ\| | max \|∂φ\|/\|∂ℓ\| | min d₁ | n₁ (worst σ) |
|---|---|---|---|---|---|
| 10⁻⁴ | 0.021 | 0.019 | 3.7 | 2.1·10⁻⁸ | 11 |
| 0.01 | 0.027 | 0.021 | 4.0 | 1.2·10⁻⁷ | 12 |
| 0.02 | 0.041 | 0.025 | 4.5 | 2.3·10⁻⁷ | 14 |
| 0.03 | 0.067 | 0.033 | 5.7 | 5.6·10⁻⁷ | 16 |
| 0.034 | 0.093 | 0.040 | 6.5 | 9.0·10⁻⁷ | 17 |

- That the two ends of D_σ leave B through opposite faces was not checked separately. It follows to first order from ∂_dℓ ≠ 0 and |ℓ(t₀)| ≪ L on the stable shot.
- n₁ grows along the arc: it is about 7–8 near A_hom and largest near the end of the extreme arc. There the stable shot reaches B late, because it first passes the region where the arc bends towards A_dbl.
- The cone conditions hold with margins 21–25 (0.093 vs 2, 0.040 vs 1), and the angle condition with margin about 40 (6.5 vs 255; about 200 at K = 0.02). So in floating point it is the block size, not the cone, that limits n₁.

### 3.6 Reliability

- **CERTIFIED.** Every inequality in §3.2 is checked in arb at 160 bits, for all K in each interval (one m-ball per interval).
- **WRITTEN ARGUMENT.** The proof in §3.3 uses only these sup bounds.
- **What remains to check.** Points where an independent check would be worthwhile:
  - the Dini-derivative cone argument (standard);
  - the use of monomial magnitudes for ξ (an overestimate, so safe);
  - the identification of I_mid with the order count (§3.4).
- **FLOATING POINT.** H1, H2, n₁, d₁ and the sanity check. Floating-point sampling could miss a narrow spike of ∇ϑ_req. The margin of 1.5 on H1 is modest.

## 4. What remains, with cost estimates

The costs assume a C++ validated Taylor integrator with variational equations, about 20 ms per box-shot of about 20 time units. This is about 100 × the 0.2 ms double-precision shot of Experiment 1 (declared `long double`, which is double on this machine). That integrator does not exist yet for this system. Writing it, or adapting Astra's `tilt_offset.cpp`/`ends_passage.hpp` style of disk-polynomial arithmetic, is about 1–2 days. With arb in Python, multiply all costs below by 10–50.

| # | task | what is needed | estimated cost |
|---|---|---|---|
| R1 | Certify H1 (exit chart) per K-interval | Validated integration from the 3-D exit face (subdivided, about 2·10³ boxes) to r = −32, with tangents (3 directions), the mode matrix and its derivatives. h_R by UNIFORM_SHOT §2 plus Cauchy. Budget (20, 33) has margin 1.5, so about 40 K-intervals suffice. | < 1 CPU-hour |
| R2 | Certify H2 (entrance) | Axis germ enclosures (the arb solver of research/detached/general/effective_germ.md exists, in other coordinates). Validated shots to t₀ ≤ 22 on (σ, d, K) boxes: 400–4000 σ-cells per sign. The K-dependence needs Taylor models in K, because d₁ ~ 10⁻⁷ is far smaller than the motion of the stable point with K. | 10–80 CPU-hours |
| R3 | Certify H3: orders 4 ≤ n < n₁(K) | Monotonicity of I_mid along normals for d₁ ≤ d ≤ d_cap, plus I < 5 at the tube edge. This is the same cone-and-section computation as the lemma, but along validated shots instead of inside B. About 60 depth boxes per σ-cell. | 10–100 CPU-hours, ×3 near the end of the arc |
| R4 | Larger block | Sharper norms (quadratic Lyapunov forms instead of monomial magnitudes, ξ-dependent ℓ-faces). `scan_blocks.py` shows that L·Ξ², which sets d₁, can already be 2–6 times larger with the present bounds (e.g. L = 3·10⁻³, Ξ = 7·10⁻³ at K = 0.02). Each factor of about 4 removes one order from R3. | hours of work, seconds of CPU |
| R5 | Extend the lemma above 0.034 | Same script; constants degrade as γ ↓ (worst Q₀ ≥ 1344 on the present cover). | minutes |

Total for a complete certified collar on [K_lo, 0.034]: about 10²–10³ CPU-hours after the integrator exists. R3 dominates, and R4 reduces it.

## 5. The two ends: K → 0 and the end of the arc

**K → 0.**
- The lemma's constants converge as K → 0 (Q ≥ 1007, q_φ ≥ 763 on [10⁻⁶, 1.8·10⁻⁶]). Extending the cover to K = 0 needs only a separate enclosure of m near 1/2.
- What changes near K = 0 is the entrance. TAIL_ZERO.md §1 introduces the vertices A± (G = 1, L = 0), and the stable shots can pass near A₊ before E₊ (the A₊ → E₊ connection of TAIL_CONNECTION.md). Experiment 1's arcs are already 10–18 long at K = 10⁻⁴.
- The notes that handle small K are TAIL_ZERO.md (existential constants, a compact completion over K = 0) and TAIL_FACES.md (0 < K ≤ K₁ with K₁ and N existential; interval certificate at K = 0). FULL_PROJECTION §3 uses TAIL_FACES.
- An explicit small-K collar would need a validated passage at A₊. research/detached/general/ends_vertex.md has an explicit block at that vertex (|u| ≤ 0.023, ‖y‖ ≤ 0.0035, L ≤ 1/1024, contraction < 0.31). This would be combined with the present E₊ lemma.

**End of the extreme arc towards A_dbl.**
- The entrance time and n₁ grow there (n₁ = 14–17 at the last points). The lemma itself is unchanged.
- Beyond the extreme arc (the interior slope range, FIXED_K_TAIL §5), stable shots first pass near E₋. The order sets accumulate at the single point A_dbl, so they are not graphs over an arc.
- What is needed:
  - the same lemma at E₋, in reversed time;
  - a chart in which the two-sided phase difference is a coordinate.
- The explicit two-sided constants in the notes (EFFECTIVE_STRIP.md, built on EFFECTIVE_ENDS/EFFECTIVE_TRANSFER) are astronomical (M = 10²²⁰γ⁻¹⁰). A certified version along the present lines would replace them, but it was not attempted.

## 6. Remarks on the notes and on the depth-experiment README

- **No error found in the depth-experiment README.**
  - Its mid-section phase is reproduced: the same section, and fractional parts agree to 3–4 digits.
  - Its left eigenvector l = (0, 0, 1, −4γ/(2m−4), m/(2m−4)) agrees with the one used here.
  - Its rate statement (|log c_n/c_∞| ≈ C ε^{1/2}) is consistent with the decay rate a_ξ ≈ γ/2 of ‖ξ‖ in the block.
- **The criterion is not needed in this form.** The README's B-criterion uses derivatives of log c_n *along* the order sets with an ad hoc extension. TAIL_BANDS (7) needs the full gradient of the specific c_n of TAIL_STABILIZATION (8). The README already flags the dependence on the extension. The route taken here avoids c_n altogether: the invariant statement is the monotonicity of the phase along normals, and in the deep regime its constant is uniform in n.
- **Where the passage is easy and where it is not.** The deep-regime phase derivative is the "time-shift" term ω/(γL)·|δℓ(T)| to within 0.4 % (check above). The deep regime is therefore not delicate. The difficulty of the collar is entirely in moderate depths (orders 4 to about 15), i.e. in H3, not in the uniform-in-n passage.
- **No existing explicit estimate in the notes bounds c_n − c_∞ or the passage phase at useful sizes.**
  - EFFECTIVE_TRANSFER §3 has an explicit phase-error statement, but in an isolating ball of radius 10⁻²⁰.
  - ADS_UNIFORM_BLOCKS §§1–2 has an explicit E₊ block and cone for transversality of stable caps, not for the phase.

## 7. Reproduce

Run from this folder. SCRATCH is any folder outside the repository; nothing is written into the repository except as noted.
- Python: 3.13 with python-flint 0.9, sympy, numpy and scipy.
- The floating-point scripts read Experiment 1's bulk data (`trace_K*_b±1.npz`, `levels_K*_b±1.npz`, produced by `../../depth-experiments-2026-12-17/exp1_depth.py` and `exp1_levels.py`) from DATA.
- They also need the compiled Experiment 1 shooter, used only for h_R.

~~~sh
python3 -B symcheck.py > symcheck.txt                 # exact eigenbasis identities (sympy, ~1 min)
python3 -B kformula.py > kformula.txt                 # conserved K as a polynomial, dK/ds = 0
python3 -B block_lemma.py 0.02 0.02 1e-3 1e-3 5e-3 2 1 20 33 > block_K0.02.txt   # certified constants at K = 0.02
python3 -B cover_block.py cover_block.json 1e-6 0.034 > cover_block.log           # certified cover, ~5 s
python3 -B scan_blocks.py                             # larger-block exploration (R4)

clang++ -O3 -std=c++20 -shared -fPIC ../../depth-experiments-2026-12-17/exp1_shoot.cpp -o SCRATCH/libexp1shoot.so
python3 -B exit_float.py SCRATCH/libexp1shoot.so exit_float.json 0.000001 0.0001 0.004 0.01 0.02 0.026 0.03 0.034 > exit_float.log   # ~2 min, 4 processes
for K in 0.0001 0.01 0.02 0.03 0.034; do for b in + -; do
  python3 -B entrance_float.py DATA SCRATCH/entr_K${K}_$b.json $K $b 2; done; done              # ~1 min each, 4 processes
python3 -B entrance_summary.py SCRATCH > entrance_summary.txt
python3 -B check_lemma_float.py SCRATCH/libexp1shoot.so DATA > check_lemma.txt
~~~

## Files

| file | content | label |
|---|---|---|
| `symcheck.py`, `symcheck.txt` | exact identities M P = P D, S⁻¹N₀S = −γ/2 + ωJ | symbolic |
| `kformula.py`, `kformula.txt` | K(r, G, A, u, v), 39 terms, dK/ds = 0 | symbolic |
| `arbpoly.py` | multivariate polynomials over arb, magnitude bounds | — |
| `block_lemma.py`, `block_K0.02.txt` | all constants of Theorem A, checks B1–B3, C0–C2, Q > 0 | CERTIFIED |
| `cover_block.py`, `cover_block.json`, `cover_block.log` | 229 K-intervals covering [10⁻⁶, 0.034] | CERTIFIED |
| `scan_blocks.py` | larger blocks (R4) | CERTIFIED constants, FLOATING POINT budget |
| `fcore.py` | floating-point helpers (eigenbasis, K, axis germ port of `exp1_shoot.cpp`) | — |
| `exit_float.py`, `exit_float.json`, `exit_float.log` | exit-chart gradients (H1) | FLOATING POINT |
| `entrance_float.py`, `entrance_summary.py`, `entrance_summary.txt` | entrance check (H2), n₁, d₁ | FLOATING POINT |
| `check_lemma_float.py`, `check_lemma.txt` | sanity check of Theorem A on deep shots | FLOATING POINT |
