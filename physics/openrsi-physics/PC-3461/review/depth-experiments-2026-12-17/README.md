# PC-3461 · Two depth experiments for the strategy note, 17 December 2026

The [strategy note](../strategy-2026-12-17-beyond-orders/README.md) (section 5, ideas A and C, and section 6) asks for two floating-point experiments before anything else is attempted:

1. the transversality margin of the stable surface at ten values of K, which predicts how deep the collar of idea A must reach, with the stop rule "if ε₀ < 10⁻⁴, idea A does not reach order four";
2. the upper parts of orders 4 to 12 in the scaled variables near K_* = 32/729, and how fast they converge to their limit, with the stop rule "if slowly, the honest result is the bulk theorem plus an explicit list of what remains".

Both were run. Everything here is double-precision floating point. Nothing is certified. *(Reviewer correction, after [the radial-phase study](../new-lines-2026-12-17/radial-phase/README.md), §7, finding 1: this said "double or long-double". The C++ shooter declares `long double`, but on the arm64 machine used here that type is the 64-bit IEEE double (53-bit mantissa), so everything in this folder is double precision. The shooter's tolerances of 10⁻¹⁹ (relative) and 10⁻²¹ cannot be met in double precision, so those loops stop at their iteration caps. The accuracies reported below are consistent with double precision, and no conclusion changes.)*

## The two verdicts

**Experiment 1 (idea A).** The stop rule does not fire. The zero set of Φ is one smooth closed curve at every K, and |∇Φ| on it never falls below about 0.01, in the normalization stated below. Up to order 14 the solutions of every order from n₀ on are single-valued graphs over that curve. The threshold ε₀ given by the criterion of [TAIL_BANDS.md](../../TAIL_BANDS.md) (7) is between 2·10⁻² and 1 depending on K and on the normalization, never close to 10⁻⁴. The collar reaches order four for K ≤ 0.034 (0.036 with a larger tube, see below). It does not reach it for K ≥ 0.036 with the default tube, or K ≥ 0.038 with the larger one. At 0.036 and 0.038 the depth threshold is not what fails: ε₄ (1.2·10⁻² and 1.8·10⁻²) is still below ε₀(4) in both normalizations. Order four fails there because it leaves the tube near the end of the extreme arc, where the stable curve bends sharply (flag "i" in [exp1_decision.txt](exp1_decision.txt)). Only at K = 0.04 does ε₄ = 2.8·10⁻² reach ε₀ (2.0·10⁻² in Φ_N, 2.8·10⁻² in Φ~). Near the top of the range the binding limit is therefore the geometry of the curve relative to the tube of normals, not the transversality margin. *(Sentence corrected by the reviewer after checking the decision table; the agent's draft said order four fails at K ≥ 0.038 because ε₄ is above ε₀.)* *(Second reviewer correction, after [the hand-over study](../depth-program-2026-12-17/handover/README.md), last section: the sentence said only "the geometry of the curve". That limit belongs to the tube of normals, not to the order sets. In a radial chart about the lower homogeneous data c(K), the same order sets are single-valued graphs at every level computed. So "not in the collar" in the table below means "not in the normal tube".)*

| K | ε₄ (depth of order 4) | margin min \|∇Φ~\| | ε₀, Φ_N | ε₀, Φ~ | n₀ | order 4 in the collar? |
|---|---|---|---|---|---|---|
| 0.0001 | 3.0·10⁻⁴ | 0.0197 | 0.49 | 0.051 | 2 | yes |
| 0.001 | 3.3·10⁻⁴ | 0.0195 | 0.99 | 0.052 | 2 | yes |
| 0.004 | 4.2·10⁻⁴ | 0.0189 | 1.1 | 0.052 | 2 | yes |
| 0.01 | 7.2·10⁻⁴ | 0.0177 | 0.97 | 0.053 | 3 | yes |
| 0.016 | 1.2·10⁻³ | 0.0166 | 0.60 | 0.057 | 3 | yes |
| 0.02 | 1.8·10⁻³ | 0.0159 | 0.39 | 0.062 | 3 | yes |
| 0.026 | 3.4·10⁻³ | 0.0147 | 0.16 | 0.072 | 3 | yes |
| 0.03 | 5.3·10⁻³ | 0.0137 | 0.064 | 0.084 | 4 | yes |
| 0.032 * | 6.9·10⁻³ | 0.0132 | 0.040 | 0.047 | 4 | yes |
| 0.034 * | 9.1·10⁻³ | 0.0126 | 0.033 | 0.038 | 4 | yes |
| 0.036 | 1.2·10⁻² | 0.0118 | 0.024 | 0.035 | 5 (4) | no (yes with the larger tube) |
| 0.038 * | 1.8·10⁻² | 0.0109 | 0.027 | 0.033 | 5 | no |
| 0.04 | 2.8·10⁻² | 0.0097 | 0.020 | 0.028 | 6 | no |

\* Extra census levels added to locate the edge; the ten requested levels are the others. ε₀ is computed for the band of orders n ≥ 4. n₀ is the smallest order from which every order up to 14 passes the criterion and is a graph over the stable curve; with the default tube, the B-criterion and the direct graph test give the same n₀ at every level, and n₀ in brackets is the value with the larger tube. Full table: [exp1_decision.txt](exp1_decision.txt).

**Experiment 2 (idea C).** The slow-convergence stop rule does not fire in the topological sense. Every upper part from order 4 on already has the shape of the limiting circle family. Quantitatively the error falls only algebraically, and how many orders remain depends on the tolerance.

| tolerance | n₁ | upper parts left for a finite computation |
|---|---|---|
| level error R < 1/2 and angle < 45° (isotopy to the limit circle, no safety factor) | 4 | none |
| R ≤ 0.1 (one fifth of the limiting margin; working tolerance) | 12 (8 if the peak shift is corrected) | orders 4–11 (4–7) |
| scaled observables within 1 % | about 21 (fit) | orders 4–20 |

**Together.** The collar of Experiment 1 covers depth up to ε₀ ≈ 2–3·10⁻² at the top of the range K = 0.036–0.04. The upper parts of Experiment 2 were computed from their peak down to depth 10⁻². At Experiment 1's levels the two regions overlap, but only by a factor of about two in depth at K ≈ 0.035–0.04. On a finer grid in K they do not always overlap. With Experiment 1's tube there is a gap for order 5 just below K = 0.03888, where its upper part starts, and for order 6 just below 0.04099. Gaps occur at 8 of 25 levels from K = 0.0385 to 0.0436, for orders 5–15. *(Reviewer correction, after [the hand-over study](../depth-program-2026-12-17/handover/README.md), §1 and last section: the draft said the regions overlap by a factor of about two at K ≈ 0.035–0.04. In a radial chart about c(K) that study finds no gap at any level computed.)* For order four the hand-over is at K ≈ 0.035 from both sides: the collar reaches it up to K ≈ 0.034–0.036, and its upper part starts at K = 0.0346.

## Experiment 1: transversality margin and depth threshold

### What was computed

For each K, from shots out of a regular axis with unit slope and data A = (log g, log p):

1. **The stable curve.** This is the zero set of Φ: the axis data whose shot tends to the upper homogeneous state E₊. Points were located by bisection in double precision (the code's `long double`; see the correction at the top) on the finite witness of [halfline_order.md](../../research/detached/general/halfline_order.md) §3. Escape (G²P > 2m³(1−m)) means Φ > 0. Return (U_s < 0 or r < −2) means Φ < 0. The curve was continued from the homogeneous shot A_hom = (log m, log 2m(1−m)) along both directions.
2. **The gradient of Φ on the curve.** It comes from the variational equations along the stable shot (below).
3. **A real phase I(A)** on the return side, whose level sets I = n + 1 are exactly the order-n solutions. It was sampled along the normal of every curve point at 57 distances d = 10⁻¹⁴ … 1, with its gradient by central differences.
4. **The order-n sets for n = 1 … 14.** Each was located on every normal by bisection on I = n + 1.
5. **A census check.** Every census solution at these levels was tested.

The shots use the polynomial s-system of [UNIFORM_SHOT.md](../../UNIFORM_SHOT.md) (6), in (r, G, A = G_s, u = q²G_xx, v = −q³W) with ds = dx/√Q. It is integrated by a Taylor method of order 28 in double precision (declared `long double`, which is the 64-bit double on this machine). The axis germ is a power series of order 40. A shot costs about 0.2 ms. A few million shots were used.

### Normalizations and choices

- **Φ~ (main analytic normalization).** Φ~(A) = lim_{s→∞} e^{−γs} l·(X(s) − X_st(s)). Here s is proper distance from the unit-slope axis, X = (r, G, A, u, v), and l is the left eigenvector of the linearization at E₊ for the unstable eigenvalue γ, normalized so that its A-component is 1. Its components are (0, 0, 1, −4γ/(2m−4), m/(2m−4)). So Φ~ is the coefficient of e^{γs} in G_s. On the curve, ∇_AΦ~ = lim e^{−γs} l·∂X(s)/∂A; this was computed to about 10⁻⁵ relative at γs ≈ 25. Φ~ is a positive multiple of the Φ of [TAIL_STABILIZATION.md](../../TAIL_STABILIZATION.md) (1). Gradients are Euclidean in A = (log G(0), log P(0)) at fixed K.
- **The real phase I.** The phase of UNIFORM_SHOT.md (7) has the right integer levels, but it is a staircase. At its cut r = −32 the singular right mode dominates by a factor of about 10⁹, so between matches I sits on plateaus (integer + 0.53 at K = 0.02) and jumps steeply. Its non-integer levels therefore cannot serve as a depth. I keep its integer part. Its fractional part is replaced by the angle between two directions:
  - the left mode (u, v);
  - the regular right direction (32, h_R) of UNIFORM_SHOT, transported back by the linear mode equation to the exit section l·(X − E₊) = −10⁻³ after the return witness.

  Both are measured in the coordinates S⁻¹(u, v) in which the linearization at E₊ is a rotation at rate ω. The integer levels are unchanged. With this phase the real depth ε(A) = exp(−πγI/ω) satisfies ε/d = constant to 0.2 % for 10⁻¹¹ ≤ d ≤ 10⁻³ (exit levels 10⁻² and 3·10⁻² give 1–5 % ripples). For shallow shots that reach the cut before the exit section, the UNIFORM_SHOT phase is used.

  *(Reviewer correction, after [the radial-phase study](../new-lines-2026-12-17/radial-phase/README.md), §2.2 and §7, finding 4: this phase is a depth only inside the tube of normals used here. Along rays from the lower homogeneous point c(K), across the whole region inside the stable curve, it decreases between consecutive samples on 38–100 % of the rays, typically 60–90 % (21 levels, 420 rays each; [rp_compare.txt](../new-lines-2026-12-17/radial-phase/rp_compare.txt), which the reviewer replayed identically). The radial-phase study attributes this to the fallback to the UNIFORM_SHOT phase for shallow shots. For work on the whole region, use a mid-section phase: Θ of the radial-phase study or It of [the counterexample search](../new-lines-2026-12-17/counterexample/README.md) §2. Both have the same integer levels as this one.)*
- **Φ_N (second normalization).** Φ_N = −μ_I(σ)·d, in normal coordinates (σ = arclength along the curve, d = normal distance on the return side). μ_I(σ) = lim ε/d at the curve, the median over 10⁻¹¹ ≤ d ≤ 10⁻⁶. Φ_N has the same zero set as Φ, and on it the same gradient as −ε. In this normalization c_∞ ≡ 1 and c_n = μ_I d_n/ε_n on the order-n set.
- **c_n and B.** c_n is any smooth function with Φ + ε_n c_n = 0 exactly on the order-n set. I extend it off that set constant along the normals. B(n_b) is the largest derivative of log c_n along the order-n sets for n_b ≤ n ≤ 14, both signs. The criterion |∇Φ| > B|Φ| then holds wherever |Φ_N| < μ_I/B. So δ = min_σ μ_I/B, ε₀ = δ/max c_n, and n₀ is the smallest n_b with ε_{n_b} ≤ ε₀(n_b). The same was done in Φ~ (c~_n = μ~ d_n/ε_n). Cross-order differences of c_n are not used: they measure the dependence on n, not the A-gradient at fixed n, and they grow without bound as d_n → 0.
- **Domain.**
  - The **extreme arc** is the part of the stable curve whose stable shot keeps r > 0, i.e. one long side.
  - The **tube** is d ≤ d_cap = min(0.3, ½ × local radius of curvature). Normal coordinates are used only inside it, because further out the normals meet other parts of the order sets: the data of the same profiles seen from their larger-slope axis, and the other arc of the curve.
  - An order counts as covered only if it lies in the tube over the whole extreme arc of both signs and meets every normal there exactly once.
  - Tube factor 0.8 instead of 0.5 changes only K = 0.036, where order 4 then passes.
- **Signs.** The sign is that of W(−1) at the smaller-slope axis, which is −sign G''(0). The '+' arc has G''(0) < 0.

### Results

- **The zero set.**
  - At every K it is one smooth closed curve through A_hom and the double end A_dbl = (log(1−2m), log(γ⁴ + 4m(1−2m))). The double end is the affine half-line of [FIXED_K_TAIL.md](../../FIXED_K_TAIL.md) (6).
  - The arc A_hom → A_dbl with G''(0) < 0 is the '+' sign; the other arc is the '−' sign. The tracer, left running, goes round the loop repeatedly.
  - ∇Φ~ at A_hom is exactly parallel to (2, 1), the direction of U = log G²P.
  - Arclengths range from 10 and 18 at K = 10⁻⁴ down to 1.6 at K = 0.04. The extreme arc (one long side) is the first 70–87 % from A_hom.
- **Margin μ = min |∇Φ~| on the zero set.**

  | K | at A_hom | min on the extreme arc | min on the whole loop |
  |---|---|---|---|
  | 10⁻⁴ | 0.132 | 0.0197 | 0.016 |
  | 0.02 | 0.109 | 0.0159 | 0.0136 |
  | 0.04 | 0.063 | 0.0097 | 0.0079 |

  The minimum sits near the end of the extreme arc, towards A_dbl. Nowhere on the loop does |∇Φ~| come close to zero, so there is **no nearly degenerate zero**. In depth units the gradient μ_I = |∇ε| ranges from 0.04–0.11 (end of the extreme arc) to 0.87–1.07 (at A_hom).
- **c_∞ and its variation.**
  - In Φ~, c~_∞ = μ~/μ_I lies in [0.04, 0.53] along the extreme arc, with |d log c~_∞/dσ| ≤ 0.79.
  - In Φ_N, c_∞ ≡ 1.
  - The convergence is |log(c_n/c_∞)| ≈ C·ε_n^κ with κ = 0.49–0.53 for K ≤ 0.026, consistent with the mode decaying at γ/2 against the unstable rate γ. At K ≥ 0.03, κ is 0.6–0.85 with larger C.
  - At order four the largest |log(c₄/c_∞)| is about 0.05 for K ≤ 0.02. It is 0.09 at 0.026, 0.25 at 0.03 and 0.6–1.1 at K ≥ 0.034. Order four is not yet asymptotic at the top of the range.
  - Below about 10⁻³ the deviations stop decreasing. That floor is the accuracy of μ_I.
- **B, δ, ε₀ and n₀.** B(4) in Φ_N is 0.03–0.12 for K ≤ 0.02, 0.36 at 0.026, 1.0 at 0.03, 1.7 at 0.032 and 2.3–4.4 at K ≥ 0.034. It is largest where the low orders bend away from the curve near the end of the extreme arc. Since c_∞ = 1 in Φ_N, δ = ε₀·max c_n with max c_n between 1.0 and 1.3. In Φ~, B(4) is 0.67–0.76 for K ≤ 0.03 and 1.4–4.0 above. The resulting ε₀ and n₀ are in the first table. The normalization changes ε₀ by up to a factor of 20 at small K. In both, ε₀ ≥ 2·10⁻², far above the stop rule.
- **Critical points of the depth function.** No critical point of ε(A), equivalently of I, was found anywhere in the tube over the extreme arcs:
  - Where the phase is uniform (ε ≤ 10⁻⁴), d·(πγ/ω)·|∇I| equals 1 for an ideal depth and must vanish at a critical point. Away from A_hom (σ > 0.1) its minimum is 0.44–0.93 at every K and sign. Within σ ≤ 0.02 of A_hom on the '−' arc it drops to 0.04–0.5. There the exit section of my phase falls next to the axis, because the return witness fires early on shots that follow the constant solution. This is an artifact of the convention: at integer levels the order sets are regular there.
  - At the integer levels, which do not depend on any convention, every order from n₀ to 14 meets every normal in the tube exactly once, and d_n(σ) is smooth.

  Below n₀ the low orders leave the tube near the end of the extreme arc; they do not fold inside it. The only other zero of Φ that the normals meet is the opposite arc of the same loop, at distance about 1 in A. Experiment 1 therefore gives no hint of a detached family in the extreme regime.
- **Census validation** ([exp1_census.txt](exp1_census.txt)).
  - The real phase at the left data of all 14,308 census solutions at these 13 levels equals n + 1, median error 5·10⁻¹⁴ to 10⁻¹³. 95 rows (0.7 %) differ by exactly one unit, a rounding ambiguity of the integer part of my phase at an exact match.
  - On census lines (fixed K, g, sign) I located the crossing p_∞ of the stable curve by bisection. The ratio of successive gaps |log p − log p_∞| between orders 3→4 and 4→5 has median 0.2809 and 0.2828 at K = 0.02 (predicted exp(−πγ/ω) = 0.2828), 0.3503/0.3500 at 0.03 (0.3510), and 0.4830/0.4964 at 0.04 (0.4896). At K = 10⁻⁴ they are 0.1917/0.2001 (0.1978).
  - c~_n = |∂Φ~/∂log p|·gap/ε_n at census solutions lies within the range of c~_∞ along the curve, as it should.

### What is reliable and what is not

**Reliable:**
- The stable curve, its margin and its shape.
- The integer-level sets and their single-crossing property.
- The census agreement.
- The rate κ ≈ ½.

**Normalization-dependent (a choice, not a fact):**
- B and ε₀, by up to a factor of 20.
- ε₀ also depends on the extension of c_n off the order sets.

**Limitations:**
- The sampling is finite: 4 normal distances per decade, 120–600 curve points per arc. A pair of folds closer than these spacings would be missed.
- Distances d < 10⁻¹¹ are at the precision limit.
- "Extreme arc" is defined by r > 0 on the stable shot. This is a practical stand-in for the cut R ≥ w of TAIL_STABILIZATION, which was not computed.
- The low orders beyond the tube were not analysed.

**Optional part (interior slope range).** Beyond the extreme arc the curve runs into A_dbl. Its stable shots first pass near E₋ (two long sides) and then cross to E₊. The margin stays bounded there (min 0.008–0.017 over the whole loop), but the order sets of the interior range accumulate at the single point A_dbl, not along a curve. They are governed by the two-sided matching of FIXED_K_TAIL §5, whose constants (the slope-ratio derivative of the central boundary problem) were not computed. The data suggest nothing worse there than at the end of the extreme arc, but this was not tested.

## Experiment 2: the upper parts of orders 4 to 12 near the top of the K range

This part was computed by a second agent working from the same brief; its write-up follows unchanged except for the reproduce commands, which are merged below.

### What was asked and what was done

The strategy note (section 5, idea C) asks how fast the upper parts of the orders converge, near K_* = 32/729, to the scaled limit of BOUNDED_DEFICIT.md. If they converge slowly, the honest result is the bulk theorem plus a list of what remains. I computed the full upper part of every order from 4 to 12, both sign families, from the peak down to the level where the depth ε_n falls to 10⁻². I then mapped each upper part into the scaled variables of BOUNDED_DEFICIT.md, computed the limit, and measured the distance between them.

### Scaled variables and the limit (taken from the notes)

- **Level.** τ = b⁻² log(K_*/K), with b = 10/(3l(l+1) − 8) and l = n + 3 ([BOUNDED_DEFICIT.md](../../BOUNDED_DEFICIT.md), eq. (1)). Put ω̂ = (4τ/15)^{1/4} (section 3). Since log(K_*/K) ~ 15γ⁴/4 ([NEAR_EXTREMAL.md](../../NEAR_EXTREMAL.md) §1), ω̂² = lim γ²/b. The depth then tends to ε_∞(τ) = exp(−π ω̂) as n → ∞. This last step is my own derivation from the two notes.
- **Profile.** Each profile lives on the volume interval [−1, 1], with B = Q/b. The phase coordinate is y = −cos(π/T ∫dx/√B), with T = ∫dx/√B ([PHASE_COORDINATES.md](../../PHASE_COORDINATES.md) §1). The other variables are F = log(G/m_n)/b, U = log(G²P/(m_n³α))/b, v = √j F = hη + W and η = √(2l+1) P_l. The fast-mode amplitude is h = ⟨ηv⟩ (BOUNDED_DEFICIT §1).
- **Limit.** The limit is eqs. (17)–(25) of BOUNDED_DEFICIT:
  - B_xxxx = −κ B^{−3/2}, with κ = 16h²/π and T = π;
  - q'' = (q² − 1)/2 and z'' = qz, with z = z₀(Y + t q');
  - the fixed-level condition H(d₀, t) = π ω̂.

  At each τ > 15/4 the fiber is one regular circle with two affine (Kerr) vertices. Its two arcs are the two signs of h, which are the '+' and '−' families (sign of G'''(−1)). At τ = 15/4 the circle shrinks to the homogeneous seed, and below 15/4 it is empty. §5 says the whole limiting object is a disk with one critical point.
- **Other regimes.** Near the peak the relevant chart is the concave quadratic window of PHASE_COORDINATES.md: k ≥ −c_* l⁻⁴, i.e. τ ≲ τ_n + 0.09 c_*. For nγ → ∞ the relevant result is the oval (2) of NEAR_EXTREMAL.md. Neither is tested here.

### Method (my computation)

- **Formulation.** I used the fixed-interval form of ODD_PEAKS.md §1:
  - Q'' = 6G − 2, G''' = GW and QW' + 3Q'W = −10G'';
  - axis germs (g, u, a, e), in divided variables so that the Kerr germs (e = 0) stay regular;
  - each half shot from its own axis and glued at x = 0 (six equations);
  - the fiber is these six equations plus K = K_target, in eight unknowns.
- **Integrator.** Taylor series of degree 30 in double precision with exact Jacobians (forward-mode jets), with truncation-controlled steps. The first version used a fixed step and was wrong at large amplitude, because the radius of convergence shrinks there. That was caught by the consistency check K_right = K_left, and is fixed.
- **Fibers.** Each fiber is a pseudo-arclength continuation from the exact Kerr resonance at that level, which is the explicit affine profile with the mode condition solved for the tilt. It is followed until it closes. The odd peaks were found by maximizing K on the reflection-symmetric branch. The even peaks are the seeds, M_n = K_n (FINITE_EVEN.md); here this is only seen through the shrinking fibers.
- **Precision.** Double precision was enough everywhere. Near the top γ is small, so the instability gives a growth of at most 1/ε ≤ 100 over the whole profile, and about 10 on each half. No p_low-type correction was needed.

### Validation (my computation; [exp2_validation.txt](exp2_validation.txt))

| Check | Result |
|---|---|
| Census rows, orders 4 and 5, at the 4 highest census K levels (τ from 3.68 to 6.9), 8 random rows per level | 64 of 64 found on my independently traced fibers. P(0) agrees with p + p_low, and G, P at the right axis with the census, to ≤ 4.8·10⁻¹³ (typically 10⁻¹⁵). Order and sign match. |
| Odd peaks C_5, C_7, C_9, C_11 (ODD_PEAKS.md, quoted to 2·10⁻¹⁹) | Agree to relative 5·10⁻¹⁷, 7.9·10⁻¹⁶, 6.8·10⁻¹⁶ and 6.6·10⁻¹⁶ |
| Even peaks | Maximum of the Kerr resonance curve at the seed, K_n, consistent with M_n = K_n (FINITE_EVEN.md). This check is tautological for the Kerr curve; the non-Kerr fibers shrink to the seed. |
| Saved odd-peak centres (odd_peak_centres.txt), n = 1 to 13 | Glue with residual ≤ 8·10⁻¹⁶ |
| Taylor degree 20/30/40, step caps 0.8/l and 0.4/l, at a large-amplitude point | Residuals ≤ 4·10⁻¹⁵ |
| All 216 fibers (9 orders × 24 levels) | Close, with exactly two Kerr crossings. Order constant. K computed from the two axes agrees to ≤ 1.6·10⁻¹⁴. |

### Results

**Depths and peaks** ([exp2_peaks.csv](exp2_peaks.csv)):

| n | M_n | 15/4 − τ_peak | ε_n at the peak | τ where ε_n = 10⁻² | K there |
|---|---|---|---|---|---|
| 4 | K_4 = 0.0432730 | 0.092 | 0.113 | 60.7 | 0.0346 |
| 5 | 0.04352436523 | 0.074 | 0.102 | 52.5 | 0.0389 |
| 6 | K_6 | 0.060 | 0.093 | 47.0 | 0.0410 |
| 7 | 0.04373938470 | 0.050 | 0.087 | 42.9 | 0.0421 |
| 8 | K_8 | 0.042 | 0.082 | 39.9 | 0.0427 |
| 9 | 0.04381876731 | 0.036 | 0.078 | 37.4 | 0.0431 |
| 10 | K_10 | 0.031 | 0.075 | 35.4 | 0.0434 |
| 11 | 0.04385352630 | 0.027 | 0.072 | 33.8 | 0.0435 |
| 12 | K_12 | 0.024 | 0.070 | 32.4 | 0.0436 |

- **Peak offset.** The offset 15/4 − τ_peak is 0.6–0.7·n^{−1.3}, which is ∝ b_n^{0.93}, so essentially O(b_n).
- **Odd peaks.** l⁹ log(M_n/K_n) is 117.8, 129.2, 137.7 and 144.4 at n = 5, 7, 9, 11. Extrapolating in 1/l gives 179 (linear) or 193 (quadratic), against 21125/108 = 195.6 (HIGH_ORDERS.md eq. (1)). This is consistent with the note, with an O(1/l) approach.

**Distance to the limit** ([exp2_measures.csv](exp2_measures.csv), [exp2_fits.csv](exp2_fits.csv), [exp2_summary.txt](exp2_summary.txt), [figure_top.png](figure_top.png)). All measures are scaled; "rel" means relative to the limit at the same τ.

| n | worst rel. deviation of ρ_K, h₀, σ₀, e_K (4.5 ≤ τ ≤ τ(10⁻²)) | max R, τ ≥ 4 | max R, peak-aligned, all levels | max angle (see the correction below) |
|---|---|---|---|---|
| 4 | 7.8% | 0.36 | 0.29 | 23° |
| 6 | 5.1% | 0.23 | 0.16 | 21° |
| 8 | 3.5% | 0.16 | 0.09 | 20° |
| 10 | 2.6% | 0.12 | 0.065 | 20° |
| 12 | 2.0% | 0.09 | 0.056 | 19° |

The quantities in the table are defined as follows:
- ρ_K is the log slope ratio at the Kerr vertices.
- h₀ and σ₀ are the fast amplitude and the scaled axis slope where the two axis slopes are equal.
- e_K = (μ₊ − μ₋)/15 is the jump of U between the axes at the Kerr vertex, which is E₁ of eq. (25).
- R is the level error. Every point of the (|ρ|, |h|) quadrant lies on exactly one limiting circle (I checked that they are nested), at a level τ_∞(|ρ|, |h|). Then R = max over the fiber of |τ_∞ − τ|, divided by τ − 15/4.
- The angle is the largest angle between the fiber and the limiting level curves.
- *(Reviewer correction, after [the limit study](../depth-program-2026-12-17/limit/README.md), §5, finding 1: the angle column measures this experiment's polar-interpolated level chart, whose gradients were taken by finite differences, not the fibers. A direct C¹ comparison with the limit circle gives much smaller angles that decrease with n. They are at most 3.7° at every order for τ ≤ 20 and at most 2.7° at every level for n ≥ 8. The largest is 13.7°, at n = 4, τ = 60. The angle part of the topological criterion therefore holds with a wide margin.)*

**Fits** (n = 5 to 12):
- The single observables deviate as C·b_n^q with q ≈ 1.0–1.3, i.e. C·n^{−1.4 to −1.8}, with C ≈ 0.2–0.5 relative. This is an O(1/l²) correction.
- The level error at fixed τ falls only like n^{−0.7 to −1.1} (b^{0.5–0.8}), roughly O(1/l). It is dominated by a tilt of the arcs near equal slopes (an odd-in-ρ deformation of h), not by the Kerr vertices. *(Reviewer correction, after [the limit study](../depth-program-2026-12-17/limit/README.md), §5, finding 2: this slow rate belongs to R, not to the level error. R has an interpolation floor; at τ = 10 it stays near 0.025 from n = 8 on. The direct level error is the distance to the limit circle in the normalized plane times the certified margin, divided by τ − 15/4. It keeps falling, from 0.019 at n = 8 to about 0.006 at n = 16, like b^{1.15}. So the level error is O(1/l²), like the single observables. The two measures agree where R is large (0.111 against 0.110 at n = 4, τ = 4.5), so the n₁ values of the decision table below stand. With orders up to 16, the limit study finds the same values, except 16 rather than 12.5 for R ≤ 0.05 with peak alignment. Of the variables of BOUNDED_DEFICIT (12), only ξ = l·a converges like 1/l. The tilt described in the previous sentence was not re-examined.)*
- Worst observable deviation ≈ 0.53 n^{−1.31}.
- Max R over the upper part ≈ 3.6 n^{−1.45}, or 3.0 n^{−1.62} peak-aligned. These fall faster than at fixed τ because the upper part ends at smaller τ for larger n.

**Two non-uniformities:**
1. **Near the peak.** For 15/4 − τ_peak(n) ≲ τ − 15/4 ≲ 0.25, the finite circles are larger than the limit ones by O(1), because τ_peak(n) < 15/4 by about 0.6 b_n. Comparing at the peak-aligned level τ − τ_peak + 15/4 removes this: R stays ≤ 0.29 at every level for every order.
2. **At the deep end.** R grows with τ at fixed n, roughly linearly in log τ. In the deepest part, R ≈ 0.29 for n = 4 at τ = 61 and 0.09 for n = 12 at τ = 32. The finite-n phase length also drifts: T − π reaches 0.12 for n = 4 at τ = 60.

### Transversality margin and tolerance

- **Margin.** The limiting level function τ_∞ has exactly one critical point, the seed at 15/4. On the circle at level τ, min |∇τ_∞| in the plane normalized by the circle half-axes is 0.51 at τ = 4, 2.5 at 5, 13 at 10, 35 at 20 and 136 at 60, roughly 2(τ − 15/4).
- **Topological tolerance.** A finite fiber lies between the limiting circles at τ ∓ (τ − 15/4)/2 when R < 1/2. Those two circles enclose no critical point. If in addition the angle stays below 45°, the fiber is a radial graph over the limiting circle, i.e. one circle isotopic to it. In displacement terms, R < 1/2 means a fiber displaced by up to about 20–25% of the circle size.
- **Safety factor.** I treat R ≤ 0.1 (one fifth of the margin) as the working tolerance. The reason is that this test sees only a two-dimensional projection, (ρ, h), and only C⁰ level errors. A proof would need the error far inside the uniqueness ball of the implicit-function chart of BOUNDED_DEFICIT §4, whose radius is not computed anywhere.

### Decision

| Tolerance | n₁ (from the computed orders 4–12) | Fit prediction |
|---|---|---|
| R < 1/2 and angle < 45°, τ ≥ 4.0 (topological, no safety) | 4 (all orders pass; n ≥ 6 already from τ = 3.9) | – |
| R ≤ 0.25 | 6 (5 peak-aligned) | – |
| R ≤ 0.1 (safety factor 5) | 12 (8 peak-aligned) | 11.9 (8.1 peak-aligned) |
| R ≤ 0.05 | > 12 | 19 (12.5 peak-aligned) |
| observables within 2% | 12 | 12 |
| observables within 1% | > 12 | 21 |
| observables within 0.1% | > 12 | ≈ 120 |

**Verdict.** The stop rule's "slow convergence" does not hold in the topological sense. Every upper part from order 4 on already has the shape of the limiting circle family, with errors of a few per cent in the scaled observables and R ≤ 0.36 over the whole upper part above τ = 4. The convergence is algebraic but only moderately fast: O(b_n) ≈ O(1/l²) for single observables, and about O(1/l) for the level error at fixed τ as measured by R. *(Reviewer correction: the direct level error is also O(1/l²); see the note under the fits.)*

With the working tolerance R ≤ 0.1, the limit is within tolerance from **n₁ ≈ 12** (8 with peak alignment). That leaves **8 upper parts (orders 4–11)**, or 4 with peak alignment (orders 4–7), for a finite certified computation. If a perturbative proof needs 1% accuracy in the observables, n₁ ≈ 21, leaving 17 upper parts (orders 4–20). In all cases what is left is a short finite list, not an infinite tail. The near-peak window τ − 15/4 ≲ 0.25 must in addition be handed to the quadratic chart of PHASE_COORDINATES.md, whose constant c_* is not known numerically.

### What is reliable and what is not

**Reliable:**
- The solutions themselves: double precision, validated against the census and ODD_PEAKS.md to 10⁻¹³ to 10⁻¹⁶.
- The closure and single-circle structure of all 216 fibers.
- The peak data.
- The limiting circle, computed independently from eqs. (21)–(25). It joins the closed-form affine vertex of eq. (25) continuously.

**Not reliable, or not tested:**
- **The measure h.** It is a quadrature of my implementation of h = ⟨ηv⟩ (phase map, reference m_n, η = √(2l+1) P_l). A different but equivalent normalization of the fast mode would change the O(1/l) level-error measure, though not the slope or U observables.
- **The tolerance.** It is a judgement based on a two-dimensional projection. The rigorous chart radius is unknown. *(Reviewer correction, after [the tops study](../new-lines-2026-12-17/tops/README.md), §2 and §6 item 1: partly stale. The notes give explicit certified radii near the peaks: R₀ = 1/200 for odd n ≥ 197 (PHASE_CHART.md) and R = 0.019 for 13 ≤ n ≤ 196 (ODD_EXTEND.md). They also give a complete-fibre window, Δτ ≤ 10⁻⁵, at every order. These reach far less than this experiment's tolerance needs: the missing factor is about 3·10⁴ in Δτ, and capture, not the radius alone, is what limits it.)*
- **The fits.** They use n = 5 to 12 only. The rates are effective exponents and may drift.
- **What was not tested.**
  - Whether other components exist at these levels. I followed only the component through the Kerr vertices, or through the symmetric peak.
  - The near-peak quadratic chart.
  - Orders above 12.
  - The regime τ > 61.

### Contradictions with, and comments on, the strategy note

- **Resonance depths.** "Every order has depth between 0.04 and 0.16 at its own resonance" is wrong at the low end of the order range. The depth at the resonance is 0.333, 0.208, 0.158 and 0.130 at orders 0 to 3, and 0.113 to 0.070 at orders 4 to 12. It decreases to e^{−π} = 0.0432 (the note says 0.044). So the range 0.04–0.16 is right only from order 2 or 3 on. The values 0.11 at order four and 0.08 at order eight are right.
- **Accumulation at the top.** "The upper parts accumulate at the top" is confirmed: M_n and τ_peak increase to K_* and 15/4. In K, however, the upper parts are not thin. Depth ε_n > 10⁻² extends down to K = 0.0346 at order 4 and 0.0436 at order 12, i.e. τ from 32 to 61, well past the strategy's implicit picture of a corner near K_*. In scaled terms it is still a bounded window, so the whole of each upper part is inside the bounded-deficit regime. As n → ∞ the depth-10⁻² level tends to τ ≈ 17.3.
- **Order four at small K.** The strategy says order four sits at depth 2·10⁻³ at K = 0.02 and 5·10⁻³ at K = 0.03. These agree: I get 1.8·10⁻³ and 5.3·10⁻³.

## Findings that bear on the strategy note

1. **No degenerate zero, no shallow critical point** (computed). The note expected that a nearly degenerate zero of Φ might mark where a detached family is born. In the extreme regime there is none: the zero set is a single closed curve with margin ≥ 0.008 in Φ~, and the depth function has no critical point in the collar.
2. **"The ratio of the smallest gradient to the derivative of c predicts ε₀" is not normalization-invariant** (computed). B and ε₀ change by up to a factor of 20 between two natural normalizations, and they also depend on how c_n is extended off the order-n set. The invariant content is the graph property and the absence of critical points of the depth function. These were tested directly and agree with the criterion.
3. **The phase of UNIFORM_SHOT is not a usable depth between integers** (computed). It is a steep staircase. Idea A, point 3 ("statements for every real ε") needs a uniform phase such as the one built here, at a section inside the passage near E₊.
4. **c_n → c_∞ only like ε_n^{1/2}** (computed). At order four |log(c₄/c_∞)| is about 0.05 for K ≤ 0.02 but 0.25–1.1 for K ≥ 0.03. The note's picture "a modest ε₀ of 10⁻² would cover orders four and up over most of the angular range" holds up to K ≈ 0.035, not near K₄.
5. **The thinnest part of the collar is near the end of the extreme arc, towards the double end A_dbl** (computed). There |∇ε| is 10–25 times smaller than at A_hom and the curve bends sharply. It is not near the Kerr point A_hom.
6. **Depths at the resonance** (computed in Experiment 2; details in its last subsection). "Every order has depth between 0.04 and 0.16 at its own resonance" fails at orders 0 and 1 (0.33 and 0.21). The limit is e^{−π} = 0.0432, not 0.044. The values 0.11 at order 4 and 0.08 at order 8 are right.
7. **The upper parts are not thin in K** (computed in Experiment 2). Order four stays above depth 10⁻² down to K = 0.0346, i.e. τ ≈ 61. In scaled terms every upper part still lies inside the bounded-deficit regime.
8. **Depths quoted in the note are right** (checked). Order four at 3·10⁻⁴ (small K), 1.8·10⁻³ (K = 0.02) and 5.3·10⁻³ (K = 0.03) agree with the computation, as does the census ratio law: the gap ratios between orders 3, 4 and 5 match exp(−πγ/ω) to 2–3 digits at every level.

## Files

| file | content |
|---|---|
| `exp1_shoot.cpp` | the shot: axis germ, Taylor integrator, witness, real phase, variational equations (C++, declared `long double`, which is double precision on arm64) |
| `exp1_depth.py` | traces the stable curve, its gradient and the normal samples of the phase |
| `exp1_levels.py` | locates the order-n sets on every normal by bisection |
| `exp1_census.py`, `exp1_census.txt` | census validation |
| `exp1_analysis.py`, `exp1_tables.txt`, `exp1_decision.txt` | per-K tables, the decision table, `figure_depth.png` |
| `exp2_core.py`, `exp2_upper.py`, `exp2_limit.py`, `exp2_validate.py`, `exp2_analysis.py` | Experiment 2 (see their docstrings) |
| `exp2_validation.txt`, `exp2_peaks.csv`, `exp2_measures.csv`, `exp2_fits.csv`, `exp2_summary.txt`, `figure_top.png` | Experiment 2 outputs (the write-up is in this README) |

## Reproduce

Python 3.13 with NumPy, SciPy and Matplotlib (mpmath for Experiment 2), and clang++ (C++20). Run from this folder. SCRATCH is any folder outside the repository; the compiled library and the bulk data (about 60 MB) go there. Experiment 2 takes its scratch folder from the environment variable EXP2_SCRATCH. If no scratch folder is given, the scripts write to `./exp1_scratch` and `./exp2_scratch`, which must not be committed.

~~~sh
python3 -B exp1_depth.py SCRATCH 14      # stable curves and normal samples, 13 levels: about 4 min on 14 processes
python3 -B exp1_levels.py SCRATCH 14     # order-n sets, about 2 min
python3 -B exp1_census.py SCRATCH 13     # census validation, about 3 min
python3 -B exp1_analysis.py SCRATCH      # tables and figure_depth.png, about 1 min
EXP1_TUBE=0.8 EXP1_DECISION=SCRATCH/decision_tube08.txt EXP1_TABLES=SCRATCH/tables_tube08.txt \
  EXP1_FIGURE=SCRATCH/fig_tube08.png python3 -B exp1_analysis.py SCRATCH   # larger tube

export EXP2_SCRATCH=SCRATCH
python3 -B exp2_core.py                  # self-test, compiles the shooter
python3 -B exp2_upper.py --jobs 7        # all fibers, about 6 min on 7 processes
python3 -B exp2_validate.py > exp2_validation.txt
python3 -B exp2_analysis.py              # tables, fits, figure_top.png, about 3 min
~~~
