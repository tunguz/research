# PC-3461 · New lines, 17 December 2026: is there a phase that is monotone along rays from c(K)?

The question. In the radial chart of the [hand-over study](../../depth-program-2026-12-17/handover/README.md) every order n with K < K_n (that README said K ≤ K_n until corrected; see §7, finding 2) met every ray from the lower homogeneous point c(K) exactly once, at 31 levels, but only the integer levels I = n + 1 were tested. If one smooth phase Θ, with the order sets as its integer level sets, is strictly increasing along every ray at **all** real levels, then "each order crosses each ray once" is one statement for all orders at once, and it could be proved by enclosing ∂_rΘ on boxes. This folder measures ∂_rΘ.

Everything is **FLOATING POINT** (double precision; see finding 1 in §7), except where a WRITTEN ARGUMENT is stated. Nothing is CERTIFIED.

Notation: PROJECT is the PC-3461 folder, SCRATCH the scratch folder of the runs (§9). Scaled coordinates (μ, ν) are those of the hand-over study: F = log g = F₀ + γ^{3/2}ν, U = log g²p = U₀ + γ²μ. Rays are straight in A = (log g, log p) and in (μ, ν) alike, so monotonicity along rays does not depend on this choice; the frame only fixes the unit of length and the angular parametrization. R(α) is the distance from the centre to the stable curve along the ray of angle α, ρ = r/R.

## 1. Verdict

**No phase can be strictly monotone along every ray from c(K) at every real level, for every K. A slightly weaker statement holds with a wide margin, and it is exactly what the integer statement needs.**

1. **The obstruction is intrinsic** (WRITTEN ARGUMENT, confirmed in floating point).
   - At every resonance K_n, c(K_n) lies on the order-n set: Θ(c(K_n)) = n + 1 for any valid phase (explicit Jacobi formula, §4.1; the shooter gives n + 1 to 10⁻⁹ for n = 0–11).
   - For **odd n** that set is a regular curve through c(K_n) (BIFURCATION.md; ODD_PEAKS.md: the odd branch peaks at C_n > K_n). So every phase with these integer levels takes values below Θ(c) arbitrarily close to c, and decreases along some ray from c.
     - Measured for this phase: ∇Θ(c(K_n)) ≠ 0 at every odd resonance (0.108, 0.068, 0.046, 0.034, 0.026, 0.021 at n = 1, 3, …, 11, scaled units).
     - At every even resonance it vanishes (≤ 7·10⁻⁹), where the order-n set collapses onto c.
   - In the **odd windows (K_n, C_n]** the order-n set is a small closed curve that does not surround c(K). Rays from c(K) cross it twice or not at all, so even the integer statement fails there. Observed at K = 0.0384857 ∈ (K₁, C₁): 156 of 420 rays cross the order-1 level twice.
2. **For the phase used here** (§2), ∇Θ(c(K)) ≠ 0 at every grid level except near the even resonances. So close to c, Θ dips below Θ(c) on 42–55 % of the rays.
   - The dip is shallow: at most 9.3·10⁻³ in phase.
   - The minimiser c* of Θ lies within 0–11 % of the mean radius from c.
   - The Hessian at c is positive definite at all 428 K values scanned.
3. **What holds** (FLOATING POINT) is the **superlevel statement**

   S(K): along every ray from c(K), ∂_rΘ > 0 at every point where Θ > Θ(c(K)).

   - On the fixed samples (420 rays for f = ½ and 220 for f = 0.6, about 170 points each) it holds at all 21 levels for the variant f = 0.6, and at every level with K ≥ 0.005 for f = ½ (one ray grazing A_dbl excepted, item 5). The minimum normalized margin η (§2.3) over levels at or above the lowest order present is 0.074–0.16 per level.
   - Margins by region:
     - η ≥ 0.15 more than 0.3 rad from the A_dbl direction (K ≥ 0.005);
     - at the stable curve ∂_rΘ·(R − r) lies in the explicit band [1/λ, λ]·ω/(πγ) with 1/λ = ω/√(10m) ≥ 0.61 (§4.2);
     - below the lowest order the bowl ratio stays ≥ 0.52 (it is 1 for an exact quadratic bowl).
   - S(K) implies that every level above Θ(c(K)) meets every ray exactly once. Every order n with K < K_n is such a level. **This is the single statement for all orders at once.** It needs no centre other than c(K), and it excludes only the odd windows, where item 1 forbids any radial statement from c(K). *(Reviewer correction, after [the small-K study](../small-k/README.md), §6 and §8 item 3: S(K) fails in the A_dbl tongue. In windows of ray angle 10⁻⁷–10⁻⁴ rad wide, at K = 10⁻³, 0.004, 0.01, 0.03 and as K → 0, a ray crosses an order set three times. The order set is one closed curve folded into an S relative to the rays, not a detached family. These windows are narrower than this study's rays could resolve. The reviewer recounted two windows with separate code. [The critical-value study](../critical-values/README.md) gives a certificate that needs no radial chart and is not affected: an S-fold relative to rays is not a critical point.)*
4. **The integer levels.**
   - About 2·10⁵ crossings of Θ = n + 1 were located (depth ≥ 10⁻⁶, all levels outside the odd window). Not one has ∂_rΘ ≤ 0, and no level is crossed twice on a ray.
   - The normalized margin at the crossings is at least 0.086 at every K ≥ 0.005, typically 0.4–0.8. The minimum is the order-1 set just below K₁ (K = 0.0384), where that set passes 0.19R from c.
   - At K ≤ 10⁻³ the three-point margin is undefined on a few rays next to the G ≥ 1 sliver (§5.3).
   - Crossings that the fixed samples could not resolve (rays grazing A_dbl) were re-sampled adaptively (§5.2). There, too, every level is crossed exactly once.
5. **Where it fails at non-integer levels**, apart from the intrinsic dip (§5):
   - (a) f = ½ only, K ≤ 10⁻³: a reversal of at most 0.022 in Θ at Θ ≈ 2.2, ρ ≈ 0.92–0.97, on 70 and 30 of the 420 rays. f = 0.6 removes it.
   - (b) Both variants: isolated reversals of 0.002–0.03 between integer levels, on single rays within 3·10⁻³ rad of the A_dbl direction, at K ≤ 0.03.
   - (c) For K ≤ 0.005: a sliver next to A_dbl (area ≤ 6·10⁻⁴ of the region) where the shots overshoot G = 1. It lies outside UNIFORM_SHOT's domain; part of it reaches G ≥ 5/4, where the phase is not continued. The order-1 to order-3 levels are crossed in a thin layer beside it.
   - (d) At γ = 0.06 next to A_dbl, the double-precision input limits resolution: Θ moves by 0.02–0.06 per representable A.

   None of these touches an integer level. *(Reviewer correction, after [the small-K study](../small-k/README.md), §8 item 3: false for (b). The isolated reversals next to A_dbl are dips that slide through the values of Θ as the ray angle changes. In narrow windows next to the sampled rays they straddle an integer, and those rays cross that order three times. See the note under item 3.)*
6. **From the minimiser c*(K)** Θ is monotone at all levels on every sampled ray at every K ≥ 0.005, the odd window included. That answers "a different centre". But c* depends on the phase convention, and any other centre brings a dip back, so the superlevel statement from c(K) is the better target.
7. **Ends.** Both are explicit (§4):
   - at c(K) the phase is a Jacobi-function expression, and the quadratic model of ∂_rΘ holds to about 10⁻³ for ρ < 10⁻² (median; 6·10⁻³ at worst);
   - at the stable curve the slope tends to (ω/πγ)/(R − r) up to a periodic ripple inside the explicit band [1/λ, λ], and its average over a unit of phase is 1 to 2·10⁻⁴.

   A proof can therefore treat both ends analytically and the bulk by computation.
8. **Cost** (§6).
   - The bulk (ρ ≥ 0.05, depth ≥ 10⁻³, K from 10⁻⁴ to γ = 0.06) needs about 2·10⁵ boxes in (r, angle, K).
   - At the collar study's nominal rate for validated box-shots, that is a few core-hours. With a realistic wrapping allowance of 10–100 and the extension down to depth 10⁻⁸, it is 30–600 core-hours in C++, and 10–50 times more with arb in Python.
   - The validated shooter with the derivative of Θ does not exist yet (1–2 weeks).
   - The A_dbl corner and the corner K → K_* are not covered by boxes.

## 2. The phase

### 2.1 Definition

Write the shot in the variables of [UNIFORM_SHOT.md](../../../UNIFORM_SHOT.md) (6), X = (r, G, A, u, v), and its mode y = (u, v), which solves y′ = M(s)y with M = [[r, −G], [10, −3r/2]]. Three sections are used: s₊ where r = +32 after the left axis, the cut s_cut where r = −32, and the **mid-section**

  s_m = s₊ + f·(s_cut − s₊),  f = ½ (the main choice; f = 0.6 is tested as a variant).

At s_m two directions are compared:

- the left divided mode (u, v)/d₀, with its angle θ_L lifted continuously from the axis, as in UNIFORM_SHOT (7);
- the regular right direction (32, h_R) at the cut, carried back to s_m by the mode equation step by step, with its angle φ_R lifted continuously from arctan(h_R/32).

The angles are read in the frame ξ = T⁻¹y with T⁻¹ = [[1, −a/10], [0, c/10]], a = 5r(s_m)/4 and c = √(10 G(s_m)). Up to a positive factor, ξ is the pair (Y′, cY) for the Liouville form Y = q^{1/2}v, Y″ + VY = 0 of UNIFORM_SHOT §4, so the angle is a Prüfer angle of W (v = −q³W). The phase is

  Θ = (ĝ(θ_L(s_m)) − ĝ(φ_R(s_m)))/π,

with ĝ the lift of the angle map induced by T⁻¹ (orientation preserving).

**Integer levels (WRITTEN ARGUMENT).** θ_L and φ_R are lifted angles of two solutions of the same projective flow θ′ = 10cos²θ − (5/2)r sinθ cosθ + G sin²θ. Their difference is a multiple of π at one s exactly when the two solutions are parallel, and then at every s; so it never crosses a multiple of π, and ⌊(θ_L − φ_R)/π⌋ does not depend on the section. At the cut it is UNIFORM_SHOT's I. A lifted orientation-preserving circle map commutes with +π, so ĝ keeps the integer part. Hence ⌊Θ⌋ = ⌊I⌋ and {Θ = n + 1} = {I = n + 1}: the order-n set. Checked in floating point on all 1.75·10⁶ samples of the c(K) runs: ⌊Θ⌋ = ⌊I⌋, and the raw difference ΘR stays within 1 of I.

**Symmetry (WRITTEN ARGUMENT).** Reflection x → −x maps the section r = +32 to r = −32, r to −r and v to −v. For f = ½ the mid-section, the frame and the two directions are exchanged, so on the affine family Θ(t) = Θ(−t). In particular the derivative of Θ along the affine locus d₀ = 0 vanishes at c(K). Observed: 10⁻¹¹–10⁻⁶, the finite-difference floor.

**Domain.** UNIFORM_SHOT's domain requires 0 < G < 1 on the middle segment. At small K a few return-side shots inside the stable curve overshoot G = 1 before the cut (§5.3). The shooter continues the phase through 1 ≤ G < 5/4; no complete solution has G ≥ 1, so no integer level lies there (none was found).

### 2.2 Why this phase, and not the others

| phase | definition | behaviour along rays from c(K) (f = ½ data, 420 rays per level) |
|---|---|---|
| I of UNIFORM_SHOT (7) | angles compared at the cut r = −32 | a staircase: every sample of every ray has its fractional part within 0.02 of the plateau value (0.53 at K = 0.02); between samples it decreases by about 10⁻⁵ on 93–100 % of the rays |
| I_mid of Experiment 1 | angles compared at the exit section near E₊; UNIFORM_SHOT's I for shots that reach the cut first | decreases on 38–100 % of the rays (typically 60–90 %) |
| Θ in the raw (u, v) angles | as Θ, no frame | decreases on 28–38 % of the rays at K ≤ 0.01, at most 0.5 % at K = 0.015–0.025, none above |
| Θ in the frozen conformal frame, c² = 10G − a² | conformal at E₊ and at the centre, but degenerate where 10G < (5r/4)² | decreases on 35 % of the rays at K = 10⁻⁴, where c² < 0 at the mid-section of some shots; none at K ≥ 10⁻³ |
| **Θ (this study)** | mid-section, Prüfer frame c² = 10G | decreases on 14.5 % and 5 % of the rays at K = 10⁻⁴ and 10⁻³ (§5.1), none at K ≥ 0.005 |

Data: [rp_compare.txt](rp_compare.txt). The section matters more than the frame: at the cut the singular right mode dominates by about 10⁹ (the reason for the staircase), at the mid-section neither mode dominates. The Prüfer frame is never degenerate. The price is a bounded ripple at the deep end (§4.2), which the conformal frame would not have.

The shooter is [rp_shoot.cpp](rp_shoot.cpp), derived from Experiment 1's exp1_shoot.cpp (same axis germ, Taylor integrator of order 28, right-end ratio h_R and side witness). It also returns I, I_mid and Θ in the two other frames. A shot costs 0.1–10 ms.

### 2.3 What was measured

[rp_rays.py](rp_rays.py), per level:

- **Levels.** 21: K = 10⁻⁴, 10⁻³, 0.005, 0.01, 0.015, 0.02, 0.025, 0.03, 0.034, 0.037, 0.0384, 0.0384857, 0.0395, 0.041, 0.0425, 0.0433, 0.0436 and γ = 0.17, 0.15, 0.10, 0.06 (K_* − K = 1.4·10⁻⁴ … 2.3·10⁻⁶). K = 0.0384857 lies in the odd window (K₁, C₁) = (0.0384798, 0.0384916) on purpose.
- **Rays.** 360 at uniform angles in the scaled plane, plus 60 clustered on the direction of the double end A_dbl (angular offsets 10⁻⁴ … 0.25 rad). R(α) by a scan and 64 bisections on the witness side; 6 further points beyond R test that the ray does not re-enter the return side (it never did: the stable curve is star-shaped from c(K) at all 21 levels, including K < 0.03, which the hand-over study did not cover).
- **Samples.** About 150–200 per ray: 12 log-spaced in ρ from 10⁻⁴ to 0.05, 91 linear in ρ from 0.05 to 0.95, then 4 per decade in 1 − ρ down to depth ε = e^{−πγΘ/ω} = 10⁻⁹.
- **Derivative.** ∂_rΘ by central differences with steps h and h/2, h = 10⁻²·min(r, R − r, 0.05R), Richardson-extrapolated; the error estimate |D_h − D_{h/2}| is below 10⁻³ of the value except on rays grazing A_dbl (§5.2), where such samples are flagged as unresolved and re-examined without derivatives ([rp_dbl.py](rp_dbl.py)).
- **Integer levels.** Every crossing of Θ = n + 1 with depth ≥ 10⁻⁶ located by regula falsi, with ∂_rΘ there, and the number of crossings per ray from the sample brackets.
- **Other centre.** The minimiser c*(K) of Θ (Newton on the finite-difference gradient), with 120 + 30 rays.
- **Variant.** f = 0.6, 180 + 40 rays.

**Normalized margin.** For a sample with Θ ∈ [k, k + 1), let Δ be the length along the ray of that unit phase step, between the crossings of the levels k and k + 1 (the centre stands in for the lower crossing in the step [Θ_c, first integer)). Then

  η = ∂_rΘ · Δ,

the local slope over the mean slope of its unit step. η = 1 for a phase that grows uniformly between consecutive orders. It has no units and is comparable across depth and K. Below the lowest order present, where η must vanish at the centre, I also report the **bowl ratio** β = r∂_rΘ/(2(Θ − Θ_c)), which is 1 for a quadratic bowl and at least ½ wherever the quadratic model at c holds and Θ > Θ_c.

## 3. Results

### 3.1 Margin table

Centre c(K), f = ½ unless stated. Data: [rp_margins_f0.50.txt](rp_margins_f0.50.txt), [rp_margins_f0.60.txt](rp_margins_f0.60.txt), [rp_integer_f0.50.txt](rp_integer_f0.50.txt).

Columns:
- Θ_c = Θ(c(K)); N = ⌊Θ_c⌋, so N + 1 is the lowest order level above Θ_c.
- ‖∇Θ(c)‖ is in scaled units. "dip" = ½gᵀH⁻¹g, the depth of Θ below Θ_c at c*.
- "rays with a decrease": the share of the 420 rays on which ∂_rΘ ≤ 0 somewhere (the dip). "of which above Θ_c": the number of rays on which it happens at a level above Θ_c, i.e. a failure of S(K).
- η is the normalized margin of §2.3, minimum over all resolved samples at levels ≥ N + 1 and, separately, in the bulk (ρ ≥ 0.1, depth ≥ 10⁻³).
- η at integer crossings: ∂_rΘ·(r_{n+2} − r_n)/2. β is the bowl ratio below the lowest order.
- The c* column is from 150 rays, the f = 0.6 column from 220.

| K | γ | Θ_c | N | ‖∇Θ(c)‖ | dip | ‖c*−c‖/R̄ | rays with a decrease | of which above Θ_c | η (levels ≥ N+1) | η (bulk) | η (integer crossings) | β (below N+1) | c*: rays with a decrease; η | f = 0.6: rays decreasing above Θ_c; η |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0.0001 | 0.707 | 0.1737 | 0 | 0.029 | 0.0048 | 0.053 | 44 % | 70 | -0.12 | -0.12 | – | 0.54 | 17 %; -0.12 | 0; 0.16 |
| 0.001 | 0.703 | 0.2769 | 0 | 0.049 | 0.0074 | 0.076 | 44 % | 30 | -0.016 | -0.016 | – | 0.52 | 5 %; -0.016 | 0; 0.12 |
| 0.005 | 0.685 | 0.4171 | 0 | 0.073 | 0.0095 | 0.1 | 44 % | 0 | 0.082 | 0.11 | 0.57 | 0.52 | 0 %; 0.11 | 0; 0.091 |
| 0.01 | 0.661 | 0.5288 | 0 | 0.084 | 0.0091 | 0.11 | 44 % | 1 | -0.17 | 0.14 | 0.42 | 0.52 | 0 %; 0.011 | 0; 0.15 |
| 0.015 | 0.635 | 0.6340 | 0 | 0.083 | 0.0069 | 0.097 | 44 % | 0 | 0.11 | 0.14 | 0.4 | 0.52 | 0 %; 0.14 | 0; 0.084 |
| 0.02 | 0.605 | 0.7503 | 0 | 0.068 | 0.0035 | 0.066 | 45 % | 0 | 0.081 | 0.081 | 0.42 | 0.53 | 0 %; 0.11 | 0; 0.1 |
| 0.025 | 0.571 | 0.8958 | 0 | 0.031 | 0.00058 | 0.023 | 45 % | 0 | 0.12 | 0.13 | 0.2 | 0.62 | 0 %; 0.13 | 0; 0.12 |
| 0.03 | 0.529 | 1.1050 | 1 | 0.029 | 0.00036 | 0.015 | 55 % | 0 | 0.1 | 0.19 | 0.51 | 0.66 | 0 %; 0.14 | 0; 0.12 |
| 0.034 | 0.486 | 1.3794 | 1 | 0.063 | 0.0012 | 0.019 | 55 % | 0 | 0.092 | 0.24 | 0.53 | 0.58 | 0 %; 0.15 | 0; 0.074 |
| 0.037 | 0.445 | 1.7338 | 1 | 0.017 | 6.5e-05 | 0.004 | 46 % | 0 | 0.11 | 0.22 | 0.46 | 0.86 | 0 %; 0.12 | 0; 0.11 |
| 0.0384 | 0.421 | 1.9835 | 1 | 0.1 | 0.0022 | 0.02 | 46 % | 0 | 0.11 | 0.12 | 0.086 | 0.57 | 0 %; 0.12 | 0; 0.12 |
| 0.0384857 | 0.419 | 2.0012 | 2 | 0.11 | 0.0025 | 0.021 | 46 % | 0 | 0.13 | 0.14 | 0.49 | 0.56 | 0 %; 0.041 | 0; 0.1 |
| 0.0395 | 0.399 | 2.2382 | 2 | 0.15 | 0.0046 | 0.028 | 46 % | 0 | 0.092 | 0.092 | 0.52 | 0.53 | 0 %; 0.16 | 0; 0.16 |
| 0.041 | 0.360 | 2.7189 | 2 | 0.068 | 0.0009 | 0.012 | 46 % | 0 | 0.16 | 0.22 | 0.51 | 0.6 | 0 %; 0.2 | 0; 0.14 |
| 0.0425 | 0.301 | 3.6713 | 3 | 0.026 | 9.9e-05 | 0.004 | 46 % | 0 | 0.086 | 0.23 | 0.63 | 0.8 | 0 %; 0.13 | 0; 0.079 |
| 0.0433 | 0.244 | 5.0788 | 5 | 0.0076 | 6.9e-06 | 0.001 | 46 % | 0 | 0.088 | 0.15 | 0.65 | 0.93 | 0 %; 0.1 | 0; 0.1 |
| 0.0436 | 0.205 | 6.4899 | 6 | 0.052 | 0.00026 | 0.005 | 47 % | 0 | 0.092 | 0.21 | 0.72 | 0.7 | 0 %; 0.11 | 0; 0.09 |
| 0.04375647983 | 0.170 | 8.3057 | 8 | 0.039 | 0.00012 | 0.003 | 47 % | 0 | 0.13 | 0.18 | 0.74 | 0.76 | 0 %; 0.17 | 0; 0.13 |
| 0.04381156477 | 0.150 | 9.7253 | 9 | 0.008 | 4.4e-06 | 0.001 | 45 % | 0 | 0.11 | 0.17 | 0.57 | 0.95 | 0 %; 0.16 | 0; 0.17 |
| 0.04387921087 | 0.100 | 15.7939 | 15 | 0.0088 | 3.5e-06 | 0 | 44 % | 0 | 0.13 | 0.18 | 0.47 | 0.95 | 0 %; 0.19 | 0; 0.21 |
| 0.0438936107 | 0.060 | 27.9513 | 27 | 0.0064 | 1.1e-06 | 0 | 42 % | 0 | 0.12 | 0.23 | 0.21 | 0.97 | 0 %; 0.13 | 0; 0.1 |

Notes:
- A negative η marks a decrease: the bulk reversal at K ≤ 10⁻³, and at K = 0.01 one ray 0.003 rad from A_dbl (re-sampled in §5.2: a reversal of 0.004).
- "–" at K ≤ 10⁻³ in the integer column: some crossings next to the G ≥ 1 sliver (§5.3) are out of order on rays grazing A_dbl, so the three-point margin is not defined there.
- At K = 0.0384857 (odd window) the integer column excludes the order-1 level, which is crossed twice on 156 rays from c (once on every ray from c*).
- The η of the c* column at K = 0.01 (0.011) and 0.0384857 (0.041) are a ray grazing A_dbl and the small order-1 circle around c*.

### 3.2 Where the margin is thinnest

![radial phase](figure_radial_phase.png)

**Panel (a).**
- The minimum of η over levels ≥ N + 1 per level, from c (f = ½ and 0.6) and from c*, and the minimum at the integer crossings.
- Crosses mark levels with a decrease.

**Panel (b).** The gradient of Θ at c(K) across the affine locus (blue) and the dip depth (red) against K, with the resonances (green even, magenta odd). The gradient vanishes at every even K_n and once more between consecutive even resonances (a zero that depends on the convention). It does not vanish at the odd K_n.

**Panels (c)–(f).**
- Every resolved sample in the scaled plane, coloured by log₁₀η, at K = 10⁻⁴, 0.02, 0.0436 and γ = 0.10.
- Grey: ∂_rΘ ≤ 0 (the dip around c, and at K = 10⁻⁴ the bulk band of §5.1).
- Marks: star, the minimum over levels ≥ N + 1; +, c(K); ×, c*; red square, A_dbl; red dot, A_hom.

**In words** ([rp_margins_f0.50.txt](rp_margins_f0.50.txt), "where" lines; split by sector: [rp_sectors.txt](rp_sectors.txt)):
1. **At the centre**, η → 0 as Θ → Θ_c. This is intrinsic: Θ_c is the bottom of the bowl (or the rim of the dip). The bowl ratio β ≥ 0.52 is the meaningful margin there.
2. **On rays aimed at A_dbl, near the stable curve**, η is 0.08–0.16 at every level. This is the thinnest place above the lowest order. Away from the A_dbl sector (more than 0.3 rad), the bulk minimum is 0.15–0.61 and the deep minimum 0.30–0.75.
3. **For the lowest order present when K is just below a resonance**: η_int = 0.086 at K = 0.0384 (order 1; 8·10⁻⁵ below K₁, where 2 − Θ_c = 0.017), where the order-1 set passes 0.19R from c. As K → K_n⁻ this margin tends to 0 intrinsically (the order set shrinks to c or passes through it), while β stays ≥ ½.
4. **In the bulk, away from A_dbl**, the minimum usually sits at the crossing of the lowest order (ρ ≈ 0.3–0.7). Deeper orders have η between 0.4 and 1.3, and η → [1/λ, λ]-modulated values at the curve.
5. **Near K_***, in scaled coordinates, nothing degenerates. η stays at 0.1–0.2 down to γ = 0.06, and the dip shrinks (‖c* − c‖ < 10⁻³R̄ for γ ≤ 0.15).

## 4. The two ends

### 4.1 The centre c(K)

**Θ(c(K)) is explicit** (WRITTEN ARGUMENT for the formula, FLOATING POINT check).
- At c(K) the profile is the constant G ≡ m₋, with Q = (1 − ξ²)/(4b), b = 1 − 3m₋ and x = (1 + ξ)/(2b).
- The mode equation becomes the Jacobi equation ((1 − ξ²)⁴W′)′ = −(ν(ν + 7))(1 − ξ²)³W with ν(ν + 7) + 28/3 = 10/(3b), as in BIFURCATION.md at t = 0.
- The left-regular mode is W = ₂F₁(−ν, ν + 7; 4; (1 + ξ)/2).
- At the midpoint ξ = 0 (where r = 0, so a = 0) the Prüfer frame gives the line angle ψ = arg(√b W′(0) + i√(10m₋) W(0)). The right direction is its mirror image, so

  Θ(c(K)) ≡ 2ψ/π (mod 1),

  with the integer part fixed by continuity and Θ(c(K_n)) = n + 1.

The formula and the shooter agree to 6.6·10⁻¹¹ at all 428 K values of [rp_centre_f0.50.txt](rp_centre_f0.50.txt). Θ(c(K)) is increasing in K, so "n + 1 > Θ(c(K))" is the same as "K < K_n".

**The local model.** Θ(c + re) = Θ_c + r g·e + ½r² eᵀHe + O(r³).
- g is the gradient across the affine locus. By the reflection symmetry its component along the locus vanishes (observed ≤ 10⁻⁸).
- g = 0 at the even resonances and ≠ 0 at the odd ones (§1).
- H is positive definite at every K scanned. Its smaller eigenvalue grows from 2.7·10⁻³ at K = 10⁻⁴ to 0.46 at K₁₁ (scaled units).
- Along every ray the sampled ∂_rΘ agrees with g·e + r eᵀHe:

  | ρ = r/R | worst median relative error over the 21 levels | worst max |
  |---|---|---|
  | 10⁻³–3·10⁻³ | 4·10⁻⁴ | 3·10⁻³ |
  | 3·10⁻³–10⁻² | 1.4·10⁻³ | 6·10⁻³ |
  | 10⁻²–2·10⁻² | 5·10⁻³ | 1.7·10⁻² |

  ([rp_ends_f0.50.txt](rp_ends_f0.50.txt), "centre" lines; the bin below 10⁻³ is limited by the finite-difference step at γ = 0.06.)

So near c the statement S(K) follows from three ingredients: g, H, and a bound on the third derivative over a disk of radius about 0.02R.
- Where g·e ≥ 0, ∂_rΘ ≥ r eᵀHe − O(r²) > 0.
- Where g·e < 0, Θ > Θ_c forces r > 2|g·e|/eᵀHe, and there ∂_rΘ ≥ |g·e| − O(r²).

g and H come from first- and second-order variational equations along the explicit constant profile. This is a small, explicit computation. *(Reviewer note, after [the tops study](../tops/README.md), §3.2 and §6 item 2: at the resonances no variational equations are needed. There g = −Θ_c′(K_n)∇κ_n(0) and, at even n, H = −Θ_c′(K_n)∇²κ_n(0), from exact sheet data and the slope of the Jacobi formula. These reproduce this study's finite-difference values at n = 0–11. Away from the resonances g and H depend on the convention, and the variational route stands.)*

### 4.2 The stable curve

**Prediction** (WRITTEN ARGUMENT, heuristic at the level of the leading term).
- A shot at depth ε spends a time (1/γ)log(1/ε) + O(1) near E₊, where the mode rotates at rate ω.
- With f = ½ the mid-section lies in the middle of that passage. Through the passage the left angle advances by ω·δT/2, and the right angle, carried back, recedes by ω·δT/2. So their mean is stationary and their difference grows at rate ω.
- In the conformal frame of E₊ (frame 0 of the shooter) the measured difference is therefore exactly linear: ∂_uΘ → ω/(πγ), with u = log 1/(R − r).
- The Prüfer frame used for Θ differs from the conformal frame at E₊ by diag(1, λ), λ = √(10m)/ω. This turns the linear growth into a monotone one with a periodic ripple:

  ∂_uΘ ∈ [1/λ, λ]·ω/(πγ), with average ω/(πγ) over each unit of Θ.

- For f ≠ ½ the mean rotates slowly. The band is the same, since the slope is a convex combination f·ĝ′ + (1 − f)·ĝ′.

**Check** ([rp_deepend_f0.50.txt](rp_deepend_f0.50.txt): 16 rays per level, 20 samples per decade down to 1 − ρ = 10⁻¹¹, central differences in u).

| K | γ | band [1/λ, λ] | S₁ = ∂_uΘ/(ω/πγ) at depth 10⁻⁹–10⁻⁸ | mean of S₁ over a unit of Θ, depth ~10⁻⁹ | frame 0: max \|S₀ − 1\| at depth 10⁻³–10⁻², 10⁻⁶–10⁻⁵, 10⁻¹⁰–10⁻⁹ |
|---|---|---|---|---|---|
| 0.0001 | 0.707 | [0.6128, 1.6319] | [0.6686, 1.6055] | 0.9998 – 1.0002 | 3, 0.09, 0.03 |
| 0.001 | 0.703 | [0.6165, 1.6221] | [0.6336, 1.5931] | 0.9998 – 1.0001 | 0.6, 0.06, 0.01 |
| 0.005 | 0.685 | [0.6333, 1.5790] | [0.6341, 1.5833] | 0.9998 – 1.0002 | 0.2, 0.04, 0.006 |
| 0.01 | 0.661 | [0.6555, 1.5256] | [0.6566, 1.5110] | 0.9999 – 1.0001 | 0.2, 0.04, 0.006 |
| 0.015 | 0.635 | [0.6793, 1.4721] | [0.6837, 1.4463] | 0.9999 – 1.0001 | 0.2, 0.05, 0.004 |
| 0.02 | 0.605 | [0.7053, 1.4178] | [0.7078, 1.4102] | 0.9999 – 1.0001 | 0.1, 0.03, 0.004 |
| 0.025 | 0.571 | [0.7345, 1.3615] | [0.7359, 1.3591] | 0.9999 – 1.0001 | 0.1, 0.04, 0.003 |
| 0.03 | 0.529 | [0.7683, 1.3015] | [0.7705, 1.2916] | 0.9999 – 1.0001 | 0.1, 0.03, 0.003 |
| 0.034 | 0.486 | [0.8008, 1.2487] | [0.8034, 1.2468] | 0.9999 – 1.0001 | 0.1, 0.02, 0.002 |
| 0.037 | 0.445 | [0.8307, 1.2039] | [0.8316, 1.2043] | 0.9999 – 1.0001 | 0.05, 0.02, 0.002 |
| 0.0384 | 0.421 | [0.8472, 1.1804] | [0.8487, 1.1804] | 0.9998 – 1.0001 | 0.04, 0.02, 0.003 |
| 0.0395 | 0.399 | [0.8620, 1.1601] | [0.8620, 1.1559] | 0.9999 – 1.0001 | 0.03, 0.01, 0.003 |
| 0.041 | 0.360 | [0.8861, 1.1286] | [0.8864, 1.1242] | 0.9998 – 1.0001 | 0.06, 0.01, 0.003 |
| 0.0425 | 0.301 | [0.9190, 1.0882] | [0.9191, 1.0876] | 0.9998 – 1.0001 | 0.03, 0.009, 0.003 |
| 0.0433 | 0.244 | [0.9460, 1.0571] | [0.9461, 1.0559] | 0.9997 – 1.0003 | 0.03, 0.007, 0.004 |
| 0.0436 | 0.205 | [0.9615, 1.0401] | [0.9619, 1.0401] | 0.9995 – 1.0004 | 0.01, 0.005, 0.007 |
| 0.04375647983 | 0.170 | [0.9733, 1.0274] | [0.9737, 1.0275] | 0.9994 – 1.0005 | 0.01, 0.004, 0.008 |
| 0.04381156477 | 0.150 | [0.9792, 1.0213] | [0.9792, 1.0212] | 0.9991 – 1.0008 | 0.01, 0.004, 0.02 |
| 0.04387921087 | 0.100 | [0.9907, 1.0094] | [0.9888, 1.0103] | 0.9946 – 1.0035 | –, 0.003, 0.04 |
| 0.0438936107 | 0.060 | [0.9966, 1.0034] | [0.9797, 1.0175] | – | –, 0.003, 0.2 |

**Reading the table.**
- The frame-1 slope fills the predicted band, to the third digit, at every level down to γ = 0.15.
- Its average over a unit of Θ is 1 to within 2·10⁻⁴ at K ≤ 0.04, and to within 10⁻³ at γ = 0.15–0.17.
- The conformal frame converges to 1 slowly, at about ε^{1/4}: 0.002–0.03 at depth 10⁻¹⁰ for K ≤ 0.04.
- At γ ≤ 0.15 and depth 10⁻¹⁰ the numbers are limited by double precision (the input A is resolved only to about 2·10⁻¹⁶). At γ = 0.06 this already affects the frame-1 band at depth 10⁻⁹ (0.980 against the predicted 0.997).

The fixed-sample data of all 420 rays agree ([rp_ends_f0.50.txt](rp_ends_f0.50.txt)): A = (R − r)∂_rΘ/(ω/πγ) stays within [1/λ, λ] up to O(ε^κ) corrections for ε ≤ 10⁻⁴.

**Consequence.** Near the curve the margin is analytic. It is explicit and bounded below by 1/λ = ω/√(10m) ≥ 0.61 at every K, tending to 1 as K → K_*. Corrections are O(ε^κ).

Piece 1's passage lemma ([collar README](../../depth-program-2026-12-17/collar/README.md), Theorem A) proves the analogous monotonicity for the exit-section phase I_mid, uniformly in the passage time, for K ≤ 0.034. Restated for the mid-section phase, the exit-chart hypothesis (H1 there) is replaced by the explicit band. The collar README's "(ω/γ)·log" growth is this slope in radians.

## 5. Where monotonicity fails, and how

### 5.1 The bulk reversal at small K (f = ½ only)

**Where.** At K = 10⁻⁴ and 10⁻³, on 70 and 30 of the 420 rays.
- These rays form one sector of directions, 0.55–1.4 rad from the A_dbl direction in the scaled plane. At K = 10⁻⁴ a few rays next to A_dbl join them.
- Θ rises to about 2.2 at ρ ≈ 0.92–0.97, falls, then rises again. The fall is at most 0.022 at K = 10⁻⁴ and 0.001 at K = 10⁻³.

**What it is.** A reversal, not a plateau. ∂_rΘ reaches −0.18 in scaled units, against typical values of order 1. It lies between the order-1 and order-2 levels, which are each crossed once.

**It is a convention effect.**
- Changing the frame at the same mid-section changes its size but does not remove it. On one ray at K = 10⁻⁴, the largest drop between consecutive samples is 0.044 in the conformal frame, 0.011 in raw angles, 0.002 in the Prüfer frame and 0.0005 without shear (exploratory check; the frame statistics are in [rp_compare.txt](rp_compare.txt)).
- Moving the mid-section to f = 0.55–0.7 removes it. A 72-ray survey ([rp_survey.txt](rp_survey.txt)) found no reversal on any ray at K = 10⁻⁴, 10⁻³ and 3·10⁻³ for f = 0.55, 0.6 and 0.7, but reversals at K ≤ 10⁻³ for every f from 0.3 to 0.5.
- The full f = 0.6 run has no ray with ∂_rΘ ≤ 0 above Θ_c at any of the 21 levels ([rp_margins_f0.60.txt](rp_margins_f0.60.txt)).

So the phase can be chosen to avoid it. The cost is the reflection symmetry at c: for f ≠ ½, Θ(c(K)) is given by the same Jacobi functions evaluated at the matching point instead of at ξ = 0.

*(Reviewer note, after [the comparison study](../comparison/README.md), §6 item 3: for Θ this is confirmed, since f changes it. But in the same sector and depth at K ≤ 10⁻³, the convention-free eigenvalue λ_{⌊Θ⌋−1}, whose zero set is an order set, also increases outward: 222 samples, all with λ ≤ −0.15. So the region has genuinely non-monotone structure away from the integer levels. "Convention effect" should not be read as "nothing happens there".)*

### 5.2 Rays grazing A_dbl

**The problem with fixed samples.** At A_dbl the levels of the interior slope range accumulate at one point ([FIXED_K_TAIL.md](../../../FIXED_K_TAIL.md) §5). On rays aimed within a few 10⁻² rad of it, Θ jumps by several units between fixed samples, and the finite-difference error exceeds the derivative. Such samples (1–66 per level) were flagged and left out of η.

**Re-sampling** ([rp_dbl.py](rp_dbl.py); results in [rp_dbl_f0.50.txt](rp_dbl_f0.50.txt) and [rp_dbl_f0.60.txt](rp_dbl_f0.60.txt)). The 60 rays of the A_dbl cluster at every level, and every ray with a flagged sample, were re-sampled by midpoint insertion until consecutive values differed by at most 0.25, down to depth 10⁻⁶. Monotonicity was then tested on the values themselves, with no derivatives.

**Results.**
- **Integer levels.** Every level is crossed exactly once on every re-sampled ray: for f = ½ at every K ≤ 0.04388 (γ ≥ 0.10), for f = 0.6 at every K ≤ 0.0436 (the range re-sampled).
- **Non-integer levels.** Isolated smooth reversals on single rays. At K ≤ 10⁻³ the f = ½ decreases found here are the band of §5.1 and are not listed.

  | variant | K | size of the reversal in Θ |
  |---|---|---|
  | f = ½ | 0.005 | 0.03 |
  | f = ½ | 0.01 | 0.004 |
  | f = 0.6 | 10⁻⁴, 10⁻³, 0.005, 0.01, 0.015, 0.03 | 0.002–0.028 |

  - Where: within 2–3·10⁻³ rad of the A_dbl direction, at 1 − ρ ≈ 10⁻⁴–5·10⁻⁵, between integer levels (Θ ≈ 8.8 at K = 0.005 and 0.01).
  - A zoom with 41 points shows a smooth local maximum and minimum of Θ along the ray. Max G stays below 0.6 there, so it is not a domain effect.
- **γ = 0.06.** 26 of 114 re-sampled rays show decreases and 19 show multiple crossings of levels 129–133. A direct test shows that this is the precision limit: next to A_dbl at depth 10⁻⁶, Θ changes by 0.02–0.06 between consecutive representable values of A, and the computed values are not monotone at that scale. These results are **unresolved**, not evidence of a failure.

**Assessment.** The A_dbl stretch is the one place where an all-levels statement is in doubt at moderate K. The reversals are tiny and avoid integer levels, but they are present in both variants. A local analysis at the two-long-sides end (NEAR_EXTREMAL §5, FIXED_K_TAIL §5) would be needed there in any case: the levels compress there and box sizes go to zero.

### 5.3 Shots outside UNIFORM_SHOT's domain (small K, next to A_dbl)

[rp_hole.txt](rp_hole.txt), polar grid of 161 × 250 points within 0.4 rad of the A_dbl direction.

| K | {max G ≥ 1}: share of the region; angles from A_dbl; ρ | share with max G ≥ 5/4 (phase not continued) |
|---|---|---|
| 10⁻⁴ | 5.0·10⁻⁴; −0.030 … 0.050 rad; 0.931–0.994 | 7.8·10⁻⁵ |
| 10⁻³ | 5.9·10⁻⁴; −0.050 … 0.075 rad; 0.903–0.989 | 8·10⁻⁶ |
| 3·10⁻³ | 8.7·10⁻⁵; −0.065 … −0.035 rad; 0.955–0.984 | 0 |
| 5·10⁻³ | 4.3·10⁻⁵; −0.065 … −0.045 rad; 0.958–0.977 | 0 |
| 7.5·10⁻³ to 0.0436 | 0 | 0 |

**What happens there.**
- These are return-side shots inside the stable curve whose G exceeds 1 before the cut. UNIFORM_SHOT requires 0 < G < 1 on the middle segment, so they lie outside its domain 𝒟. Experiment 1's shooter stops them (status 0); [rp_shoot.cpp](rp_shoot.cpp) continues the phase through 1 ≤ G < 5/4.
- No complete solution has G ≥ 1 ([MATCHING.md](../../../MATCHING.md) §1), so no order set passes through the sliver. In agreement, no integer level was found between two samples with max G ≥ 1.
- Along a ray through the sliver, Θ climbs to about 1.9, is undefined over Δρ ≈ 10⁻³ (G ≥ 5/4), and reappears at about 2.0 on the far side. It then passes the levels 2, 3 and 4 within Δρ ≈ 2·10⁻⁴.
- Root-finding across the undefined interval produced the few out-of-order integer crossings at K ≤ 10⁻³ (§3.1, notes).

A radial argument at K ≤ 0.005 has to step around this sliver, or the phase has to be continued through G ≥ 5/4. Neither was done here.

### 5.4 The integer statement where all-level monotonicity fails

- **In the dip around c** (all K): no integer level of an order present lies below Θ_c(K), so none is affected.
- **In the small-K band (§5.1) and at the A_dbl reversals (§5.2)**: the reversals stay strictly between integers, and every level is crossed once.
- **In the odd window**: the order-1 level is crossed twice on 156 of 420 rays from c(K), and once on every ray from c*(K). The margin from c* is η = 0.04 at level 2, on a circle of radius about 0.05R around c*.
- **Just below an odd resonance** (K = 0.0384, 8·10⁻⁵ below K₁): the order-1 set passes 0.19R from c and is crossed once, with η = 0.086.

So the integer-level statement holds with margin wherever the order is present with K < K_n. It fails, intrinsically, only in the odd windows.

## 6. Cost of a certified version

What a certified version of S(K) would need, with the measured margins as input. Rough estimates ([rp_cost.py](rp_cost.py), [rp_cost.txt](rp_cost.txt)); the cost is driven by the bulk.

*(Reviewer note: S(K) cannot be certified next to A_dbl, since it fails there in narrow windows (note under §1 item 3). [The critical-value study](../critical-values/README.md), §6, prices a certificate that needs no chart. Each box needs either a value enclosure of Θ that misses every integer, or a gradient enclosure that excludes zero. On the same data and box model it needs 0.34–0.37 times the gradient boxes of S(K), plus a similar number of cheaper value-only boxes: about half the cost below. It needs the same validated shooter.)*

**1. Centre (analytic plus a small certified computation).**
- Θ(c(K)) is the Jacobi expression of §4.1, certifiable in arb at negligible cost.
- g(K) and H(K) need first- and second-order variational equations along the explicit constant profile, then a third-derivative bound on a disk of radius about 0.02R. That is one short validated computation per K-interval: minutes per interval.
- Near the resonances the lowest order shrinks to c (even n) or passes through it (odd n). Only this piece sees that, through the bowl ratio β ≥ ½.

**2. Deep end (WRITTEN ARGUMENT to be done).**
- Restate piece 1's passage lemma for the mid-section phase.
- With f = ½ the ripple band [1/λ, λ] gives the margin; λ is explicit.
- Piece 1's certified constants cover K ≤ 0.034 and depth below about 10⁻⁸. Extending them to K → K_* is open (as for the normal collar).

**3. Bulk (certified boxes).**
- Region: ρ ≥ 0.05, Θ ≥ Θ_c + 0.05, depth ≥ 10⁻³.
- Admissible box widths from the measured data:
  - radial: l_ρ = ∂_rΘ/|∂²_rΘ|/R, median 0.2–0.27, 1st percentile 0.012–0.05;
  - angular: l_α = ∂_rΘ/|∂_α∂_rΘ|, median 1.0–1.2 rad, 1st percentile 0.08–0.1 rad.
- With boxes a quarter of these widths (an interval overestimation allowance W = 4):
  - per level, 1.2–1.6·10³ boxes for K ≥ 0.005, rising to 4.7·10³ and 1.6·10⁴ at K = 10⁻³ and 10⁻⁴;
  - 40–1000 more between ρ = 0.95 and depth 10⁻³.
- K-direction: between adjacent grid levels, ∂_rΘ at matched (α, ρ) changes so that 1–9 slabs per interval are needed, about 70 over the grid.
- **Total for 10⁻⁴ ≤ K ≤ K(γ = 0.06): about 2·10⁵ boxes.**

**Cost per box.**
- One validated shot with variational equations for the five-dimensional state and the mode, the backward transport of the right direction, and implicit derivatives of s₊, s_cut, s_m and h_R.
- Integration length s_cut at depth 10⁻³: 12–22 for K ≤ 0.041, 26–49 for γ = 0.30–0.15, 72 and 119 at γ = 0.10 and 0.06.
- The collar study assumes 20 ms per validated box-shot of 20 time units for a C++ Taylor integrator with variational equations. With a factor 3 for the extra pieces of Θ that is 60 ms per 20 time units: **about 3 core-hours for the 2·10⁵ boxes**.
- That figure assumes W = 4. Long passages near E₊ (s_cut ~ 10²) and the wrapping of first-order enclosures will force smaller boxes. A realistic allowance is a factor 10–100: **30–300 core-hours in C++, times 10–50 with arb in Python.**
- Extending the boxes from depth 10⁻³ down to where the passage lemma takes over (10⁻⁸) adds about 5 decades at about 10 radial boxes per decade per angular box. That roughly doubles the count, with longer shots.

**Development.** The validated shooter with the derivative of Θ does not exist. The collar study estimates 1–2 days for a validated integrator with variational equations. The derivative of the mid-section phase adds the backward transport and the implicit derivative of s_m. Allow 1–2 weeks.

**4. Not covered by boxes.**
- **The A_dbl corner.** The levels compress, l_ρ and l_α tend to zero, small reversals were found (§5.2), and at K ≤ 0.005 the domain has a sliver (§5.3). It needs a local two-sided analysis (FIXED_K_TAIL §5, NEAR_EXTREMAL §5).
- **The corner K → K_*.** s_cut grows like 1/γ, so boxes cannot reach γ → 0. The hand-over study's scaled collar statement SC (its H4) is still needed. In scaled coordinates the bulk margins do not degrade down to γ = 0.06 (η about 0.1–0.2, dip ≤ 10⁻⁵), which supports SC.
- **The odd windows (K_n, C_n].** They are excluded by item 1 of the verdict and belong to the near-peak chart.

**Compared with per-order certification.** The hand-over study's H1 would certify each order separately. S(K) is one inequality on a fixed region per K, independent of the number of orders. At γ = 0.06 that is about 130 orders down to depth 10⁻⁶.

## 7. Findings about the notes and earlier reviews

1. **"Long double" is double on this machine.** exp1_shoot.cpp, and everything built on it (Experiment 1, the hand-over study, this study), declares `long double`. On the arm64 machine used for these studies, `long double` is the 64-bit IEEE double (`sizeof(long double) = 8`). The Experiment 1 and hand-over builds of the shooter that are still in the scratch folders are arm64 libraries. The depth-experiments README ("integrated by a Taylor method of order 28 in long double"), the hand-over README ("the long-double shooter") and the collar README ("the 0.2 ms long-double shot") therefore overstate the precision, and the tolerances 10⁻¹⁹ and 10⁻²¹ in the shooter are never reached (those loops run to their iteration caps). The published accuracies (census agreement 5·10⁻¹⁴–10⁻¹³, distances above 10⁻¹¹) are consistent with double precision, so no conclusion changes. *(Reviewer note: confirmed, `sizeof(long double) = 8` with a 53-bit mantissa. The same applies to [the counterexample search](../counterexample/README.md), whose "double-double" bisection of the stable curve loses its low word inside the shooter. The READMEs named here and that one now carry corrections.)*
2. **The radial statement from c(K) is false in the odd windows, not just unresolved.** The hand-over README (§5, "Odd orders with K_n < K ≤ M_n … were not resolved by the grid") leaves these windows open. At K = 0.0384857 ∈ (K₁, C₁) the order-1 set is a small closed curve that does not surround c(K): 156 of the 420 rays from c(K) cross it twice, and the others do not meet it; from c*(K) every ray crosses it once. So H1 of the hand-over study must exclude K ∈ (K_n, C_n] for odd n, where the near-peak chart of piece 3 has to take over, and "K ≤ K_n" in its verdict should read "K < K_n" for odd n (at K = K_n the order-n set passes through c(K) itself, Θ_c(K_n) = n + 1). *(Reviewer correction: H1 of the hand-over study already reads "n ≥ max(4, n_h(K)) with K < K_n", so it excludes these windows as stated. Only its summary lines (§1 and the remarks) said "K ≤ K_n", and its odd-window limitation said "not resolved" where it should say "fails". Both are now corrected there. C_n here is M_n in the other notes; for n = 1 both are 0.0384916.)*
3. **The centre is not a free choice for an all-levels statement.** The hand-over README (§5, "Choices, not facts") says any centre from which the curve is star-shaped would do. For the integer levels that is right. For all levels it is not: from a point p, Θ is monotone on every ray near p only if p is a critical point of Θ. c(K) is critical only at even resonances; the minimiser c*(K) depends on the phase convention. What survives at c(K) for every phase is the superlevel statement S(K) of §1. *(Reviewer correction: "only at even resonances" conflicts with §3.2, panel (b), where ∇Θ(c(K)) also vanishes once between consecutive even resonances, a zero that depends on the convention. What holds for every smooth phase with these integer levels is narrower. At the even resonances c(K) is critical, because there the order set is the single point c(K). At the odd resonances c(K) lies on a regular order curve. Elsewhere it depends on the convention. The reviewer checked the resonance cases with the phase It of the counterexample search: the gradient at c(K_n) is 0.17–0.20 at n = 1, 3, 5, 7, 9, and between 2·10⁻¹¹ and 1.1·10⁻⁶ at n = 0, 2, 4, 6, 8, where the finite-difference error grows with n.)*
4. **Experiment 1's real phase I_mid is not a depth function away from its tube.** Its fallback to UNIFORM_SHOT's phase for shots that reach the cut before the exit section makes it decrease along 38–100 % of the rays from c(K), typically 60–90 % (§2.2). The depth-experiments README already called the effect an artifact near A_hom; along rays it is the rule, not the exception.
5. **The return side of the stable curve is not inside UNIFORM_SHOT's domain at small K.** Near the direction of A_dbl, for K ≤ 0.005, return-side shots inside the stable curve overshoot G = 1 before the cut (§5.3). No order set passes there, but the phase of UNIFORM_SHOT (and of Experiment 1) is undefined on that set, and a radial argument has to step over it. Neither earlier study sampled it (Experiment 1 stayed in a tube; the hand-over study started at K = 0.030).
6. **Critical points of the phase between integer levels** (the hand-over README, §5, "not tested"). Inside the stable curve the only critical point of Θ found away from A_dbl is the minimum c*(K), except at K ≤ 10⁻³ for f = ½ (the band of §5.1). Next to A_dbl, isolated pairs of critical points sit between integer levels in both variants (§5.2). *(Reviewer correction, after [the critical-value study](../critical-values/README.md), §1 item 4 and §7 finding 1: these are points where the derivative along the ray vanishes, not critical points of Θ. At the five resolved f = 0.6 reversals the derivative along the circle about c(K) has one sign, 6·10²–5.7·10⁴ per radian, and no grid cell has a nonzero gradient index. That study's full list: for f = 0.6 no critical point other than the basin minimum at any of 32 levels; for f = ½ one min/saddle pair, with values 2.137–2.224, for K ≤ 1.14·10⁻³.)* All of these belong to the convention, not to the order sets.
7. **The passage lemma of piece 1 is stated for I_mid**, the exit-section phase. For the radial chart it must be restated for a mid-section phase. With f = ½ the mean angle of the two directions is stationary through the E₊ passage, which gives the explicit ripple band [1/λ, λ] of §4.2 in place of the lemma's exit-chart hypothesis H1.

## 8. Files

Everything listed is in this folder. Bulk data (the per-level ray files, about 0.2 GB) stay in SCRATCH/data.

**Code**

| file | what |
|---|---|
| [rp_shoot.cpp](rp_shoot.cpp) | the shooter: I, Θ in three frames, I_mid, max G (derived from Experiment 1's exp1_shoot.cpp) |
| [rp_lib.py](rp_lib.py) | ctypes wrapper, scaled frame, centre c(K), resonances K_n, Jacobi index |
| [rp_rays.py](rp_rays.py) | pass 1: rays, samples, derivatives, integer crossings, c* |
| [rp_analyze.py](rp_analyze.py) | margins, integer table, end checks, box proxies |
| [rp_centre.py](rp_centre.py) | Θ(c(K)), gradient, Hessian and dip on 428 values of K; the Jacobi formula |
| [rp_ends.py](rp_ends.py) | the deep end on 16 rays per level, frames 0 and 1 |
| [rp_dbl.py](rp_dbl.py) | adaptive re-sampling of rays grazing A_dbl |
| [rp_hole.py](rp_hole.py) | map of the shots with G ≥ 1 |
| [rp_compare.py](rp_compare.py) | the other phases along the same rays |
| [rp_survey.py](rp_survey.py) | survey of the mid-section fraction f |
| [rp_sectors.py](rp_sectors.py) | margins split by region and sector |
| [rp_cost.py](rp_cost.py) | box counts |
| [rp_figure.py](rp_figure.py) | the figure |
| [run_all.sh](run_all.sh) | all passes in order |

**Results**

| file | what |
|---|---|
| [figure_radial_phase.png](figure_radial_phase.png) | figure of §3.2 |
| [rp_margins_f0.50.txt](rp_margins_f0.50.txt), [rp_margins_f0.60.txt](rp_margins_f0.60.txt) | one row per level and centre, with the locations of the minima and every decrease above Θ_c |
| [rp_integer_f0.50.txt](rp_integer_f0.50.txt), [rp_integer_f0.60.txt](rp_integer_f0.60.txt) | integer crossings: count, orientation, double crossings, margin per level |
| [rp_centre_f0.50.txt](rp_centre_f0.50.txt) | the centre on the fine K grid, with the resonances K₀–K₁₁ marked |
| [rp_deepend_f0.50.txt](rp_deepend_f0.50.txt) | deep-end slopes against the band [1/λ, λ] |
| [rp_ends_f0.50.txt](rp_ends_f0.50.txt), [rp_ends_f0.60.txt](rp_ends_f0.60.txt) | near-curve band check on all rays; quadratic model at the centre |
| [rp_dbl_f0.50.txt](rp_dbl_f0.50.txt), [rp_dbl_f0.60.txt](rp_dbl_f0.60.txt) | re-sampled rays at A_dbl (f = 0.6: K ≤ 0.0436) |
| [rp_hole.txt](rp_hole.txt) | shots with G ≥ 1 |
| [rp_compare.txt](rp_compare.txt) | I, I_mid, frames |
| [rp_survey.txt](rp_survey.txt) | survey of f |
| [rp_sectors.txt](rp_sectors.txt) | margins by region and sector |
| [rp_boxes_f0.50.txt](rp_boxes_f0.50.txt), [rp_boxes_f0.60.txt](rp_boxes_f0.60.txt), [rp_cost.txt](rp_cost.txt) | box-size proxies and counts |

## 9. Reproduce

All runs go to a scratch folder outside the repository. Nothing is written into this folder unless OUT points here.
- Software: Python 3.13 with NumPy, SciPy, Matplotlib and mpmath; clang++.
- Times: wall-clock with 3 processes on a loaded 36-core machine.

~~~sh
SCRATCH=/path/outside/the/repo
OUT=<this folder>
mkdir -p $SCRATCH/code $SCRATCH/data
cp $OUT/*.py $OUT/run_all.sh $OUT/rp_shoot.cpp $SCRATCH/code/
clang++ -O3 -std=c++20 -shared -fPIC $SCRATCH/code/rp_shoot.cpp -o $SCRATCH/librpshoot.so
sh $SCRATCH/code/run_all.sh python3 $SCRATCH $OUT     # about 2 h:
#   rays from c, f = 1/2 (21 levels, 35 s ... 20 min per level; 1.3 h)
#   G >= 1 map (2 min), centre scan (1 min), rays from c* (15 min), f = 0.6 (25 min),
#   deep end (3 min), A_dbl re-sampling (15 min), box counts, tables, figure (10 min)
python3 -B $SCRATCH/code/rp_dbl.py $SCRATCH $OUT 0.6 3 0.0436           # A_dbl re-sampling for f = 0.6, 5 min
python3 -B $SCRATCH/code/rp_compare.py $SCRATCH $OUT                      # 10 s
python3 -B $SCRATCH/code/rp_sectors.py $SCRATCH 0.5 > $OUT/rp_sectors.txt
RP_SCRATCH=$SCRATCH python3 -B $SCRATCH/code/rp_survey.py 0.0001,0.001,0.003 72 > $OUT/rp_survey.txt   # 1 min
~~~

Order matters only in that rp_figure.py reads rp_centre_f0.50.txt. Run it again if the centre scan came later.
