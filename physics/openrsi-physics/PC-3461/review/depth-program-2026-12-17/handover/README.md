# PC-3461 · Depth program, piece 4: the hand-over between the collar and the upper parts, 17 December 2026

Piece 4 of the four-piece depth program. The other pieces are:

- the collar, for deep orders near the stable curve (piece 1);
- convergence to the scaled limit (piece 2);
- the upper parts and the near-peak chart (piece 3).

This folder asks whether the collar and the upper parts together cover every order n ≥ 4 at every level K, at the top of the range 0.030 ≤ K < K_* = 32/729 and at the corner K → K_*. It also says what each piece must prove for the program to close.

Everything is **floating point** unless it is labelled otherwise. Two small computations are **CERTIFIED** (ball arithmetic, §3). Imported results are cited with file and section, and I say whether their constants are explicit.

## 1. Verdict

**It closes if the collar uses the right chart.** Coverage depends almost entirely on the chart in which the collar is stated, not on the depth threshold.

**1. Normal tube: it does not close at ε_h = 10⁻².** Experiment 1 asked whether each order is a graph over the stable curve inside a tube of normals.

- I re-ran the original Experiment 1 pipeline on a grid of 25 levels from 0.030 to 0.0436. It reproduces Experiment 1's n₀ at all six of its levels in this range.
- The lowest covered order n₀(K) falls below the upper-part window at 8 of the 25 levels. The gaps are:

  | order | K |
  |---|---|
  | 5 | 0.0385 |
  | 6 | 0.0405 |
  | 7 | 0.0415–0.042 |
  | 8 | 0.0425 |
  | 9–10 | 0.043 |
  | 10–12 | 0.0433 |
  | 12–15 | 0.0436 |

  Order 4 is not a gap. Its collar reaches K = 0.035, above the start of its upper part K_h(4) = 0.03462.
- The gaps get worse towards K_*, for a structural reason that no tube factor can fix:
  - In scaled coordinates the stable curve tends to the oval (2) of [NEAR_EXTREMAL.md](../../../NEAR_EXTREMAL.md). At the homogeneous shot A_hom the oval has radius of curvature 1/(2C₀) = 0.2868.
  - The order sets at depth 10⁻² cross the normal through A_hom, at their Kerr resonance, 2.21 times farther in than that.
  - So as K → K_* the reach of any normal-tube collar tends to 2.36·10⁻³ (tube factor ½), 3.76·10⁻³ (0.8) or 4.67·10⁻³ (the focal limit, factor 1). These numbers are CERTIFIED arithmetic in the limit model (§3).

  The same picture holds in scaled coordinates, where I tested three tube variants on all 31 levels up to K_* − K ≈ 2·10⁻⁶ (§2).

**2. Radial chart: it closes, with a wide margin.** Replace the normals by rays from one point inside the stable curve: the axis data c(K) of the lower homogeneous state, the constant profile G ≡ m₋.

- The stable curve is star-shaped from c(K) at all 31 levels.
- At every level, every order n with K < K_n meets every ray exactly once. This holds from the lowest such order N(K) down to the deepest one sampled (depth 10⁻⁹), on both extreme arcs and on the stretch towards the double end A_dbl. *(Reviewer correction, after [the radial-phase study](../../new-lines-2026-12-17/radial-phase/README.md), §1 and §7, finding 2: this said "K ≤ K_n". At K = K_n the order-n set passes through c(K) itself. For odd n it is a regular curve there, so rays on one side meet it at c(K) and once more. No sampled level is a resonance, so N(K) and the results are unchanged. H1 below already says K < K_n.)* *(Second reviewer correction, after [the small-K study](../../new-lines-2026-12-17/small-k/README.md), §6 and §8: "every ray exactly once" holds on the sampled rays only. Near A_dbl, in windows of ray angle 10⁻⁷–10⁻⁴ rad wide, rays cross an order set three times: at K = 10⁻³ orders 7–10, at 0.004 order 7, at 0.01 orders 9 and 14, at 0.03 order 19, and as K → 0. The reviewer recounted two windows with separate code. Each order set is still one closed curve through its two Kerr resonances, folded into an S relative to the rays. So H1's conclusion is not contradicted, but a radial chart cannot prove it there.)*
- So the collar in this chart reaches the order nearest its peak at every level, at depth 0.055–0.2. **No (n, K) with n ≥ 4 is left uncovered**, for every ε_h from 2·10⁻³ to 10⁻².
- The property is not tied to c(K). With the area centroid of the curve as centre it holds just as well (checked at K = 0.038 and 0.0436).
- In the limit K → K_* the order sets are the limiting circles of [BOUNDED_DEFICIT.md](../../../BOUNDED_DEFICIT.md) §3, mapped into the axis plane. They are nested and star-shaped about the seed (−5, 0) for every τ tested from 3.9 to 400, and they tend to the oval (2) as τ → ∞. So the radial collar does not degenerate at the corner.

**3. Conditions for closing.** The program closes, at the hand-over and at the corner, under the conditions H1–H5 of §4. The main ones:

1. Piece 1 states and proves its collar in a chart that is injective on the whole region it covers. The rays from c(K) are the natural choice.
2. Piece 1's collar is not stopped at K ≈ 0.034. It must cover every order below the upper-part window at every K up to K_*, with a version uniform in γ near K_* (the scaled collar statement SC, §2.3).
3. The interior slope range near A_dbl is part of the collar statement.
4. Piece 2's window reaches the deep end τ_n(K_h(n)) of every upper part it replaces: 17.3–32.4 for n ≥ 12 at ε_h = 10⁻².

**If piece 1 keeps a normal tube**, the hand-over depth has to come down near the top: to ε_h ≈ 3·10⁻³ up to K = 0.0436, and below 2.4·10⁻³ as K → K_*. Then:

- the upper parts must reach about three times deeper;
- piece 2 must reach τ ≈ 44–80 instead of 17–32;
- the corner still needs the scaled statement.

## 2. The map of coverage

### 2.1 Set-up

- **Levels.** 31 levels: K = 0.030, 0.031, …, 0.034, then every 0.0005 to 0.0425, then 0.043, 0.0433, 0.0436, and the six levels with γ = 0.17, 0.15, 0.12, 0.10, 0.08 and 0.06 (K_* − K = 1.4·10⁻⁴ … 2.3·10⁻⁶).
- **Shooter.** Every level uses the double-precision shooter of Experiment 1 (declared `long double`, which is the 64-bit double on the arm64 machine used; reviewer correction after [the radial-phase study](../../new-lines-2026-12-17/radial-phase/README.md), §7, finding 1) ([exp1_shoot.cpp](../../depth-experiments-2026-12-17/exp1_shoot.cpp)), unchanged, with its real phase I. Only the integer levels I = n + 1 are used, because they do not depend on the convention for the fractional part.
- **Scaled frame.** The geometry is done in the scaled axis plane of [NEAR_EXTREMAL_LIMIT.md](../../../NEAR_EXTREMAL_LIMIT.md) §1:
  - F = log g = F₀ + γ^{3/2} ν and U = log g²p = U₀ + γ² μ;
  - F₀ = log m and U₀ = log 2m³(1 − m).

  In this frame the stable curve has size of order one at every K, and as K → K_* it tends to the oval C₀ν² = −μ√(1 + 2μ/15). Here C₀ = √30/π, from [RATIO_INTERLACING.md](../../../RATIO_INTERLACING.md) eq. (10), which is explicit there.
- **Stable curve.** Both arcs are traced from A_hom to A_dbl, with 190–230 points per arc. The extreme arc is r > 0 on the stable shot, as in Experiment 1.
- **Samples.** At every curve point the phase is sampled on the scaled normal and on the ray to c(K): 8 samples per decade from 10⁻¹¹, then 130 linear samples.

**Criteria.** Order n is covered at level K if it meets every line of the criterion exactly once (inside the tube, for tube criteria). n_c(K) is the lowest order from which every deeper analysed order is covered.

| name | lines | tube |
|---|---|---|
| E1 rule | The original Experiment 1 pipeline, re-run on 25 of the levels: Euclidean normals in A = (log g, log p) and the B-criterion of [TAIL_BANDS.md](../../../TAIL_BANDS.md) (7) in Φ_N. Nothing changed except the levels, the deepest order (30 instead of 14) and skipping the unused phase gradients. | min(0.3, ½ radius of curvature) |
| tube 0.5 | Normals of the extreme arcs, in the scaled plane | min(½ radius of curvature, medial-axis distance) |
| tube 0.8 | same | min(0.8 radius of curvature, medial-axis distance) |
| medial | same | the medial-axis distance, i.e. the exact injectivity radius of the normal chart |
| radial | Rays from c(K) to every traced point of both arcs, up to A_dbl | none needed: the chart is globally injective because the curve is star-shaped |

### 2.2 Results

The table lists N(K), the lowest order with K ≤ K_n, and n_h(K), the first order below the upper-part window at ε_h = 10⁻². Bold entries leave a gap (n_c > max(n_h, N, 4)); orders 0–3 are already proved. Data are in [ho_collar_map.txt](ho_collar_map.txt), [ho_coverage.csv](ho_coverage.csv) and the Experiment 1 decision tables [exp1rule_decision_tube05.txt](exp1rule_decision_tube05.txt) and [exp1rule_decision_tube08.txt](exp1rule_decision_tube08.txt).

| K | γ | N(K) | n_h(K) | n_c E1 rule | n_c tube 0.5 | n_c tube 0.8 | n_c medial | n_c radial |
|---|---|---|---|---|---|---|---|---|
| 0.030 | 0.529 | 1 | 4 | 4 | 4 | 3 | 3 | 1 |
| 0.031 | 0.519 | 1 | 4 | 4 | **5** | 3 | 3 | 1 |
| 0.032 | 0.509 | 1 | 4 | 4 | **5** | 3 | 3 | 1 |
| 0.033 | 0.498 | 1 | 4 | 4 | 4 | 4 | 3 | 1 |
| 0.034 | 0.486 | 1 | 4 | 4 | 4 | 4 | 3 | 1 |
| 0.0345 | 0.480 | 1 | 4 | 4 | **5** | 4 | 3 | 1 |
| 0.035 | 0.474 | 1 | 5 | 4 | 5 | 4 | 3 | 1 |
| 0.0355 | 0.467 | 1 | 5 | 5 | 5 | 4 | 4 | 1 |
| 0.036 | 0.460 | 1 | 5 | 5 | **6** | 4 | 4 | 1 |
| 0.0365 | 0.453 | 1 | 5 | 5 | **6** | 4 | 4 | 1 |
| 0.037 | 0.445 | 1 | 5 | 5 | **6** | 4 | 4 | 1 |
| 0.0375 | 0.437 | 1 | 5 | 5 | **6** | 5 | 4 | 1 |
| 0.038 | 0.428 | 1 | 5 | 5 | **6** | 5 | 4 | 1 |
| 0.0385 | 0.419 | 2 | 5 | **6** | **7** | 5 | 5 | 2 |
| 0.039 | 0.409 | 2 | 6 | 6 | **7** | 5 | 5 | 2 |
| 0.0395 | 0.399 | 2 | 6 | 6 | **7** | 6 | 6 | 2 |
| 0.040 | 0.387 | 2 | 6 | 6 | **8** | 6 | 6 | 2 |
| 0.0405 | 0.374 | 2 | 6 | **7** | **8** | 6 | 6 | 2 |
| 0.041 | 0.360 | 2 | 7 | 7 | **9** | **8** | 7 | 2 |
| 0.0415 | 0.343 | 2 | 7 | **8** | **10** | **9** | 7 | 2 |
| 0.042 | 0.324 | 3 | 7 | **8** | **11** | **10** | **8** | 3 |
| 0.0425 | 0.301 | 3 | 8 | **9** | **12** | **10** | 8 | 3 |
| 0.043 | 0.270 | 4 | 9 | **11** | **13** | **10** | **10** | 4 |
| 0.0433 | 0.244 | 5 | 10 | **13** | **14** | **11** | 10 | 5 |
| 0.0436 | 0.205 | 6 | 12 | **16** | **18** | **16** | **13** | 6 |
| 0.0437565 | 0.170 | 8 | 15 | n/a | **22** | **17** | **16** | 8 |
| 0.0438116 | 0.150 | 9 | 17 | n/a | **25** | **23** | **18** | 9 |
| 0.0438614 | 0.120 | 12 | 22 | n/a | **32** | **29** | **24** | 12 |
| 0.0438792 | 0.100 | 15 | 26 | n/a | **39** | **35** | **29** | 15 |
| 0.0438890 | 0.080 | 20 | 33 | n/a | **50** | **39** | **37** | 20 |
| 0.0438936 | 0.060 | 27 | 44 | n/a | – | – | – | 27 |

The E1 rule was not run above 0.0436: its absolute cap 0.3 and its Euclidean normals in A do not scale. At γ = 0.06 the tube criteria are inconclusive (no order covered down to depth 10⁻⁹, probably a sampling limit).

![coverage map](figure_handover.png)

**Left panel.**
- Grey lines are the depths ε_n(K) against γ (K = 0.030 on the left, K_* on the right). The dashed line is ε_h = 10⁻².
- Filled markers are the depth of the lowest covered order for each criterion; open markers are the first order not covered.
- Blue circles are the gaps of the E1 rule and black crosses those of the scaled ½-tube.
- The coloured bars at γ → 0 are the certified limit reaches of normal tubes.

**Right panel.** The corner (§2.3).

**What the map shows.**

1. **Radial chart.** n_c = N(K) at all 31 levels.
   - **Dense re-checks** ([ho_dense_checks.txt](ho_dense_checks.txt)) at K = 0.034, 0.0415 and 0.0438792 (γ = 0.10). Each ray has 16 samples per decade and 500 linear samples. There are 80 extra rays aimed between the end of the extreme arc and A_dbl, where the interior slope range sits.
   - Every order present was single on every ray that starts on the traced curve: orders 1–21 at K = 0.034, 2–32 at 0.0415 and 15–118 at γ = 0.10. On the extra rays, orders up to 12, 19 and 80 respectively were single.
   - Deeper orders gave 0 crossings on the extra rays, never 2. This is an artifact: those rays start on linearly interpolated chords, which lie slightly inside the curve, so the deepest levels are behind the start point. *(Reviewer correction, after [the counterexample search](../../new-lines-2026-12-17/counterexample/README.md), §5.2 and §8, finding 2: there is also a real cause. Near A_dbl a narrow tongue of low phase reaches the stable curve, and every order set makes a hairpin into it. On rays aimed there the order sets lie much deeper, so 0 crossings down to a fixed depth is expected. The tongue walls are nearly radial from c(K), so the radial chart is least transverse there: the slope of the phase along a ray at crossings falls to 0.11–0.21 there, against per-level medians of 1.4–8.2. [The radial-phase study](../../new-lines-2026-12-17/radial-phase/README.md), §3.2, finds its thinnest margins in the same place. A certified H1 must budget for this.)* *(Update: in the tongue the radial chart is not only least transverse; in narrow windows it fails outright (second note under §1). [The critical-value study](../../new-lines-2026-12-17/critical-values/README.md) gives a certificate that needs no chart there.)*
   - **Another centre** ([ho_rays_alt.txt](ho_rays_alt.txt)): all orders single on all 400 rays at K = 0.038, and on all 377 rays at K = 0.0436.
2. **Normal tubes.**
   - Every variant covers less and less near the top.
   - The E1 rule loses order 5 between K = 0.038 and 0.0385, before its upper part starts at 0.03888. The scaled ½-tube loses it already at 0.036.
   - At K = 0.0436 the depth of the lowest covered order is 2.2·10⁻³ (E1 rule and scaled 0.8-tube), 1.1·10⁻³ (scaled ½-tube) and 6.5·10⁻³ (medial). Nearer K_* the scaled tubes stall at about 1·10⁻³ (½), 2–5·10⁻³ (0.8) and 5–7·10⁻³ (medial), close to the limits of §2.3.
   - The failures are where Experiment 1 found them: the order sets leave the tube near the end of the extreme arc. Close to K_* they also leave it near the vertex A_hom.
3. **Depth threshold of the B-criterion**, for the band n ≥ 4 in the normalization that maximizes it, max(Φ_N, Φ~), from the E1 decision table:
   - 3.4·10⁻² at K = 0.031, 3.3·10⁻² at 0.034, 3.6·10⁻² at 0.0365, 3.3·10⁻² at 0.038 and 2.8·10⁻² at 0.040;
   - then 1.5·10⁻² at 0.0415, 1.1·10⁻² at 0.043 and 8.7·10⁻³ at 0.0436.

   Up to K ≈ 0.043 the binding limit is the tube, not this threshold, in line with the reviewer's correction in the depth-experiments README. At K = 0.0433 the threshold is 1.0·10⁻², and at 0.0436 it drops below 10⁻².

### 2.3 The corner K → K_*

**Regimes (imported).**
- Near K_* the orders present at level K have n ≥ N(K) → ∞.
- Bounded τ = b⁻² log(K_*/K) is [BOUNDED_DEFICIT.md](../../../BOUNDED_DEFICIT.md) (theorem (1), §§3–5).
- nγ → ∞ is [NEAR_EXTREMAL.md](../../../NEAR_EXTREMAL.md): §4 has one long side, with the scaled left axis pair on the oval (2); §5 has two long sides near D = (−15/2, 0), the interior slope range.
- The gluing is by compactness in [FULL_PROJECTION.md](../../../FULL_PROJECTION.md) §3 and [TAIL_BANDS.md](../../../TAIL_BANDS.md) §5.
- None of their thresholds is explicit. The effective versions are far from useful: [BOUNDED_CAP.md](../../../BOUNDED_CAP.md) needs 3m − 1 ≤ e^{−2·10³⁰}.

**Mapping the limit into the axis plane** (WRITTEN ARGUMENT at leading order in b, explicit constants; my derivation from BOUNDED_DEFICIT §§1–3 and NEAR_EXTREMAL_LIMIT §1). Take the limiting circle of level τ, with ω̂ = (4τ/15)^{1/4}. An end with limiting slope σ = |B_x| has axis data:

- μ = (U_BD − 2.5(1 + ω̂²))/ω̂², where U_BD = 2.5(ω̂²q + 1) is BOUNDED_DEFICIT's U at that end. This uses log(m_n³α_n/m³α) = −2.5 b(1 + ω̂²) + O(b²) and γ² = ω̂² b.
- |ν| = 2(10/3)^{1/4}·|h| / (ω̂^{3/2}√σ). This uses F_BD(end) ≈ h√(2l + 1)/√j(end) and j(end) = σ/2. An O(b^{1/4}) shift is dropped.

The seed (τ = 15/4) maps to (−5, 0), the lower homogeneous data. The limiting depth is ε = e^{−πω̂}.

**Checks of the mapping.**
- **Large τ** ([ho_limit.txt](ho_limit.txt)). The smaller-slope data converge to the oval with C₀ = √30/π: the residual |C₀ν² + H(μ)| on μ ≥ −6.5 is 0.59, 0.14 and 0.014 at τ = 70, 150 and 400. The larger-slope data converge onto the flat side μ = −15/2 at D.
- **Finite K** ([ho_corner.txt](ho_corner.txt)). At γ = 0.06–0.24 the Kerr resonance of each order on the A_hom normal agrees with the limiting Kerr vertex to 0.2–8 % for τ ≥ 12, and to 4–16 % for τ ≈ 7–10.2.

**Result (floating point).**
- The limiting curves at τ = 3.9, 4.5, 6, 9, 13, 17.3, 25, 40, 70, 150 and 400 are star-shaped about (−5, 0). Their radius from (−5, 0) increases with τ at all 181 test angles, so they are nested (right panel).
- So in the limit the radial collar covers every depth from 0 up to the near-peak window (e^{−π} = 0.043 at the seed).
- A normal tube, by contrast, is limited by the curvature of the oval at A_hom. Its limiting reach is 2.36·10⁻³, 3.76·10⁻³ or 4.67·10⁻³ for tube factors ½, 0.8 and 1 (CERTIFIED arithmetic in the model, [ho_cert_vertex.txt](ho_cert_vertex.txt)). The floating-point tube test along the whole limiting arc agrees ([ho_limit_tube.txt](ho_limit_tube.txt)), as does the finite-K stall of §2.2.

**What ε₀ tends to as K → K_*.**
- Radial chart: up to the near-peak window.
- Normal tube: 2.4–4.7·10⁻³.
- B-criterion threshold for the band n ≥ 4: already 8.7·10⁻³ at γ = 0.2 and falling.

**The scaled collar statement SC that piece 1 or 2 must prove.** There are γ₀ > 0 and ε_c > ε_h with the following property. For every K with γ(K) ≤ γ₀ and every order n with ε_n(K) ≤ ε_c, the order-n set in the scaled axis plane meets every ray from c(K) exactly once, and transversally. Here c(K) → (−5, 0) and the stable curve tends to the oval (2).

In the limit, SC says that the curves above are nested and star-shaped for τ ≥ τ_c = (15/4)(log(1/ε_c)/π)⁴. A proof glues four pieces:
1. The oval regime, NEAR_EXTREMAL §4. There Φ_γ + εc_γ = 0, with Φ_γ → C₀ν² + H(μ) up to a positive factor, and the B-criterion is taken along rays: |∂_rΦ| > B_r|Φ|.
2. The bounded-τ charts of BOUNDED_DEFICIT §4, with an explicit C¹ rate. Experiment 2 measured O(1/l).
3. The two-long-sides chart near D, NEAR_EXTREMAL §5, where the centre angle is the regular coordinate.
4. The near-peak window of [PHASE_COORDINATES.md](../../../PHASE_COORDINATES.md).

None of these has explicit constants in the notes.

## 3. Gaps, and what is certified

[ho_gaps.txt](ho_gaps.txt) has, for every criterion and every ε_h, the gap levels with the range of uncovered orders. It also has a per-order table comparing two levels:

- K_c(n), the last grid level up to which the criterion covers order n;
- K_h(n), the start of the upper part of order n.

Summary (n ≥ 4; the level γ = 0.06 is excluded as inconclusive for tubes):

| criterion | ε_h = 10⁻² | 5·10⁻³ | 3·10⁻³ | 2·10⁻³ |
|---|---|---|---|---|
| E1 rule, tube ½ (K ≤ 0.0436) | 8 levels, K 0.0385–0.0436, orders 5–15 | 2 levels (0.0433, 0.0436), orders 12–15 | none | none |
| E1 rule, tube 0.8 (K ≤ 0.0436) | 4 levels, K 0.042–0.0436, orders 7–14 | 1 level (0.0436), order 14 | none | none |
| scaled tube ½ | 25 levels, K 0.031–0.04389, orders 4–49 | 16 levels, K 0.0385–0.04389 | 12 levels, K 0.041–0.04389 | 10 levels, K 0.0415–0.04389 |
| scaled tube 0.8 | 12 levels, K 0.041–0.04389, orders 7–38 | 8 levels, K 0.0415–0.04389 | 4 levels, K 0.042–0.04388 | none |
| medial tube | 8 levels, K 0.042–0.04389, orders 7–36 | none | none | none |
| radial (extreme arcs or whole curve) | none | none | none | none |

**Orders 4 and 5.**

| order | criterion | result |
|---|---|---|
| 4 | E1 rule | covered up to K = 0.035 (true edge in [0.035, 0.0355)); its upper part starts at 0.03462, so no gap |
| 4 | scaled ½-tube | fails at K = 0.031, 0.032 and 0.0345 |
| 5 | E1 rule (tube ½) | covered up to K = 0.038; upper part starts at 0.03888, so **gap** on [edge, 0.03888] with edge ∈ [0.038, 0.0385) |
| 5 | E1 rule (tube 0.8) | covered to 0.039, no gap |
| 6 | E1 rule (tube ½) | gap on [edge, 0.04099] with edge ∈ [0.0400, 0.0405) |

**Robustness.**
- The chart decides almost everything.
- Within the normal tubes, the factor and the coordinates (Euclidean in A, or scaled) move individual gaps by one order or 0.001 in K. For example, the scaled ½-tube is not even monotone in K at order 4.
- Lowering ε_h to 3·10⁻³ removes every E1-rule gap up to 0.0436. It does not help at the corner, where the tube reach tends to 2.4–4.7·10⁻³.
- The normalization (Φ_N against Φ~) changes only the B-criterion threshold (by up to a factor of 20, Experiment 1), which is not the binding limit.

**CERTIFIED (arb ball arithmetic, python-flint 0.9, outward rounding):**
1. [ho_cert_windows.txt](ho_cert_windows.txt): enclosures, at 160 bits, of the start K_h(n) of the upper part of order n, for n = 4–20 and ε_h = 10⁻², 5·10⁻³, 3·10⁻³ and 2·10⁻³. They come with τ_n(K_h(n)) and the depth at the Kerr resonance. Uniqueness follows from the monotonicity of K(m) (factor-wise sign of K′) and of ε_n(m). Examples:
   - K_h(4) = 0.0346238657 and K_h(5) = 0.0388804526 at 10⁻², each ± 5·10⁻¹¹;
   - K_h(4) = 0.0210163503 at 2·10⁻³.
2. [ho_cert_vertex.txt](ho_cert_vertex.txt): the corner numbers of §2.3.
   - At ε = 10⁻² the limiting Kerr vertex lies at |μ_K| = 0.635044084 ± 2·10⁻¹¹, which is 2.21434 ± 2·10⁻⁶ focal distances 1/(2C₀) = 0.286786860477.
   - The vertex condition |μ_K| < f/(2C₀) fails above ε = 0.00236419 (f = ½), 0.00375532 (f = 0.8) and 0.00467038 (f = 1), each ± 2·10⁻⁹.
   - Only the arithmetic is certified. The model rests on the mapping of §2.3 (WRITTEN ARGUMENT) and on C₀ from RATIO_INTERLACING.

**Not certified: none of the gaps** (task iv). Neither order 4 on [0.034, 0.0365] nor order 5 on [0.0375, 0.040] was certified. Two facts change the target:

- With the E1 rule, order 4 needs no certificate at all, because it is not a gap.
- In the radial chart there is nothing to certify at the hand-over: those (n, K) are inside the collar with a large margin.

What must be certified instead is the collar in a globally injective chart (H1). The cost is in §6.

## 4. Hand-over conditions for pieces 1–3

**Notation.**
- ε_n(K) = exp(−(n + 1)πγ/ω), K_n, M_n and τ_n(K) = b_n⁻² log(K_*/K), as in the brief.
- The hand-over depth is ε_h, a constant. 10⁻² works with the radial chart.
- Upper part of order n: K ∈ [K_h(n), M_n] with ε_n(K_h(n)) = ε_h. Certified values are in [ho_cert_windows.txt](ho_cert_windows.txt).
- n_h(K) = min{n : ε_n(K) < ε_h}.

Orders 0–3 are proved, and n ≥ N is covered by [FULL_PROJECTION.md](../../../FULL_PROJECTION.md) for an N that is not explicit. Given that, the program closes at every level once all five conditions below hold.

**H1 (piece 1, the full collar).** For every K ∈ [0.030, K_*) and every n ≥ max(4, n_h(K)) with K < K_n, the whole order-n fiber at K is one circle through its two Kerr resonances. That includes both extreme ends and the interior slope range.

- **It must hold above 0.034 as well.** For example:
  - ε₅ < 10⁻² for all K < 0.03888;
  - ε₁₁ < 10⁻² for all K < 0.04351, and at K = 0.034, τ₁₁ ≈ 990, far outside any piece-2 window.
- **The chart.** The certificate must use a transversal chart that is injective where it is used.
  - With rays from c(K) the floating-point map has no gap.
  - With normal tubes H1 fails at the gaps of §3 unless ε_h is lowered.
- **Piece 1's draft.** In its draft README at the time of writing, piece 1 proves a passage lemma (depth-monotonicity in the deep part along normal families) for K ≤ 0.034. Its full graph property is reached only from n₁(K) ≈ 11–17, in floating point. So with certificates alone, the band 4 ≤ n < n₁(K) below the upper parts is still open even at K ≤ 0.034.
  - The deep lemma should carry over to rays, since only transversality to the stable curve is used there.
  - The moderate-depth band is exactly where the radial chart helps.

**H2 (piece 3).** For 4 ≤ n < n₁, the order-n space over [K_h(n), M_n] is a closed disk: one circle at each K < M_n, a point at M_n, no other critical point of K. The near-peak chart is included.

**H3 (piece 2).** For n ≥ n₁, the same statement over τ ∈ [τ_n(M_n), τ_n(K_h(n))]. So T₂(n) ≥ τ_n(K_h(n)):

| ε_h | n = 12 | n = 20 | n → ∞ |
|---|---|---|---|
| 10⁻² | 32.4 | 26.3 | 17.3 |
| 3·10⁻³ | 79.8 | 65.9 | 43.8 |
| 2·10⁻³ | 103.5 | 85.9 | 57.4 |

The near-peak window 15/4 + δ₂ must overlap the convergence window from below.

**H4 (corner, piece 1 or 2).** The scaled collar statement SC of §2.3, uniformly for γ ≤ γ₀, with ε_c ≥ ε_h. Piece 1's certified collar must then reach up to K(γ₀).

**H5 (overlap, all).** At every K, n_c(K) ≤ max(4, n_h(K)) for the orders present. Equivalently, for each order, K_c(n) ≥ K_h(n).

- Coverage of whole fibres level by level suffices to exclude detached families: a detached component would contain a whole fiber at some level.
- So the overlap only has to hold on closed sets, and no open overlap is needed for gluing. In practice a margin of one grid step in K, or a factor of about 1.5 in depth, guards against the resolution limits of §5.

**Choosing ε_h.**
- **With the radial collar**, choose ε_h to make the upper parts cheap. The collar covers depth 0.055–0.2 at every level computed. So the upper parts can shrink towards the near-peak windows, which matters because piece 3 estimates about 3·10⁴ core-hours per full upper part at ε_h = 10⁻² (its draft README). The binding cost moves to certifying the collar at moderate depth.
- **With the E1 normal tube**, the rule is ε_h(K) ≤ the depth of the lowest covered order:
  - 3·10⁻³ is enough up to K = 0.0436, but then K_h(4) = 0.0250 and K_h(5) = 0.0330;
  - below 2.4·10⁻³ is needed as K → K_*.

## 5. Reliability

**Reliable (floating point):**
- The shots, the stable curves and the integer-level crossings. They use Experiment 1's shooter, which was validated there against the census to 10⁻¹³. The re-run reproduces Experiment 1's n₀ exactly at its six levels in [0.030, 0.040].
- The star shape of the stable curve from c(K), at all 31 levels.
- The radial single-crossing property, re-checked with denser sampling at three levels and with another centre at two levels (K = 0.038 and 0.0436).
- The limiting curves. They use Experiment 2's limit code, and their large-τ limit independently reproduces the oval with C₀ = √30/π.

**Choices, not facts:**
- The extreme-arc cut (r > 0 on the stable shot).
- The tube definitions.
- The centre of the radial chart. Any centre from which the curve is star-shaped and the level sets are radial graphs would do. c(K) is natural because at every even order's peak (K_n = M_n) the order set collapses onto it. *(Reviewer correction, after [the radial-phase study](../../new-lines-2026-12-17/radial-phase/README.md), §1 and §7, finding 3: this holds for the integer levels used here. For a statement at all levels of a phase, the centre is not free. Θ is monotone on every ray near a point p only if p is a critical point of Θ. For every smooth phase with these integer levels, c(K) is a critical point at the even resonances, where the order set is the single point c(K). At the odd resonances c(K) lies on a regular order curve, so the phase takes values below Θ(c) arbitrarily close to c(K). Elsewhere, whether c(K) is critical, and where the minimiser of Θ lies, depend on the convention. What holds from c(K) for every phase is the superlevel statement S(K): along every ray, Θ increases wherever it exceeds its value at c(K). In floating point that study finds S(K) at all 21 of its levels, with the section at 0.6, and it covers every order with K < K_n at once.)* *(Update: S(K) holds on that study's sampled rays only. It fails in the narrow A_dbl windows of the second note under §1. The convention-free replacement is the critical-value certificate of [the critical-value study](../../new-lines-2026-12-17/critical-values/README.md). It needs no centre and no rays: an order set can change topology only at a critical point of the phase with an integer value, and such points are the same for every phase.)*
- Using integer levels only. The real phase between integers is a staircase for shallow shots (Experiment 1, finding 3), so its monotonicity along rays was not used.

**Limitations:**
- **Ray density.** About 400 rays per level and 90 log + 130 linear samples per ray. A detached component smaller than the ray spacing, about 0.05 scaled units (≈ 0.015 in log g, log p at K = 0.034), would be missed, as would two crossings closer than one sample spacing.
- **Near A_dbl.** Levels deeper than about 10⁻⁵ at K = 0.034 are compressed below the resolution of the extra rays.
- **Not computed.** The interior slope range (TAIL_STABILIZATION's rectangles) is seen only through these rays; the two-wing constants of [FIXED_K_TAIL.md](../../../FIXED_K_TAIL.md) §5 were not computed. Critical points of the real phase between integer levels were not tested. *(Reviewer note, revised after [the critical-value study](../../new-lines-2026-12-17/critical-values/README.md), which searched for them systematically, saddles included, at 32–66 levels from K = 10⁻⁹ to γ = 0.06. Apart from the basin minimum, all critical points found lie strictly between integer levels and depend on the phase convention:*
  - *It: a min/saddle pair, values 2.247–2.350, for K ≤ 1.07·10⁻³; a second pair, values 0.580–0.615, for K ≤ 1.433·10⁻⁴; and a saddle next to the G ≥ 1 sliver, values 1.657–1.673.*
  - *Θ with f = ½: one pair, values 2.137–2.224, for K ≤ 1.14·10⁻³.*
  - *Θ with f = 0.6: none.*

  *The "isolated pairs next to A_dbl" that an earlier version of this note cited from the radial-phase study are not critical points: only the derivative along the ray vanishes there. The basin minimum crosses each integer exactly at the known top, K_n or M_n.)*
- **The corner** rests on the leading-order mapping of §2.3, checked against finite K to 0.2–16 %.
- **Odd orders.** Those with K_n < K ≤ M_n (relative width below 10⁻⁶ in K for n ≥ 5) were not resolved by the grid. They belong to the near-peak chart. *(Reviewer correction, after [the radial-phase study](../../new-lines-2026-12-17/radial-phase/README.md), §1 and §7, finding 2, and [the counterexample search](../../new-lines-2026-12-17/counterexample/README.md), §1: the radial statement from c(K) is false there, not merely unresolved. In these windows the order-n set is a small closed curve that does not surround c(K). Rays from c(K) cross it twice or not at all: 156 of 420 rays at K = 0.0384857, in the order-1 window, which the reviewer recounted. So the near-peak chart must take these windows; the radial chart cannot. That study writes C_n for M_n.)*

## 6. What remains, with cost

1. **H1, with a globally injective chart, certified.**
   - The deep part: piece 1's passage lemma, with the normal family replaced by rays from c(K). That means the B-criterion along rays, |∂_rΦ| > B_r|Φ| with B_r ≥ |∂_r log c_n|. Hours to days, if the lemma's constants do not use the normal direction.
   - Moderate depth: a certified monotone-direction atlas, i.e. interval enclosures of the ray derivative of the phase on boxes. This is idea B of the strategy note, with a fixed direction. It needs the validated shooter and derivative enclosures used for order four ([four_patch.md](../../../research/detached/general/four_patch.md)) over one two-dimensional region per K-band. Days per band.
2. **H4, the scaled collar.** Either an explicit C¹ rate for BOUNDED_DEFICIT §4 and NEAR_EXTREMAL §§4–5, or a certified computation with γ as an interval variable after averaging (idea C). This is the largest open item: weeks.
3. **Task iv as posed** (certified continuation plus exclusion in a normal tube). For the actual E1-rule gaps (order 5 on [0.038, 0.0389] and order 6 on [0.040, 0.041]) it would take about 1–2 days per order with the existing order-four interval code. It is unnecessary if the radial chart is adopted.
4. **Floating point (hours).**
   - Dense radial checks at more levels near K_*.
   - Adaptive ray refinement near A_dbl.
   - A finer K-grid at the E1-rule edges: order 5 in [0.038, 0.0385] and order 6 in [0.040, 0.0405].
   - A direct search for critical points of the phase in the region.

## 7. Reproduce

All runs go in a scratch folder outside the repository. Nothing writes into this folder unless OUT points here. Python 3.13 with NumPy, SciPy, Matplotlib and mpmath; python-flint 0.9 for the certified scripts; clang++. The list of levels is in [ho_klist.txt](ho_klist.txt). Run times are on 2 processes on a loaded machine.

~~~sh
SCRATCH=/path/outside/the/repo
python3 -B ho_prepare.py $SCRATCH                   # copy + patch the Experiment 1/2 scripts into $SCRATCH/code, build the shooter
cd $SCRATCH/code
python3 -B ho_trace.py $SCRATCH "$(cat <this folder>/ho_klist.txt)" 2      # 62 traces, 1-3 min each per process
python3 -B ho_analysis.py $SCRATCH $SCRATCH/an      # collar map (ho_collar_map.txt), about 1 min
python3 -B ho_limit.py $SCRATCH/lim                 # limiting curves, star shape and nesting, about 2 min
python3 -B ho_limit.py $SCRATCH/lim tube            # limiting normal-tube reach, about 2 min
python3 -B ho_corner.py $SCRATCH $SCRATCH/an        # finite K against the limit, about 3 min
python3 -B ho_rays_dense.py $SCRATCH 0.034 2        # dense radial check, 10-20 min; also 0.0415, 0.043879210867
python3 -B ho_rays_alt.py $SCRATCH 0.038 $SCRATCH/an 2    # radial check from another centre; also 0.0436
python3 -B ho_dense_summary.py $SCRATCH $SCRATCH/an
sh run_exp1rule.sh python3 $SCRATCH/exp1rule        # Experiment 1 pipeline on 25 levels, about 1 h
python3 -B ho_report.py $SCRATCH/an/ho_rows.npy $SCRATCH/lim $SCRATCH/an $SCRATCH/exp1rule/dec_tube05.txt
python3 -B ho_windows.py $SCRATCH/an                # windows (mpmath)
python3 -B ho_cert_windows.py $SCRATCH/an           # CERTIFIED windows (arb)
python3 -B ho_cert_vertex.py $SCRATCH/an            # CERTIFIED limit-vertex numbers (arb)
~~~

## Remarks on the notes and on the depth-experiments README

- **"The binding limit is the geometry of the curve"** (depth-experiments README, "The two verdicts", reviewer's corrected sentence). This is true of the tube in Experiment 1, but it is a property of the chart, not of the order sets. In a radial chart the same order sets are single-valued graphs at every level computed. "Order four is not in the collar for K ≥ 0.036" should be read as "not in the normal tube".
- **The tube rule near K_*.** The rule min(0.3, ½ radius of curvature) in A = (log g, log p) does not scale. As K → K_* the curve shrinks anisotropically, by γ² in U and γ^{3/2} in F. The cap 0.3 becomes void and the curvature becomes direction-dependent. An extension of Experiment 1 towards K_* has to use scaled coordinates. Even then the curvature of the limiting oval at A_hom caps any normal tube at depth 4.7·10⁻³ (§2.3).
- **The constant C₀.** [NEAR_EXTREMAL_LIMIT.md](../../../NEAR_EXTREMAL_LIMIT.md) §2 leaves C₀ = 3Ω²A₀² in the oval (2) without a value. [RATIO_INTERLACING.md](../../../RATIO_INTERLACING.md) eq. (10) gives C₀ = 3Ω/π = √30/π. The large-τ limit computed here matches that value. A cross-reference would help.
- **The strategy picture of the upper parts as a separate corner.** It is misleading. In the axis plane the deep collar and the upper parts are level sets of one phase function on the region inside the stable curve. In floating point, at every level computed, each integer level set present with K < K_n is one closed curve, star-shaped about the lower homogeneous data c(K). (Reviewer correction: this said "K ≤ K_n"; see the note in §1. Star shape about c(K) also fails in narrow windows near A_dbl; see the second note there.)
- **The brief's "the overlap is only about a factor of two in depth near K ≈ 0.035–0.04".** On the fine grid the E1-rule overlap is negative at K = 0.0385 and 0.0405, for orders 5 and 6. At the six original Experiment 1 levels it happens to be positive.
