# PC-3461 · The small-K corner, 17 December 2026

The question. Box computations cannot reach K → 0, so a proof needs a limit statement there. What is proved about K → 0, what does the shooting region look like as K → 0, does the picture converge (uniformly in the order n), how do the four-crossing straight lines of [experiment.md §3](../../../research/detached/general/experiment.md) sit relative to rays from c(K), and what would a uniform statement for K ∈ (0, K_lo] need?

Labels: **CERTIFIED** (interval or validated arithmetic), **WRITTEN ARGUMENT** (a proof written here), **FLOATING POINT** (double-precision numerics). Nothing in this folder is CERTIFIED. PROJECT is the PC-3461 folder, SCRATCH the scratch folder of the runs (§9).

## 1. Verdict

1. **The small-K limit picture is simple, and most of it is regular** (§3; WRITTEN ARGUMENT for the structure, FLOATING POINT for the numbers).
   - In the K-independent chart Â = A − ⅓log(K/2)·(1, 1) the axis plane is the open simplex of jet directions, c(K) tends to the point (g : p : D) = (1 : 2 : 2), and the rays from c(K) are a fixed family of straight lines. As K → 0 every order set moves out to infinity in this chart.
   - **Interior** (the "second scaling region" of the brief, g, p, D = O(K^{1/3})): no order set. The phase tends to the constant It₀ = 0.5672 < 1, with deviation O(K^{1/3}) on every bounded set.
   - **Three corners** = the three faces g = 0, p = 0, D = 0 of the K = 0 jet octant. In face coordinates the picture is analytic in K at K = 0 and is converged to the plotting accuracy at K = 10⁻⁴ (stable curve: 10⁻³ at K = 10⁻⁴, < 10⁻⁴ at 10⁻⁶). The rays from c(K) become, in each corner, the parallel lines of constant ratio D/p, g/D or p/g, with a tilt that decays only like 1/log(1/K).
   - **Three edges** = the three large-slope-ratio passages of types 0, 1, 2 of [SLOPE_ARCS.md](../../../SLOPE_ARCS.md). On each, every order n ≥ α converges to one universal value of the active jet: g → 1, p → 2.544, D → 1.548. The order is carried by an ε^ν correction, ε ∝ √K, ν = (√5 − 1)/2; on the g → 1 edge the coefficient is λ_n of [AXIS_PARITY.md §6](../../../AXIS_PARITY.md), measured at K = 10⁻¹² as λ₀ … λ₄ = 1.167, 0.917, 0.849, 0.838, 0.836 (λ_n → 0.835 as n grows). The convergence in K is slow (still ≈ 6·10⁻⁴ per decade at K = 10⁻¹²).
2. **The census extends cleanly to K = 10⁻¹²** (§4, FLOATING POINT). At 9 levels 10⁻¹² … 10⁻⁵ (360 rays), and in dense sectors at A_dbl at 10⁻⁹ and 10⁻¹², every order present is one closed curve, crossed once by every **sampled** ray, with two Kerr marks; orders 0–8 … 0–12 on every ray, up to 15–16 on some; no island.
3. **But "one crossing per ray from c(K)" is false** (§6, FLOATING POINT, checked on dense grids with two shooters, which share their integrator, and five phase conventions). In the A_dbl tongue, rays from c(K) in angular windows of width 10⁻⁵–10⁻⁴ rad cross an order set three times:
   - K = 10⁻³ (a level of the earlier 61-level census): orders 7, 8, 9 and 10, on θ ∈ [2.81374, 2.81384], [2.80300, 2.80306], at 2.80778 and at 2.80566 (a scan with step 2·10⁻⁵ rad over [2.795, 2.830]);
   - K = 10⁻⁹, 10⁻¹², 10⁻²⁰: order 7, windows of width 2.1·10⁻⁵, 1.5·10⁻⁵, 8.6·10⁻⁶ rad;
   - in the K → 0 limit itself: the limiting lines of constant D/p cross the order-7 set three times for log(D/p) ∈ [0.7302, 0.7308];
   - moderate K, inside the range of the earlier census and of the radial-phase box program: K = 0.004, order 7 on θ ∈ [2.89848, 2.89856] (10⁻⁴ rad from the earlier review's near-miss ray); K = 0.01, order 9 on θ ∈ [2.99536, 2.99538] and order 14 at θ = 2.9877; K = 0.03, order 19 on a window of about 3·10⁻⁷ rad at θ = 3.2750937 (deep: u = 7.38; the three crossings are 2–7·10⁻¹² apart in A, 5·10³–2·10⁴ ulp, the most delicate case).
   So the failure is not confined to small K: it occurs throughout the tested range 10⁻²⁰ ≤ K ≤ 0.03, always in the A_dbl tongue. The census grids (2π/360, and 5.3·10⁻⁴ rad in the sectors) are too coarse to see these windows. The order sets are still single closed curves (no detached family is implied); they are not star-shaped from c(K) near A_dbl. This corrects the earlier counterexample and radial-phase reviews (§8).
4. **The four-crossing lines of experiment.md are compatible with one crossing per ray, and are not where the radial statement fails** (§5). Found at K = 10⁻⁷, 10⁻⁹, 10⁻¹² for orders 0–3 (and at 10⁻⁵ for order 3): three crossings near g = 1 at Z = 0.607, 4.69, 17.5 (limit roots 0.6079, 4.7053, 17.533) and one at g ≈ K^{0.87}. All 58 crossing points found lie on rays from c(K) that meet the order set once. WRITTEN ARGUMENT: in the scaled chart (X, Z) of experiment.md the rays from c(K) become the vertical lines Z = const (tilt O(K^{ν/2})), while the (g, p)-line is X = 3/2 + Z/4.
5. **Uniform in n** (§7). No uniform-in-n radial statement can hold: the tongue failures sit at orders 7–10 (K = 10⁻³, every order from 7 to 10), 7 (0.004), 9, 14 (0.01), 19 (0.03) and 7 (K ≤ 10⁻⁹), and presumably recur at all higher orders. What can hold, and what the notes partly provide, is: radial chart on the edges and the two regular corners (V2, V3), the ratio chart of [FIXED_K_TAIL.md](../../../FIXED_K_TAIL.md) / [TAIL_EXTERIORS.md](../../../TAIL_EXTERIORS.md) in the corner V1 that contains A_dbl. Costs in §7.

## 2. What the notes prove about K → 0

| note | statement | orders | constants |
|---|---|---|---|
| [ADS_COMPONENTS.md](../../../ADS_COMPONENTS.md) | compactness at fixed order as K ↓ 0; limits have G > 0 inside; no limit with G ≡ 0; two exceptional limits (L = P/G → 0: order 0 asymmetric, order 1 symmetric); all other limits have one simple end with G, P vanishing and at most one degenerate end of three types; finitely many components with comparable slopes | each fixed n | existential |
| [AXIS_PARITY.md §6](../../../AXIS_PARITY.md) | for g_n < g < 1 the completed order-n set at fixed g is one arc; 1 − g = ε^ν(λ_n + o(1)) in C² up to both ends, p = ε(1 − ρ)/(2√2g), D = ε(1 + ρ)/(2√2g), K = ¼ε²(1 − ρ²); K_max,n(g) ~ c_n(1 − g)^{1+√5}, c_n = λ_n^{−2/ν}/4 | each fixed n | g_n, λ_n existential (λ_n measured here, §3.4) |
| [SLOPE_ARCS.md](../../../SLOPE_ARCS.md) §2–4 | complete set at large slope ratio: min(3, n + 1) arcs, types α ∈ {0, 1, 2}, K = Ω_α²ε²(1 − ρ²), Ω₀ = Ω₂ = ½, Ω₁ = 1; §4: one small-K range for all orders, r_α,n(K) = (n + 1)(d(K) − d(0)) + ½log(1/K) + log(Ω_α β_{n−α}) + o(1) uniformly in n; comparable-slope components left undecided | all n, uniform | K₁, C existential |
| [TAIL_EXTERIORS.md](../../../TAIL_EXTERIORS.md) | n ≥ N, 0 < K ≤ K₁: exactly three ratio maxima r₀ > r₁ > r₂ above a_n + C, exact counts there; one point of each sign for \|r\| ≤ a_n − C; unresolved only in \|\|r\| − a_n\| ≤ C, uniformly as K ↓ 0 | n ≥ N | N, C, K₁ existential; uses a certified connection |
| [TAIL_ZERO.md](../../../TAIL_ZERO.md) | n ≥ N: the order-n surface is smooth with a compact completion over K = 0; all critical values of K other than M_n lie within Ce^{−cn} of a finite set E ∪ {0}; extra-circle counts m_±(K) stabilize as K ↓ 0 | n ≥ N | existential; m_±(0+) not computed |
| [RAY_BOUNDARY.md](../../../RAY_BOUNDARY.md) | on fixed jet directions d (K varying), near the edges A (D = 0), B (p = 0) and all three vertices of the direction simplex, each order set has exactly one point, regular, K increasing with order; only a compact part of the edge C (g = 0) is left, and for large orders only d_* = A_dbl | all n | neighbourhoods and cutoffs not numerical; uses SIMPLE_RAYS (computer-assisted) |
| [SMALL_K_COUNTS.md](../../../SMALL_K_COUNTS.md) | exact signed diagram at every fixed 0 < K < δ for order 0 (both signs) and order 1 (negative sign); nothing for positive order 1; compact detached components not excluded | 0, 1 | δ existential |
| [experiment.md §3](../../../research/detached/general/experiment.md) | for fixed n and small K a straight line in (g, p) meets the Kerr-attached negative-sign order-n locus at least four times | each fixed n | threshold depends on n |

None of these gives a numerical K_lo. None is a statement about rays from c(K).

## 3. The limit picture

### 3.1 The exact chart (WRITTEN ARGUMENT)

With D = K/(2gp), the axis plane A = (log g, log p) at fixed K is the surface gpD = K/2 of the jet octant. Put t = (K/2)^{1/3} and Â = A − (log t, log t). Then (log g/t, log p/t, log D/t) sum to zero, so Â is a K-independent log-barycentric chart of the open simplex of jet directions (g : p : D), the simplex Δ of RAY_BOUNDARY.

- c(K) = (log m₋, log 2m₋(1 − m₋)) has m₋ = t·4^{−1/3}(1 + O(t)), so Â_c(K) → (−⅔log 2, ⅓log 2): the direction (1 : 2 : 2).
- Rays from c(K) are straight lines in Â through Â_c(K): up to O(K^{1/3}) a **fixed** family.
- The vertices of the region (corners of the "curved triangle" of the earlier census) lie at Â ≈ ⅓log(1/K)·(−2, 1), (1, −2), (1, 1): the faces g = 0, p = 0 and D = 0 of the octant. Its sides are the edges of the octant. In A/log(1/K) the region converges to the triangle {a ≤ 0, b ≤ 0, a + b ≥ −1} (figure, panel a).

### 3.2 The interior: no orders

**Limit problem** (WRITTEN ARGUMENT). With G = tG̃, P = tP̃ and t → 0: Q'' = −2, so Q = x(1 − x), and with F = log G̃, B = log P̃
  (QF')' = −2 + e^{B−F},  (QB')' = −e^{B−F} + 2e^{−F−2B},
a Toda-type system whose constant solution G̃ = 4^{−1/3}, P̃ = 2G̃ is c(K). The mode equation (Q⁴w')' = (6 − 28G)Q³w loses its G-term, so the left mode no longer depends on the scaled profile. This explains a constant limiting phase on bounded sets of Â; the right-end layer (where G̃ can grow like a power of 1 − x) is not controlled here, so this is a sketch, not a proof.

**Numbers** (FLOATING POINT, [interior.txt](interior.txt)). It(c(K)) = 0.5824, 0.5704, 0.5679, 0.5673 at K = 10⁻⁵, 10⁻⁷, 10⁻⁹, 10⁻¹² (limit It₀ = 0.5672). On the circle of log-radius 2 about c(K) the largest deviation from It(c) is 0.136, 0.053, 0.023, 0.0046, 0.0005 at K = 10⁻⁵, 10⁻⁶, 10⁻⁷, 10⁻⁹, 10⁻¹²: a factor 10^{1/3} per decade, i.e. O(K^{1/3}) at fixed radius. So It < 1 on the disk of radius 3 from K = 10⁻⁶ on (deviation 0.41), on the disk of radius 4 from 10⁻⁸ on (0.32); the radius free of orders grows like ⅓log(1/K). This is consistent with ADS_COMPONENTS (no fixed-order limit with G ≡ 0).

### 3.3 The corners: faces of the K = 0 octant

**Charts** (WRITTEN ARGUMENT). Corner V1 (face g = 0, contains A_dbl = (p, D) = (¼, ½)): coordinates (log p, log D). V2 (face p = 0): (log g, log D). V3 (face D = 0): (log g, log p). In these coordinates the small jet is K/(2·product of the other two), so the shot depends on K only through that jet and through m₊(K) = ½ − O(K) in the side witness and the phase frame. The axis germ (in Q, G, W) and the s-system of UNIFORM_SHOT (6) are polynomial; 1/G and 1/P enter only the side witness, evaluated from the first step on, where G ≈ p·10⁻⁴ > 0. So the face picture is analytic in K at K = 0 (WRITTEN ARGUMENT, away from the stable curve). FLOATING POINT check ([facecheck.txt](facecheck.txt)): It at five face points near A_dbl changes by ≤ 4·10⁻⁷ from K = 10⁻⁹ to 10⁻¹², and by < 10⁻⁹ from 10⁻¹² to 10⁻⁸⁰.

**Rays become parallel lines** (WRITTEN ARGUMENT). A ray from c(K) meets a fixed bounded set of a corner chart only if its direction is within O(1/log(1/K)) of the corner direction (−2, 1), (1, −2) or (1, 1) in A. In face coordinates those directions are the lines of constant D/p, g/D and p/g. In V1 the rays near A_dbl have face slope s(K) = (L/3 − log 2)/(L/3 − log 4), L = log(1/K): 1.76, 1.28, 1.13, 1.09, 1.05 at K = 10⁻³, 10⁻⁵, 10⁻⁹, 10⁻¹², 10⁻²⁰; the limit lines have slope 1.

**Numbers** (FLOATING POINT; [lines_analysis.txt](lines_analysis.txt), [lines_converge.txt](lines_converge.txt), figure panels b–d). Parallel-line censuses (sk_lines.py; 239 lines in V1 with log(D/p) ∈ [−4, 5], dense on [0.4, 1.0]; 121 lines in V2 and V3) at K = 10⁻³, 10⁻⁴, 10⁻⁶, 10⁻⁹, 10⁻¹²:
- On the corner proper (|κ − κ_mid| ≤ 2) the stable curve moves by 0.0099, 0.0010, < 10⁻⁴ (V1) between K = 10⁻³, 10⁻⁴, 10⁻⁶ and 10⁻¹²: O(K). The order crossings agree to the interpolation floor of the census (0.006 in σ for orders 1–8, 0.02–0.06 for order 0, whose crossing slope is small).
- At the census sampling every sampled line meets every order 0–10 once with positive slope. Sampling hides narrow features, see §6: resolved, the V1 lines with log(D/p) ∈ [0.7302, 0.7308] meet order 7 three times.
- Along the lines It is not monotone at non-integer levels: decreasing runs on 52/239 V1 lines (largest 0.59, all in the tongue), on 94–98/121 V2 lines (≤ 0.032, at It ≈ 2.25: the shallow second minimum of the earlier census, which therefore persists in the limit) and on 14–66/121 V3 lines (≤ 0.008, at It ≈ 0.60, below every order) ([lines_mono.txt](lines_mono.txt)).

V2 and V3 are the open edges B and A of RAY_BOUNDARY's simplex. Its §2 gives, at fixed order and on compact ratio ranges, the chart a = a(q, K) with ∂_s K > 0 at fixed q: the order set is a graph over the ratio q, so each limiting line meets it once, and the rays (tilt O(1/L), C¹-close) do too for K small (WRITTEN ARGUMENT, given that chart and its C¹ bounds). Its part 2 makes this uniform in n on compact parts of A and B. V1 is the open edge C, which RAY_BOUNDARY leaves open, and it is where the statement fails.

### 3.4 The edges: universal active jets

Each side of the curved triangle is a passage in which the first slope degenerates (SLOPE_ARCS types α = 0, 1, 2; slope ratio near its maximum r_α ≈ a_n + ½log(1/K), FLOATING POINT check below). Data: [edges.txt](edges.txt), figure panel e.

| edge | active jet → | orders | correction | measured at K = 10⁻¹² |
|---|---|---|---|---|
| g → 1, p, D → 0 (type 0) | g → 1 | all n | 1 − g = λ_n ε^ν, ε = √(2g)(p + D), flat in ρ = (D − p)/(D + p) | λ₀ … λ₈ = 1.1670, 0.9166, 0.8486, 0.8380, 0.8357, 0.8353, 0.8352, 0.8352, 0.8352; spread over \|ρ\| < 0.8: 0.2 % |
| p = O(1), g, D → 0 (type 1) | log p → 0.9334 (p = 2.544) | n ≥ 1 | ∝ K^{ν/2} at the middle (deficit 0.172, 0.036, 0.0083, 0.0020, 0.0006 at K = 10⁻³, 10⁻⁵, 10⁻⁷, 10⁻⁹, 10⁻¹¹) | order 0 (exceptional): log p → 0.21 |
| D = O(1), g, p → 0 (type 2) | log D → 0.4366 (D = 1.548) | n ≥ 2 | ∝ K^{ν/2} (deficit 0.30, 0.063, 0.0145, 0.0034, 0.0008) | orders 0, 1 (exceptional): log D → −0.35, −0.10 |

The exceptional orders are those of RAY_BOUNDARY §3's table (p active: n = 0; D active: n = 0, 1). The λ_n are still drifting by ≈ 6·10⁻⁴ per decade at K = 10⁻¹², so the K → 0 values are larger by an unknown small amount. The type-1 and type-2 exponents ν/2 are fitted, not derived.

**Rays cross the edges once at fixed n** (WRITTEN ARGUMENT for type 0, from AXIS_PARITY §6). In the type-0 chart the order set is the graph g = 1 − ε^ν(λ_n + o(1)) over (ε, ρ). A ray from c(K) crosses the layer at fixed log p up to O(K^{ν/2}) and at a direction bounded away from the layer's tangent (its slope in A is between −1/2 and 1 there). Along the ray, (ε, ρ) change by O(1 − g) relative, while 1 − g changes at unit rate; with the C² control of AXIS_PARITY (∂_ρ and ε∂_ε of the error bounded up to both ends), d(g − g_n(ε, ρ))/dg = 1 + O(ε^ν) > 0. So each ray meets the order-n set once in the chart, for K small depending on n. Types 1 and 2 follow the same way from SLOPE_ARCS §2 provided its incoming map has the analogous derivative control (stated there for "two derivatives in v, ρ, ε∂_ε"). Uniformity in n is not in AXIS_PARITY; TAIL_EXTERIORS gives the large-ratio arcs for n ≥ N but not the derivative bounds needed here.

**Where the slope-ratio bands sit** (FLOATING POINT, K = 10⁻⁹). Along each order curve r = log(k_R/k_L) has three maxima, at the middles of the three edges (n = 2: 12.5, 11.3, 9.2 on the 360-ray grid; the differences 1.2 and 2.1 compare with 0.93 and 2.32 predicted by TAIL_EXTERIORS (2) for large n), dips to ≈ a_n − 0.7 at the corners V2 and V3, and swings to ≈ −a_n in V1 at A_dbl. So the corners V2, V3 are the "+a_n" bands and the A_dbl tip the "−a_n" band of TAIL_EXTERIORS. The two Kerr marks of every order sit at V3 (g ≈ p ≈ 0.5) and in V1 next to A_dbl.

### 3.5 Is the convergence uniform in n? (FLOATING POINT)

- **Interior:** trivially (no orders).
- **Corners:** the face picture is analytic in K, and the stable curve converges at O(K); the crossings of orders 1–8 agree across K = 10⁻⁴ … 10⁻¹² to the interpolation floor, with no growth in n. Near the stable curve the levels compress geometrically (slopes dIt/dσ grow from about 1 at order 0 to 10⁵–10⁷ at order 10, [lines_slopes.txt](lines_slopes.txt)), so uniform convergence of the level sets in n needs a collar statement at the face stable curve; this was not attempted.
- **Edges:** the active jet converges at the same rate for every order (the drift of λ_n between K = 10⁻⁹ and 10⁻¹² is 0.0026–0.0029 for every n ≤ 8), but the order spacing λ_n − λ_{n+1} = 0.25, 0.068, 0.011, 0.0023, 0.0004, 0.0001 decays like e^{−d(0)} ≈ 0.2 per order. In absolute terms the convergence is uniform in n; relative to the order spacing it is not, so the edge charts must separate orders through the depth (as in the passage charts), not through λ_n.

## 4. Census extension to K = 10⁻¹²

cx_census.py unchanged (360 rays, 2 workers, 37 s per level). Reproduction: K = 10⁻⁵ agrees bitwise with the stored census on all 68 214 common samples (the stored file has 58 more refinement samples from its patch history); the analysis line agrees with census_table.md (orders 0–12 on every ray, least transverse 0.84 (1.42)).

| K | min It | orders on every ray | on some ray | rays with 0 or ≥ 2 crossings | Kerr marks | islands | least transverse dIt/du (median) |
|---|---|---|---|---|---|---|---|
| 3·10⁻⁶ | 0.575 | 0–11 | 16 | 0 | as expected | 0 | 0.51 (1.42) |
| 10⁻⁶ | 0.573 | 0–11 | 16 | 0 | as expected | 0 | 0.77 (1.42) |
| 10⁻⁷ | 0.570 | 0–10 | 15 | 0 | as expected | 0 | 0.69 (1.42) |
| 10⁻⁸ | 0.568 | 0–10 | 15 | 0 | as expected | 0 | 0.29 (1.42) |
| 10⁻⁹ | 0.568 | 0–9 | 15 | 0 | as expected | 0 | 0.84 (1.43) |
| 10⁻¹⁰ | 0.567 | 0–9 | 15 | 0 | as expected | 0 | 0.53 (1.43) |
| 10⁻¹¹ | 0.567 | 0–8 | 15 | 0 | as expected | 0 | 0.83 (1.43) |
| 10⁻¹² | 0.567 | 0–8 | 15 | 0 | as expected | 0 | 0.83 (1.43) |
| sector at A_dbl, 10⁻⁹ (600 rays, ±0.16 rad) | 0.568 | 0–14 | 15 | 0 | n/a | 0 | 0.30 (1.42) |
| sector at A_dbl, 10⁻¹² | 0.567 | 0–13 | 15 | 0 | n/a | 0 | 0.26 (1.42) |

Files: [census_table_small.md](census_table_small.md), [analysis_small.txt](analysis_small.txt), [components_small.txt](components_small.txt), [analysis_sector.txt](analysis_sector.txt), [components_sector.txt](components_sector.txt).

- **Precision.** Fine to 10⁻¹². At 10⁻¹² 20 samples beyond the analysis cut (u > 11) land on the escape side (stable curve located to about one ulp); the lift check rises to 9·10⁻⁴ (5·10⁻⁶ at 10⁻⁹). Orders on every ray decrease with K only because the fixed relative depth cut 10⁻¹¹ρ_s corresponds to fewer orders when ρ_s grows. Below K ≈ 10⁻³⁶ cx_lib.lower_root fails (its bracket starts at 10⁻¹²); the face computations of §6 at 10⁻²⁰ are unaffected.
- **Decreasing runs** of It between integer levels persist at every level (103–247 runs). They are of three kinds: a few rays in the tongue at A_dbl (drops up to 0.58); a band along the D-active side, θ ≈ 3.0–5.1, at It ≈ 2.26–2.31 (drops ≤ 0.03: the shallow second minimum of the earlier census, between the exceptional order 1 and order 2 there); and at K = 10⁻¹² tiny drops (≤ 0.002) on the plateaus It ≈ n + 0.66 of the p-active side, where It has become a staircase. The census flags none as crossing an integer; §6 shows that in the tongue this is a sampling effect.

## 5. The four-crossing lines of experiment.md §3

sk_fourline.py, [fourline.txt](fourline.txt), figure panels f–h. λ_n(K) is measured on the census (median of (1 − g)/ε^ν on |ρ| < 0.3), the line X = 3/2 + Z/4, X = (1 − g)/(λ_n K^{ν/2}), Z = √2p/√K, is shot from p = 0+ down to g = 10⁻⁴K^{(1+ν)/2}, and each crossing of It = n + 1 is located. For every crossing the census ray from c(K) through it is computed (stable-curve bisection, depth samples, refinement) and its crossings of the same level are counted.

| K | orders with 4 crossings | Z of the three near-g = 1 crossings (order 1) | fourth crossing (order 1): log g, log p |
|---|---|---|---|
| 10⁻⁵ | 3 only (orders 0–2: 2 crossings) | 0.619 only | −10.25, −1.09 |
| 10⁻⁷ | 0–3 | 0.607, 4.97, 14.7 | −14.39, −1.95 |
| 10⁻⁹ | 0–3 | 0.606, 4.70, 16.9 | −18.32, −2.83 |
| 10⁻¹² | 0–3 | 0.607, 4.69, 17.5 | −24.03, −4.15 |

- Limit roots of (Z + 1/Z)^ν = 3/2 + Z/4: 0.6079, 4.7053, 17.533. The measured crossings converge to them.
- The fourth crossing lies on the D-active edge (log D ≈ −0.15 at 10⁻¹², the exceptional order-1 value), with g ≈ K^{0.87}, as experiment.md predicts (g = O(K^{(1+ν)/2})).
- **For every (K, n) the crossings lie on different rays from c(K), and each of these 58 rays meets the order set exactly once.** At K = 10⁻⁵ the theorem's three near-g = 1 crossings are not yet present for orders 0–2: the threshold "K small depending on n" is below 10⁻⁵ there and between 10⁻⁷ and 10⁻⁵.

**Why these are compatible** (WRITTEN ARGUMENT). Along a ray from c(K) with angle θ, log p − log p₀ = tan θ (log g − log g₀) and log g = −λK^{ν/2}X + O(K^ν X²), so log Z = log Z₀ − tan θ·λK^{ν/2}(X − X₀) + O(K^ν). The rays reaching the g → 1 edge have |tan θ| ≤ 1 + o(1). On X ≤ X_max the ray is therefore the vertical line Z = Z₀ up to a relative error O(K^{ν/2}X_max). The limiting order set X = (Z + 1/Z)^ν is a graph over Z, so it meets each such line once; the line X = 3/2 + Z/4 has dZ/dX = 4 and meets the graph three times. Panels f–g draw the actual rays through the three crossings: vertical to the eye. A straight line in (g, p) is a curve in the axis plane (panel h); convexity in (g, p), which experiment.md refutes, and star shape from c(K) in A are different properties.

## 6. Triple crossings in the A_dbl tongue

### 6.1 Finding (FLOATING POINT)

Along the order sets, in the corner V1 near A_dbl, It has dips: a local maximum followed outward by a local minimum, of size 10⁻³–0.6. A dip moves continuously with the ray angle and slides through the values of It, so when it passes an integer level the ray meets that order set three times. Resolved by a 1-D search on each ray (sk_dip.py) and checked on dense uniform grids (sk_triple.py):

| K | ray from c(K): θ | level (order) | crossings at u = −log₁₀(distance/ρ_s) | slope ratio at the three crossings |
|---|---|---|---|---|
| 10⁻³ | 2.813780 | 8 (7) | 4.130652, 4.134825, 4.152002 | −6.10, −4.36, −2.93 |
| 10⁻³ | 2.803000 | 9 (8) | 4.8297242, 4.8297923, 4.843899 | (two crossings 7·10⁻⁵ apart; It peaks at 9.000099) |
| 10⁻⁹ | 2.703212 (D/p = e^{0.7305}) | 8 (7) | 4.588881, 4.592432, 4.612431 | −6.25, −4.52, −2.84 |
| 10⁻¹², 10⁻²⁰ | through D/p = e^{0.7302 … 0.7308} | 8 (7) | dips 8.0027/7.9996 … 8.0003/7.9967 | |
| limit lines, K = 10⁻⁹ | constant D/p, log(D/p) ∈ [0.7302, 0.7308] | 8 (7) | dips 8.0027/7.9996 … 8.0003/7.9966 | |
| 4·10⁻³ | 2.898520 | 8 (7) | 3.8313262, 3.8351670, 3.8490384 | −5.41, −4.26, −3.05 |
| 10⁻² | 2.995370 | 10 (9) | 4.6647084, 4.6652273, 4.6668490 | −7.51, −6.33, −5.21 |
| 10⁻² | 2.987700 | 15 (14) | 7.7877871, 7.7878622, 7.7896996 | −10.29, −8.47, −5.42 |
| 3·10⁻² | 3.2750937 | 20 (19) | 7.3837903, 7.3838362, 7.3839998 | −10.00, −8.80, −7.55 |
| 3·10⁻² | 3.2750938 | 20 (19) | 7.3839417, 7.3840079, 7.3841167 | −10.13, −8.56, −7.72 |

Dense-grid checks of every row with θ given: [triple_checks.txt](triple_checks.txt) and [triple_0.03.txt](triple_0.03.txt) (at K = 0.03 the neighbouring rays 3.2750939–3.2750941 have the dip just above 20, which fixes the window); the first and third rows are drawn in [figure_triple.png](figure_triple.png). A second build of cx_shoot.cpp with Taylor order 20 and step factor 0.06 (instead of 28 and 0.16) gives the same crossings to 7 digits at K = 10⁻³ and 0.01. Angle scans of the tongue (sk_tongue.py, step 2·10⁻⁴ rad at K = 10⁻³ and 10⁻⁹, 10⁻⁴ rad at 0.01 and 0.03; [tongue_K0.001.txt](tongue_K0.001.txt), [tongue_K1e-09.txt](tongue_K1e-09.txt), [tongue_K0.01.txt](tongue_K0.01.txt), [tongue_K0.03.txt](tongue_K0.03.txt)) see only windows wider than their step: at 10⁻⁹ they find none, although the targeted scan finds one. With step 2·10⁻⁵ rad on [2.795, 2.830] at K = 10⁻³ ([tongue_K0.001_fine.txt](tongue_K0.001_fine.txt), 1751 rays) the scan finds direct triple crossings of every order from 7 to 10 (levels 8–11), none of orders ≤ 6 in that range. All counts are lower bounds.

**Checks.**
- At every sample of the dense grids: return side, both phases defined, lift check ≤ 10⁻⁸, max G ≤ 0.93 (inside UNIFORM_SHOT's domain).
- The three crossings coincide for It, It_raw (same section, raw angles) and UNIFORM_SHOT's I at the cut (to 5·10⁻⁵ in u; I is badly conditioned), and for the radial-phase study's shooter rp_shoot.cpp: Θ with f = ½ and f = 0.6 agree with It to 10⁻⁷ in u. Integer levels do not depend on the convention, so this is the order set itself. Caveat: the two shooters share the axis germ and the Taylor integrator (both copied from exp1_shoot.cpp); they differ in the phase (section, frame, transport of the right direction). No integrator independent of that code was used.
- The dips at K ≤ 0.01 (0.001–0.003 in It over Δu = 10⁻³–10⁻², distance changes of 0.2–2 % at 10⁻⁵ρ_s) are far above double-precision noise (It reproducible to about 10⁻⁸; second differences on a 5·10⁻⁶ grid are 10⁻⁵). The K = 0.03 case is the most delicate: dip 3·10⁻⁴ in It, crossings 2–7·10⁻¹² apart in A at |A| ≈ 3, i.e. 5·10³–2·10⁴ ulp.
- The three points on one ray have different slope ratios, so they are three different profiles of that order.

**Why the census did not see them.** The windows are 10⁻⁴ rad wide at 10⁻³ and 2·10⁻⁵ rad at 10⁻⁹; the census rays are 1.7·10⁻² rad apart, the sector rays 5.3·10⁻⁴. The census refines to |ΔIt| ≤ 0.2 (0.1 in sectors), and a dip of 0.003 between two samples is invisible.

**Not a detached family.** The component counts are unaffected; the order-7 set stays one closed curve with its two Kerr marks. The dip exists on an angular interval that strictly contains the straddling window, with its maximum and minimum continuous in θ (they slide down through the level as θ increases). At the two ends of the window the ray is tangent to the level set, once at the minimum and once at the maximum, so the three branches are joined pairwise there: an S-shaped fold of the single curve, not an island (WRITTEN ARGUMENT from the continuity, FLOATING POINT for the continuity itself). Near A_dbl the hairpin is slightly curved relative to the rays, so the order set is not star-shaped from c(K).

### 6.2 The limit K → 0

The corner V1 is K-independent to 4·10⁻⁷ below 10⁻⁹ (§3.3), and the triple crossing exists for the limiting lines (slope 1) and for the rays at K = 10⁻⁹ … 10⁻²⁰ (slopes 1.13 … 1.05). So it is a property of the K = 0 face problem, not a finite-K effect, and "one crossing per ray from c(K)" fails for all sufficiently small K (with windows shrinking only like the tilt, 1/log(1/K)). FLOATING POINT; how many orders are affected in the limit was not determined (at K = 10⁻³ every order from 7 to 10 is, and the scans only resolve windows wider than their step).

## 7. What a uniform-in-n statement for K ∈ (0, K_lo] would need

**The radial statement cannot be the target** (§6): it fails near A_dbl at every small K, and also at K = 0.004, 0.01 and 0.03, so this applies to the box program of the radial-phase study as well. A uniform statement must change chart there. A decomposition that matches §3 and the notes:

| region (K ≤ K_lo) | chart | what exists | what is missing | rough cost |
|---|---|---|---|---|
| interior, \|Â − Â_c\| ≤ R | none needed (no orders) | FLOATING POINT It ≤ It₀ + O(K^{1/3}e^{cR}) < 1 | a validated bound on It on a fixed Â-disk for K ∈ (0, K_lo], e.g. by certifying the core limit and an O(K^{1/3}) perturbation | days (one validated shooter run on a disk, plus the right-end layer estimate) |
| corners V2, V3 (faces p = 0, D = 0) | radial = constant-ratio lines | RAY_BOUNDARY §2 chart, uniform in n on compact ratio ranges (part 2); FLOATING POINT one crossing on all lines, no dips near integers | the tilt argument written with explicit C¹ bounds; explicit neighbourhood sizes (RAY_BOUNDARY's are existential) | a week of writing; boxes in (κ, σ, K) on [0, K_lo] if explicit sizes are wanted, since the face picture is analytic in K |
| edges (types 0, 1, 2) | (ε, ρ) passage charts | AXIS_PARITY §6, SLOPE_ARCS §2 at fixed n; TAIL_EXTERIORS large-ratio arcs for n ≥ N | derivative bounds uniform in n (for transversality to rays); explicit ε₀, N; the slow ε^ν convergence makes a direct computation at K = 10⁻⁴ unreliable (corrections 10–30 %) | weeks (analysis), the main analytic cost |
| corner V1 away from A_dbl | constant-ratio lines | FLOATING POINT; RAY_BOUNDARY leaves a compact part of edge C open | a K = 0 face computation (analytic in K, so boxes in (κ, σ, K)); where the tongue starts is not known | a rough guess: 10⁴ validated face shots for the orders above a deep-end collar |
| A_dbl tongue | slope ratio r (FIXED_K_TAIL/TAIL_EXTERIORS: one point of each sign for \|r\| ≤ a_n − C) | uniform in n for n ≥ N, K ≤ K₁ | the bands \|\|r\| − a_n\| ≤ C (the tip at A_dbl and the matching to V2/V3), explicit N, C, K₁; the low orders 4 … N−1 in the tongue | open; the hardest part |

**Cost of the next step.** The cheapest informative step is a tongue census in the ratio chart instead of rays: for K = 10⁻³ … 10⁻¹² and orders 4–15, follow each order curve through V1 and check that the slope ratio is monotone on each sign arc (FIXED_K_TAIL's claim) and that the arcs meet the radial chart transversally where they join it. About an hour of machine time with the follow mode of cx_extrema.py. A validated version needs the validated shooter with derivatives (1–2 weeks, as in the radial-phase study) plus, for uniformity, explicit constants in TAIL_EXTERIORS and TAIL_ZERO §6.

## 8. Errors and corrections in the notes and earlier reviews

1. **Counterexample review (§1, §5.1, §5.2) and the brief.** "Every order present is one closed curve in the A-plane, crossed once by every ray from c(K)" is false at K = 10⁻³, 0.004, 0.01 and 0.03 (four of its 61 levels; the others were not tested): at 10⁻³ the rays θ ∈ [2.81374, 2.81384] cross order 7 three times, θ ∈ [2.80300, 2.80306] order 8, θ = 2.80778 order 9 and θ = 2.80566 order 10; at 0.004 θ ∈ [2.89848, 2.89856] crosses order 7; at 0.01 θ ∈ [2.99536, 2.99538] crosses order 9 and θ = 2.9877 order 14; at 0.03 θ = 3.2750937–3.2750938 crosses order 19. The one-closed-curve part is unaffected. The statement holds only for the sampled rays.
2. **Counterexample review, runs_check.txt ("None crosses its integer twice").** At K = 10⁻³ its two runs at θ = 2.81347 (true extrema 8.00748/8.00613, above 8) and θ = 2.81401 (7.99668/7.99300, below 8) are the same dip on adjacent rays, on opposite sides of 8. By continuity a ray between them has the dip straddling 8: the triple crossing of item 1. Its K = 0.004 run at θ = 2.89843 (8.0016/8.0004) is the same feature: θ ∈ [2.89848, 2.89856] crosses order 7 three times.
3. **Radial-phase review, verdict item 5(b) ("None of these touches an integer level").** The isolated reversals within 3·10⁻³ rad of A_dbl are these dips; they do touch integer levels at nearby angles. Consequently S(K) and the integer-level radial statement fail in the A_dbl tongue, at least at K = 10⁻³, 0.004, 0.01, 0.03 and in the small-K limit. Its box-cost estimate (§6 there) assumed S(K); the A_dbl corner, which it already excluded from the boxes, now also needs a different chart for the integer levels.
4. **experiment.md §3.** No error. The three near-g = 1 roots and the fourth intersection at g = O(K^{(1+ν)/2}) are confirmed; for orders 0–2 the threshold lies between 10⁻⁷ and 10⁻⁵.
5. **AXIS_PARITY §6.** No error; λ_n is flat in ρ to 0.2 % at 10⁻¹² on |ρ| < 0.8. Its o(1) decays slowly (λ₁ = 0.900, 0.914, 0.917 at 10⁻⁵, 10⁻⁹, 10⁻¹²).
6. **The brief's "second scaling region" near c(K)** carries no order set as K → 0; it is the whole K-independent chart of §3.1, and the order sets leave every bounded part of it.

## 9. Files and replay

Scripts (all take paths as arguments; they import cx_census.py and cx_lib.py from the counterexample folder and, for cross-checks, rp_lib.py from the radial-phase folder, copied into the same SCRATCH/code folder):

| file | what |
|---|---|
| sk_cross.py | crossings of integer levels on census rays, with jets |
| sk_edges.py → [edges.txt](edges.txt) | the three edges: λ_n, active jets |
| sk_interior.py → [interior.txt](interior.txt) | It on circles about c(K) |
| sk_lines.py, run_lines.sh, run_more.sh | parallel-line censuses in V1, V2, V3; A_dbl sectors |
| sk_lines_analyze.py → [lines_analysis.txt](lines_analysis.txt), [lines_slopes.txt](lines_slopes.txt) | crossings per line, positions across K, slopes |
| sk_lines_mono.py → [lines_mono.txt](lines_mono.txt) | decreasing runs along the lines |
| sk_converge.py → [lines_converge.txt](lines_converge.txt) | convergence of the corners in K |
| sk_fourline.py → [fourline.txt](fourline.txt) | the lines of experiment.md §3 |
| sk_dip.py → dip_*.txt | dips resolved by 1-D search on lines or rays |
| sk_tongue.py, run_tongue.sh, run_tongue2.sh → tongue_*.txt | angle scans of the tongue |
| sk_triple.py → [triple_checks.txt](triple_checks.txt), [triple_0.03.txt](triple_0.03.txt) | dense-grid check of one triple crossing, both shooters |
| sk_facecheck.py → [facecheck.txt](facecheck.txt) | K-dependence of the corner V1 at fixed face points |
| sk_figure.py → [figure_small_k.png](figure_small_k.png) | figure: (a) rescaled plane, (b–d) corners, (e) g → 1 edge, (f–h) experiment.md lines |
| sk_figure_triple.py → [figure_triple.png](figure_triple.png) | two triple crossings, It along the ray |

~~~sh
OUT=<this folder>; CX=<counterexample folder>; RP=<radial-phase folder>; SCRATCH=/path/outside/the/repo
mkdir -p $SCRATCH/code; cp $CX/*.py $CX/cx_shoot.cpp $RP/rp_lib.py $RP/rp_shoot.cpp $OUT/*.py $OUT/*.sh $SCRATCH/code/
clang++ -O3 -std=c++20 -shared -fPIC $SCRATCH/code/cx_shoot.cpp -o $SCRATCH/libcxshoot.so
clang++ -O3 -std=c++20 -shared -fPIC $SCRATCH/code/rp_shoot.cpp -o $SCRATCH/librpshoot.so
export CX_LIB=$SCRATCH/libcxshoot.so; PY=python3; cd $SCRATCH
# census (37 s per level on 2 workers), analysis
$PY -B code/cx_census.py $SCRATCH/run 1e-5,3e-6,1e-6,1e-7,1e-8,1e-9,1e-10,1e-11,1e-12 360 2
$PY -B code/cx_analyze.py $SCRATCH/run analysis_small.txt; $PY -B code/cx_components.py $SCRATCH/run census components_small.txt
$PY -B code/cx_table.py $SCRATCH/run census > census_table_small.md
# corners (about 15 min), sectors (4 min)
sh code/run_lines.sh $PY $SCRATCH; sh code/run_more.sh $PY $SCRATCH
$PY -B code/cx_analyze.py $SCRATCH/run analysis_sector.txt sector; $PY -B code/cx_components.py $SCRATCH/run sector components_sector.txt
$PY -B code/sk_lines_analyze.py lines 10 > lines_analysis.txt; $PY -B code/sk_lines_analyze.py lines slopes > lines_slopes.txt
$PY -B code/sk_lines_mono.py lines > lines_mono.txt
$PY -B code/sk_converge.py lines > lines_converge.txt; $PY -B code/sk_converge.py lines 2 >> lines_converge.txt
# edges and interior (census of the counterexample study for K >= 1e-5 as a second folder)
$PY -B code/sk_edges.py run/census <counterexample census folder> > edges.txt
$PY -B code/sk_interior.py run/census <counterexample census folder> > interior.txt
# experiment.md lines (3 min)
$PY -B code/sk_fourline.py run/census fourline.npy 1e-05,1e-07,1e-09,1e-12 0,1,2,3 > fourline.txt
# tongue: dips on limiting lines and on rays, angle scans, dense checks
$PY -B code/sk_dip.py dip_1e-09.txt 1e-9 0.60,0.85,126 2
$PY -B code/sk_dip.py dip_fine_1e-09.txt 1e-9 0.7290,0.7330,41 2
for K in 1e-20 1e-12 1e-09; do $PY -B code/sk_dip.py dip_rays_fine_$K.txt $K 0.7270,0.7350,81 2 rays lines/lines_V1_K1e-12.npz; done
$PY -B code/sk_dip.py dip_theta_0.001.txt 0.001 2.8132,2.8142,51 2 theta
sh code/run_tongue.sh $PY $SCRATCH; sh code/run_tongue2.sh $PY $SCRATCH        # 6 min; 10 min + 15 min
$PY -B code/sk_dip.py dip_theta_0.01.txt 0.01 2.9950,2.9956,61 2 theta
$PY -B code/sk_dip.py dip_theta_0.004.txt 0.004 2.8970,2.9000,151 2 theta
$PY -B code/sk_dip.py dip_theta_0.03.txt 0.03 3.2746,3.2756,101 2 theta
$PY -B code/sk_dip.py dip_theta_0.03_fine.txt 0.03 3.275080,3.275100,201 2 theta
$PY -B code/sk_facecheck.py > facecheck.txt
export RP_SCRATCH=$SCRATCH        # dense checks with both shooters (1 min)
( $PY -B code/sk_triple.py 0.001 2.81378 4.10 4.18 801 8 theta triple_0.001.npz
  $PY -B code/sk_triple.py 0.001 2.803 4.8290 4.8450 3201 9 theta
  $PY -B code/sk_triple.py 1e-9 0.7305 4.55 4.65 1001 8 lines/lines_V1_K1e-12.npz triple_1e-09.npz
  $PY -B code/sk_triple.py 0.01 2.99537 4.660 4.672 2401 10 theta
  $PY -B code/sk_triple.py 0.01 2.9877 7.787 7.791 2001 15 theta
  $PY -B code/sk_triple.py 0.004 2.89852 3.822 3.862 2001 8 theta ) > triple_checks.txt
for th in 3.2750939 3.2750940 3.2750941 3.2750937 3.2750938; do $PY -B code/sk_triple.py 0.03 $th 7.382 7.387 2001 20 theta; done > triple_0.03.txt
# integrator variation: Taylor order 20, step factor 0.06
sed -e 's/NT = 28;/NT = 20;/' -e 's/return 0.16L\*rho;/return 0.06L*rho;/' code/cx_shoot.cpp > code/cx_shoot_alt.cpp
clang++ -O3 -std=c++20 -shared -fPIC code/cx_shoot_alt.cpp -o libcxshoot_alt.so
CX_LIB=$SCRATCH/libcxshoot_alt.so $PY -B code/sk_triple.py 0.001 2.81378 4.10 4.18 801 8 theta
$PY -B code/sk_figure.py $SCRATCH figure_small_k.png <counterexample census folder>
$PY -B code/sk_figure_triple.py figure_triple.png triple_0.001.npz 8 triple_1e-09.npz 8
~~~

Bulk data (census, lines, sectors: about 0.3 GB) stay in SCRATCH.
