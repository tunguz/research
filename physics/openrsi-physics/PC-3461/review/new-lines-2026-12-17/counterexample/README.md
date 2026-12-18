# PC-3461 · An adversarial search for a detached family at orders ≥ 4, 17 December 2026

Everything in this folder is **FLOATING POINT** (double-precision shooting and analysis). Nothing is CERTIFIED. *(Reviewer correction, after [the radial-phase study](../radial-phase/README.md), §7, finding 1: this said "long-double shooting". The shooter declares `long double`, but on the arm64 machine used that type is the 64-bit double (53-bit mantissa), so the shooting is in double precision. See also the note in §4.)* The few logical steps are WRITTEN ARGUMENT and are marked as such.

The brief: look for a detached family at orders ≥ 4 instead of trying to prove there is none, or map where none exists down to a stated resolution.

## 1. Verdict

**No candidate was found.** At every one of 61 levels of K from 10⁻⁵ to 0.04378, the following holds at the grid resolution:

- Every order present is **one closed curve** in the axis plane. That includes the orders present on every ray down to 10⁻¹¹ of the distance to the stable curve: 0–12 at K = 10⁻⁵, 0–18 at 0.02, 1–31 at 0.038, 4–60 at 0.04327 and 8–78 at 0.04378.
- It carries **two affine (Kerr) marks iff K < K_n**.
- **Order n is present iff K is below its known top**: K_n at even n, M_n at odd n.

The same holds at 6 levels repeated with 1440 rays, and in 8 dense sectors (600 rays on 0.32 rad) around the double end A_dbl. The search used about 8.6 million phase evaluations (two-pass shots of the full two-axis problem) and 3.5 million side-only shots.

**The search does detect markless closed curves (positive controls).**

- **Known odd-order circles.** At K = 0.03849, between K₁ and M₁, it finds the known order-1 circle, which has no Kerr mark and does not enclose c(K). At K = 0.0427654, between K₃ and M₃, it finds the order-3 one. Both are attached to Kerr only through K = K_n. See [centre_boxes.txt](centre_boxes.txt) and [components.txt](components.txt).
- **Known tops.** The minimum of the phase equals n + 1 exactly at the known tops:
  - at K_n for n = 0, 2, 4, 6;
  - at M_n of odd_maxima.csv for n = 1, 3, 5, 7;
  - to a relative 1.4·10⁻¹² or better ([peaks.txt](peaks.txt)).

**Coverage map.** Per level: [census_table.md](census_table.md). Components: [components.txt](components.txt), [components_1440.txt](components_1440.txt), [components_sector.txt](components_sector.txt). Picture: [figure_coverage.png](figure_coverage.png).

| K range | levels (rays) | orders on every ray (some rays) | islands | affine-mark mismatches | wrong orders present |
|---|---|---|---|---|---|
| 10⁻⁵ – 10⁻³ | 10 (360), 2 (1440) | 0–12/13 (to 16) | 0 | 0 | 0 |
| 1.5·10⁻³ – 0.0275 | 22 (360), 2 (1440) | 0–13 … 0–21 (to 25) | 0 | 0 | 0 |
| 0.028 – 0.04327 | 24 (360), 2 (1440) | lowest – 22 … 60 (to 67) | 0 | 0 | 0 |
| 0.0435 – 0.04378 | 5 (180) | lowest – 56 … 78 (to 88) | 0 | 0 | 0 |
| sectors at A_dbl, 10⁻⁵ – 0.038 | 8 (600 on 0.32 rad) | to 4–14 (to 11–26), depth 10⁻⁸ | 0 | n/a | n/a |

The 61 full-circle levels are:

- 10⁻⁵, 2, 3, 5·10⁻⁵, 10⁻⁴, 2, 3, 5, 7·10⁻⁴;
- 0.001, 0.0015, 0.002, 0.003, 0.004, 0.005, 0.006, 0.007, 0.0085, 0.01, 0.0115, 0.013, 0.0145, 0.016, 0.0175, 0.0185, 0.02, 0.0215, 0.023, 0.0245, 0.026, 0.027, 0.0275, 0.028, 0.0285, 0.029;
- 0.0305, 0.031, 0.032, 0.0335, 0.034, 0.035, 0.036, 0.037, 0.038, 0.03849, 0.039, 0.04, 0.0405, 0.041, 0.0415, 0.0418, 0.042, 0.0425, 0.0427654, 0.043, 0.04327, 0.0435, 0.043524, 0.04366, 0.04373, 0.04378.

**Resolution: what this search could have missed.**

- **In the axis plane A = (log g, log p) at a sampled K.** An extra closed curve is caught if it contains a node of the base grid.
  - The rays from c(K) are 2π/360 apart. At the stable curve the arc between rays is at most 0.13 (K = 10⁻⁵), 0.04 (0.01), 0.016 (0.037) or 0.007 (0.043) in A. These are four times smaller at the 1440-ray levels, and 5.3·10⁻⁴ rad near A_dbl in the sectors.
  - Radially the base samples are ρ_s/48 apart inside, then 12 per decade of the distance to the stable curve (a factor of 1.21), down to 10⁻¹¹ ρ_s.
  - Along each ray, adaptive refinement keeps consecutive samples within 0.2 of each other in the phase (0.1 in the sectors).
  - A closed curve smaller than a grid cell, at any order, can be missed.
- **In K.** A family whose whole K-range lies strictly between two consecutive levels above can be missed. The spacing is a factor of 1.4–2.5 below 10⁻³, 0.0015–0.002 (5–15 %) in the bulk, and 10⁻⁵–5·10⁻⁴ at the top.
- **In depth.** Order sets closer than 10⁻¹¹ ρ_s to the stable curve are not checked. That is the collar of Experiment 1 and pieces 1 and 4. In the tongue at A_dbl this already excludes parts of moderate orders: the "some rays" column.
- **Not covered at all.** K < 10⁻⁵, K > 0.04378, and the odd near-peak windows (K_n, M_n) for n ≥ 5 (relative width about 10⁻⁶). Those windows are probed only by the peak validation.

**Other findings.**

- The **order-16 anomaly** of the limit study is an artifact of the trace closing on itself. The same artifact is in 13 more traces at orders 5–14 (§6).
- **Probe 4's near-coincidences** are degeneracies of the projection to (slope ratio, length), not of the order sets. They occur at every K tested, not only K ≤ 0.001 (§5.3).
- **Near A_dbl every order set makes a narrow hairpin**, nearly tangent to the rays from c(K). This is where piece 4's radial chart is least transverse (§5.2).

## 2. The smooth phase It (new; FLOATING POINT)

**Why a new phase.** The phase I of [UNIFORM_SHOT.md](../../../UNIFORM_SHOT.md) (7) compares the left mode with the regular right direction at the cut r = −32. There the singular right mode dominates by about 10⁹, so I is a staircase between the integers (depth-experiments README, Experiment 1). It cannot be used for critical points, and it is badly conditioned even at the integers.

- Shot from the double-precision axis data of the census, I comes out between 4.76 and 5.57 where it should be an integer.
- The phase It below gives n + 1 to 5·10⁻⁸ on 120 random census profiles, shot from both ends.

**Definition** ([cx_shoot.cpp](cx_shoot.cpp)).

- Pass 1 finds the proper time s_cut of the cut. Pass 2 stops at the **half-time section S, s = s_cut/2**.
- The left mode is integrated forward to S.
- The regular right direction (32, h_R) is pulled back from the cut to S. This uses the adjugate of the fundamental matrix of the mode equation, i.e. the kernel of the dominant component, which keeps it well conditioned. Its rotation between S and the cut is tracked step by step. The lifted end angle reproduces atan(h_R/32) to ≤ 6·10⁻⁶ at every sample.
- Both angles are measured in ξ = (u − γv/4, ωv/10), where the linearization at E₊ is a rotation at rate ω. Then It = (F(θ_L(S)) − F(θ_R(S)))/π, with F the lifted angle map of ξ.
- For deep shots S lies in the middle of the passage near E₊, so It is close to linear in log depth. One order corresponds to 0.68 decades at small K.

**Same integer levels as I** (WRITTEN ARGUMENT).

- At a match, the left mode and the regular right solution are proportional along the whole shot. Their lifted angles therefore differ by the same multiple of π at S and at the cut, so It = I there.
- F is orientation preserving with F(θ + π) = F(θ) + π, so it keeps this.
- Conversely, It is an integer only when the two directions are parallel at S, which is a match.

So {It(·, K) = n + 1} is exactly the completed order-n set of UNIFORM_SHOT, and It is real analytic on the return side.

**Shots that overshoot G = 1 on the way to the cap.** After the return witness the shooter allows G < 3. Such shots are never solutions, but they lie next to near-matches, where the singular right mode lifts G near the cap.

- The census itself ran with a cap of 5/4.
- The 24 288 samples (0.28 %) that hit that cap, most of them in the sectors at small K, were recomputed with the final shooter by [cx_patch.py](cx_patch.py). This is consistent: the cap changes nothing for any shot that it does not stop.
- Their values continue those of their neighbours, often just below an integer.

**Convention.** The fractional part of It depends on the convention. Only its integer levels are used for conclusions.

## 3. Why the census detects a detached family (WRITTEN ARGUMENT, with imported facts)

Suppose a detached family of order n meets a sampled level K. Its fiber there contains a closed curve C in {It = n + 1} with no affine point.

1. **K < K_n.** The two order-n Kerr resonances of that level belong to the completed order-n set (UNIFORM_SHOT). A single component would carry them, and C carries none, so there are at least two components.
2. **K_n ≤ K < M_n, n odd.** The attached family's fiber is the known markless circle, so C would be a second component.
3. **K above the top.** For K ≥ M_n (n odd) or K ≥ K_n (n even) the order-n set must be empty ([README](../../../README.md): non-affine range (0, M_n] and (0, K_n)). C would make it non-empty, and then min It < n + 1 there.

So at each level the census checks:

- **one component** per order present;
- **affine marks iff K < K_n**;
- **min It < n + 1 iff K is below the top of order n.**

All three hold everywhere.

## 4. Method

**Rays** ([cx_census.py](cx_census.py)).

- N rays leave c(K) = (log m₋, log 2m₋(1 − m₋)) in the plane A. c(K) lies on the affine curve d₀ = 0, inside the return region.
- On each ray the return side is first marched outward to check that it is one interval (star shape). This held on all 34 500 rays.
- The stable curve is bisected to ρ_s, finally in double-double, to about 10⁻²⁰. *(Reviewer correction: the shooter adds the low word to the high word in its `long double`, which is double on this machine (`cx_shoot.cpp`, `shot2`), so the low word is rounded away. ρ_s is therefore located only to about one unit in the last place of the axis data, roughly 10⁻¹⁶ relative. The analysis discards samples closer than 10⁻¹¹ ρ_s to the curve, so its results are unaffected.)*
- Samples are taken at ρ/ρ_s = k/48 and at distance ρ_s·10⁻ᵘ for u = 1.76 … 13 in steps of 1/12. Intervals where It jumps by more than 0.2 are then bisected, for up to 6 rounds.
- The analysis discards u > 11, which is the precision floor: spurious double crossings appear at u ≈ 12.5–13 for K ≥ 0.035.

**Per ray** ([cx_analyze.py](cx_analyze.py) → [analysis.txt](analysis.txt)).

- For every order present, the number of crossings of It = n + 1. It must be exactly 1, or 0 if the ray's deepest sample stays below that level, which happens in the A_dbl tongue.
- Affine marks: sign changes of d₀ along the curve assembled from the crossings.
- Decreasing runs of It along the ray, with their distance to the nearest integer.
- The smallest slope dIt/du at a crossing.

**Components** ([cx_components.py](cx_components.py)).

- The base samples form a grid (θ_i, k), periodic in θ. c(K) is added as the innermost row, which closes the grid into a disk.
- For every integer L, {It > L} and {It < L} are labelled with 4- and 8-connectivity respectively, and also the other way round.
- An extra component that does not touch the outer edge of the grid is an **island**.
- Affine marks are read from d₀ on the cells next to the level curve.

**Near c(K)** ([cx_centre.py](cx_centre.py) → [centre_boxes.txt](centre_boxes.txt)). A 61 × 61 Cartesian box around c(K) resolves order sets smaller than the first ray sample (ρ_s/48). This happens near the top of each order.

**Peaks** ([cx_peaks.py](cx_peaks.py)). Bisection in K on min_A It(A, K) − (n + 1), with the minimum found by Nelder–Mead from c(K).

**Local extrema** ([cx_extrema.py](cx_extrema.py) → [extrema.txt](extrema.txt)). Nelder–Mead from every discrete local extremum of the grid with It ≥ 1, plus a finite-difference Hessian.

**Near-integer runs** ([cx_runs.py](cx_runs.py) → [runs_check.txt](runs_check.txt)). A bounded Brent search along the ray finds the true extremum between samples.

## 5. Results

### 5.1 Full circle (all levels)

- **Star shape.** The return region is star-shaped from c(K) on every ray at every level. Below K = 10⁻³ it is a large curved triangle, reaching log g ≈ −10 at K = 10⁻⁵.
- **Crossings per ray.** Every order present is crossed exactly once by every ray that reaches it, at 60 of 61 levels. *(Reviewer correction, after [the small-K study](../small-k/README.md), §6 and §8 item 1: this holds for the sampled rays only. In narrow windows of ray angle near A_dbl, 10⁻⁷–10⁻⁴ rad wide and far below this grid's spacing, rays cross an order set three times: at K = 10⁻³ orders 7–10 (order 7 for θ ∈ [2.81374, 2.81384]), at 0.004 order 7, at 0.01 orders 9 and 14, at 0.03 order 19, and as K → 0. The reviewer recounted the windows at 10⁻³ and 0.01 with separate sampling code: three crossings inside, one just outside. Each order set is still one closed curve, folded into an S relative to the rays, so the component counts and the verdict of this search are unaffected.)*
  - The exception is K = 0.043524, just below K₅. There the order-5 curve is smaller than the first ray sample: 148 rays cross it once, and the first sample of the other 32 already exceeds 6.
  - The centre box resolves it: one component, containing c(K), with affine marks. The same was checked just below K₄, K₆, K₇ and K₈.
- **Components.** There is no island in any of the 75 files (61 + 6 + 8), at any order.
- **Affine marks.**
  - Two marks for every order with K < K_n, none otherwise.
  - The only markless curves are the two positive controls: order 1 at K = 0.03849 and order 3 at K = 0.0427654.
  - In the centre boxes these are single small circles that do not contain c(K).
- **Orders present.** They match the known tops at every level: order 0 is absent from 0.028, order 1 from 0.039, order 2 from 0.0418, order 3 from 0.043, order 4 from 0.0435, and so on.
- **Transversality.** The slope dIt/du at crossings (orders ≥ 4) has medians 1.4–8.2 per level and minima 0.11–1.58. At most levels the minimum lies within 0.05 rad of the direction of A_dbl, on the walls of the tongue (§5.2).
- **Decreasing runs of It along rays** (orders ≥ 4) stay at least 0.011 from every integer. These are convention-dependent wiggles of the fractional part.

### 5.2 The double end A_dbl (hunting ground; [figure_coverage.png](figure_coverage.png), right)

The direction of A_dbl from c(K) is 2.73, 2.75, 2.81, 2.88, 2.99, 3.13, 3.28 and 3.41 rad at K = 10⁻⁵, 10⁻⁴, 10⁻³, 0.004, 0.01, 0.02, 0.03 and 0.038.

**The tongue.** Around this direction, a narrow tongue of low phase reaches the stable curve. At K = 10⁻⁴, on the ray through A_dbl, It at 10⁻⁷ ρ_s is about 5, against about 10 on the neighbouring rays.

- Every order set whose level lies above the tongue's base makes a narrow hairpin: up one wall towards A_dbl, then down the other.
- This is how the order sets of the interior slope range accumulate at the single point A_dbl, as FIXED_K_TAIL §5 says they must.
- The walls are nearly radial from c(K), so the rays cross them almost tangentially.
  - The smallest crossing slopes of all levels (0.11–0.21) are here.
  - The grid's decreasing runs come within 4·10⁻⁴ of an integer here.

**Search.** Dense sectors were run at 8 levels: 600 rays on ±0.16 rad, ΔIt ≤ 0.1, depth to 10⁻⁸ ρ_s.

- **Crossings.** Every order reached is crossed exactly once on every ray. *(Reviewer correction: on the sampled rays only. The triple-crossing windows of the note under §5.1 are narrower than these sectors' spacing of 5.3·10⁻⁴ rad.)*
- **Components.** No island.
- **Edge splits are not islands.** At K = 0.004, 0.02, 0.03 and 0.038 a superlevel set splits in two. Both parts touch the deep edge of the sector, because the tongue reaches the sector's artificial depth cut.
- **Near-integer runs.** The 10 runs closest to an integer were resolved by a 1-D search ([runs_check.txt](runs_check.txt)). None crosses its integer twice; the true margins are 4.2·10⁻⁴ (K = 0.004, level 8) up to 0.06. *(Reviewer correction, after [the small-K study](../small-k/README.md), §8 item 2: at K = 10⁻³ the runs at θ = 2.81347 (true extrema 8.00748 and 8.00613) and θ = 2.81401 (7.99668 and 7.99300) are one dip seen on adjacent rays, from opposite sides of level 8. A ray between them crosses order 7 three times. The K = 0.004 run at θ = 2.89843 is the same feature.)*
- **Consequence for a radial chart.** A proof in the radial chart (piece 4, H1) will need its smallest transversality constants exactly here. The level sets are radial graphs near A_dbl, but only just. *(Reviewer correction: not everywhere. In the narrow windows of the note under §5.1 they are not radial graphs, so a radial chart cannot serve there.)*

**Spurious grid maxima.** The 360-ray grid shows local maxima of It near the walls (values 2.3–11.7, always below the next integer). Nelder–Mead from each of them climbs to the stable curve (It ≈ 24–30), so they are ridges sampled by an anisotropic grid, not extrema ([extrema.txt](extrema.txt)).

### 5.3 Small K and extreme slope ratio (probe 4; [probe4.txt](probe4.txt))

[cx_probe4.py](cx_probe4.py) follows each fixed-K order-n curve (n = 4–7). Between consecutive crossings it compares the motion of (log(k_R/k_L), log x_cut) with the motion of the axis data A.

**Where the ratio collapses.** The ratio falls to 10⁻³–10⁻² of its median:

- at the turning point of the slope ratio along the curve, its maximum at the far end of the extreme arc;
- at one or two other points of large slope ratio;
- at every K tested: 10⁻⁵, 10⁻⁴, 10⁻³, 0.004 and 0.02.

**Interpretation.**

- The chart by (slope ratio, length) folds there while the profiles keep moving. *(Reviewer note: an earlier reviewer correction had softened "folds" to "nearly stops", because this search measured only a speed ratio. [The Maslov study](../maslov/README.md), §6–§7, confirms the original wording: the chart has a fold at the turning points of the slope ratio on every sampled circle of orders 0–10, except order 1 at K = 0.038. It also found distinct same-order profiles with equal (K, slope ratio, length), and the reviewer re-shot three such pairs. Two small points from that study: cx_probe4.py's length x_cut omits the last stretch to the right axis (2–6·10⁻⁴ relative), and its slope ratio out[5] is off by up to 2·10⁻⁶ in log κ. Neither changes these findings.)*
- The near-coincidences of probe 4 are pairs of profiles on the same single curve, on either side of such a point.
- The order sets themselves are single regular curves there (§5.1).

### 5.4 Just below the resonances

The levels K = 0.04327, 0.043524, 0.04366, 0.04373 and 0.04378 lie 3·10⁻⁶, 3·10⁻⁷, 4·10⁻⁷, 9·10⁻⁶ and 8·10⁻⁶ below K₄ … K₈.

- At each one the newest order (4, 5, 6, 7, 8) is a single small curve around c(K) with its two marks. The census rays and the centre boxes agree.
- The odd windows (K₅, M₅) and (K₇, M₇) were not sampled; those of orders 1 and 3 were, as the positive controls.

### 5.5 Local extrema of It other than the basin minimum

Only one was found ([extrema.txt](extrema.txt)): a shallow local minimum at small K on the lower edge, at ray angle 4.7–4.9 rad and ρ/ρ_s ≈ 0.96.

| K | It at the minimum |
|---|---|
| 10⁻⁵ | 2.258 |
| 3·10⁻⁵ | 2.266 |
| 10⁻⁴ | 2.280 |
| 3·10⁻⁴ | 2.302 |

- Its saddle is at about 2.29. The Hessian eigenvalues are 0.005–0.03 and 23–28, and the gradient is below 3·10⁻⁷.
- It is gone by K = 10⁻³ and lies strictly between levels 2 and 3. It therefore creates no order set. *(Reviewer correction, after [the critical-value study](../critical-values/README.md), §1 item 2 and §7: the pair persists to about K = 1.07·10⁻³; this 360-ray grid misses it at 5·10⁻⁴–10⁻³. The search also missed two other critical features of It: a second min/saddle pair with values 0.580–0.615 for K ≤ 1.433·10⁻⁴, and a saddle next to the G ≥ 1 sliver with values 1.657–1.673 at K = 10⁻⁵, 10⁻⁴ and 10⁻³. All lie strictly between integers, so the conclusion stands. The reviewer re-found both pairs at K = 10⁻⁴ with a separate Newton iteration.)*
- It shows that, in this convention, It(·, K) has more than one critical point at small K. A proof that relies on a single critical point of this phase would fail there.

## 6. The order-16 anomaly of the limit study: an artifact

The limit study (§3.3) reported 3 sign changes of e_L instead of 2 on its order-16 fibers at τ = 5, 17.5 and 25. [cx_order16.py](cx_order16.py) was run on its fibers exp2_fibers_n04 … n16.npz (from exp2_upper.py): [order16_check.txt](order16_check.txt), [order_all_check.txt](order_all_check.txt).

**Mechanism.**

- Each trace starts exactly on a Kerr vertex, where e_L = 0 and np.sign gives 0. The start counts as one change and the other vertex as the second.
- The stop rule fires once the trace is back within 1.2 steps of the start. If the last step passes the starting vertex, the last point has the sign of the first points, and a third change is counted.

**Evidence.**

- At τ = 5, 17.5 and 25 the last point lies on the first segments of the trace, at 4.5·10⁻⁴, 2.6·10⁻³ and 2.9·10⁻³ of the first step.
- There e_L = +8.9, +7.3 and +4.3, the sign of the first points.
- At all other levels e_L at the last point is negative, and the last point is 1.6–43 first steps away.
- The order is 16 at every point.

**Verdict.** An artifact: every fiber has exactly two Kerr crossings.

**Also elsewhere.** The same signature appears in 13 further traces at orders 5, 6, 8 and 10–14, with overlap 1.2·10⁻⁵–1.2·10⁻² of a step.

- Some of these are Experiment 2's own fibers (orders 5–12). Its validation says "exactly two Kerr crossings", which is true of the fibers.
- But a count by np.sign over the stored trace gives 3 for them too.

## 7. Reliability

**Reliable (floating point).**

- The integer levels of It: the census to 5·10⁻⁸ and the 8 known tops to 10⁻¹².
- Star shape, crossing counts, component counts and affine marks at all levels.
- The positive controls.

**Choices, not facts.**

- The fractional part of It: section and ξ coordinates.
- The precision cut u ≤ 11.
- The refinement thresholds.
- Classing components that touch the edge of a sector as "not an island".

**Limits.**

- The resolution in §1. The census never follows a curve in K, so a family that lives between two levels, or inside one grid cell, is missed.
- The odd near-peak windows for n ≥ 5.
- K < 10⁻⁵ and K > 0.04378.
- Orders deeper than 10⁻¹¹ ρ_s.
- Inside the tongue beyond 10⁻⁸ ρ_s even the sectors do not resolve the hairpins.

## 8. Findings about the notes and earlier reviews

1. **UNIFORM_SHOT.md (7): the phase I is badly conditioned even at its integers.** Shot from double-precision data, I misses n + 1 by up to 0.5, against 5·10⁻⁸ for the mid-section comparison (§2). The theorem is unaffected. Any numerical use of I needs the middle-section form; Experiment 1's out[14] is that form, but only for deep shots.
2. **Hand-over study (piece 4), "deeper orders gave 0 crossings on the extra rays … an artifact".** There is also a real cause. On rays aimed at A_dbl the order sets lie much deeper, because of the tongue (§5.2), so 0 crossings down to a fixed depth is expected there. Its radial chart works at every level here, but it is least transverse on the tongue walls: dIt/du as low as 0.11, against a median of 1.5. H1 should budget for that.
3. **Strategy note, probe 4 ("none comes close at K ≥ 0.002").** The chart degeneracy behind the near-coincidences is also present at K = 0.004 and 0.02 (§5.3). It belongs to the chart, not to the order sets.
   - For idea E: uniqueness from (K, slope ratio, length) fails near the extreme slope ratio at every K tested.
   - For idea D: K as a graph over those two numbers will have folds there.

   *(Reviewer note: an earlier reviewer correction had softened these to "nearly degenerates" and "may have folds". [The Maslov study](../maslov/README.md) confirms the original wording and goes further. E fails by explicit pairs of distinct same-order profiles with equal (K, slope ratio, length) at orders 1–6. D fails on every sampled circle, and for even orders no Lagrangian chart of any kind is free of folds, because the Maslov index of every even-order circle is −2.)*
4. **Limit study, the order-16 anomaly.** It is an artifact, and the same artifact sits in 13 other traces, including Experiment 2's (§6).
5. **No error was found in:**
   - K_n;
   - the odd peaks M₁, M₃, M₅, M₇ of odd_maxima.csv (reproduced to 10⁻¹² by a different method);
   - c(K) and A_dbl as given in the brief;
   - the depth law: per-order factors 0.198 at K = 10⁻⁴ and 0.283 at 0.02 match the spacing of the levels;
   - FIXED_K_TAIL §5's accumulation at A_dbl.

## 9. Files

| file | content |
|---|---|
| `cx_shoot.cpp` | shooter in double precision (declared `long double`, which is double on arm64). Germ, end series and Taylor steps are copied from exp1_shoot.cpp; the half-time phase It is new |
| `cx_lib.py` | Python interface; c(K), K_n, depth |
| `cx_census.py` | ray census of one level: full circle or sector, adaptive refinement |
| `cx_patch.py` | recompute samples of an existing census that the earlier G cap stopped |
| `cx_analyze.py` → `analysis.txt` | per-ray checks |
| `cx_components.py` → `components*.txt` | component count of every integer level, with affine marks and the centre node |
| `cx_table.py` → `census_table.md` | coverage table per level |
| `cx_centre.py` → `centre_boxes.txt` | fine boxes around c(K): positive controls and just below K₄ … K₈ |
| `cx_peaks.py` → `peaks.txt` | min It = n + 1 at K_n or M_n |
| `cx_extrema.py` → `extrema.txt` | refinement of discrete extrema |
| `cx_runs.py` → `runs_check.txt` | true extrema of near-integer runs along rays |
| `cx_probe4.py` → `probe4.txt` | probe 4 |
| `cx_order16.py` → `order16_check.txt`, `order_all_check.txt` | order-16 anomaly |
| `cx_figure.py` → `figure_coverage.png` | coverage (left) and the tongue at K = 0.004 (right) |

The bulk data, about 0.6 GB of npz, stays in SCRATCH, the scratch folder of this search (program2/counterexample in the session scratchpad): `SCRATCH/census`, `SCRATCH/census1440` and `SCRATCH/sector`. It is not in the repository.

## 10. Reproduce

Python 3.13 with NumPy, SciPy and Matplotlib, and clang++. Work in a folder outside the repository; nothing writes into this folder unless pointed here. Times are on 3 processes of a loaded 36-core machine.

~~~sh
OUT=<this folder>; SCRATCH=/path/outside/the/repo
clang++ -O3 -std=c++20 -shared -fPIC $OUT/cx_shoot.cpp -o $SCRATCH/libcxshoot.so
export CX_LIB=$SCRATCH/libcxshoot.so
# full circle: 25 s per level at small K, 1-4 min near the top; levels as in section 1
python -B $OUT/cx_census.py $SCRATCH 0.00001,0.00002,0.00003,...,0.0427654,0.043,0.04327 360 3
CX_UMAX=9 python -B $OUT/cx_census.py $SCRATCH 0.0435,0.043524,0.04366,0.04373,0.04378 180 3
CX_SUBDIR=census1440 python -B $OUT/cx_census.py $SCRATCH 0.0001,0.001,0.01,0.02,0.03,0.038 1440 3
# sectors: theta range = direction of A_dbl +- 0.16 (2.57,2.89 at 1e-5; 2.59,2.91 at 1e-4; 2.65,2.97 at 1e-3;
# 2.72,3.04 at 0.004; 2.83,3.15 at 0.01; 2.97,3.29 at 0.02; 3.12,3.44 at 0.03; 3.22,3.54 at 0.038)
CX_SUBDIR=sector CX_UMAX=8 CX_DIMAX=0.1 CX_REFINE=8 CX_THETA=2.59,2.91 python -B $OUT/cx_census.py $SCRATCH 0.0001 600 3
# a census run with the current shooter needs no patch; this is a no-op then
for d in census census1440 sector; do python -B $OUT/cx_patch.py $SCRATCH $d 3; done
# analysis (seconds each)
python -B $OUT/cx_analyze.py $SCRATCH analysis.txt
python -B $OUT/cx_components.py $SCRATCH census components.txt          # also census1440, sector
python -B $OUT/cx_table.py $SCRATCH census > census_table.md
python -B $OUT/cx_centre.py 0.03849 0.06 61                            # and 0.0427654 0.02, 0.04327 0.01, ...
python -B $OUT/cx_peaks.py 0,1,2,3,4,5,6,7                             # about 1-3 min per order
python -B $OUT/cx_extrema.py all 0.0001 $SCRATCH
python -B $OUT/cx_runs.py $SCRATCH sector 0.004
python -B $OUT/cx_probe4.py $SCRATCH 1e-05,0.0001,0.001,0.004,0.02
python -B $OUT/cx_order16.py <limit-study scratch>/exp2_fibers_n16.npz
python -B $OUT/cx_figure.py $SCRATCH 0.004 figure_coverage.png
~~~

## 11. What a more thorough search would cost

The shooter does about 800–1000 phase evaluations per second per process at small K, and 3–5 times fewer near the top. A 360-ray level is 60 000–190 000 evaluations.

- **K-resolution.** 300 levels instead of 61 would take about 4 hours on 3 processes.
- **Angular resolution.** 1440 rays at every level costs 4 times as much, about 3 hours.
- **Closing the K-gaps.** Follow each order curve continuously in K and watch for folds of K restricted to the surface (the follow mode of cx_extrema.py is a start). That rules out families born and dying between levels down to the grid size. About 1 day for orders 4–20.
- **A tighter tongue.** Sectors to 10⁻¹¹ ρ_s, with rays centred on A_dbl instead of c(K), so that the hairpins become transverse. Hours.
- **CERTIFIED.**
  - Interval enclosures of It and of its ray derivative on the boxes of this grid would turn "one crossing per ray" into a proof on the swept region.
  - A validated shot costs about 10³ floating-point shots, so a full level is about 10⁸ box evaluations.
  - That is practical only for the moderate-depth band of a few hundred levels, with the K-gaps closed by a Lipschitz bound in K, and with the collar and limit arguments taking the deep part and the top.
