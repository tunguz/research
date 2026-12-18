# PC-3461 · New lines, 17 December 2026: the Maslov-index test for the graph strategies D and E

The question. [ADS_LAGRANGIAN.md](../../../ADS_LAGRANGIAN.md) makes each order's solution surface an exact Lagrangian immersion in R⁴. Ideas D and E of the [strategy note](../../strategy-2026-12-17-beyond-orders/README.md) need the order surface to be a graph over a fixed plane: D a graph K = Kₙ(slope ratio, length), E uniqueness of a profile from (K, slope ratio, length). The Maslov index of the fixed-K order circles tests this. A nonzero index forbids a generating function over **every** fixed Lagrangian plane.

Labels: **WRITTEN ARGUMENT** (a proof written here), **FLOATING POINT** (double-precision numerics). Nothing here is CERTIFIED. Notation: PROJECT is the PC-3461 folder, SCRATCH the scratch folder of the runs (§12).

## 1. Verdict

1. **Even orders: the Maslov index of every fixed-K order circle is nonzero.**
   - WRITTEN ARGUMENT (§3, §4): it is ≡ 2 (mod 4) on every reversal-invariant fixed-K circle of even order on which the solution map is an immersion.
   - FLOATING POINT (§5): it is −2 on all 319 even-order circles computed (orders 0, 2, …, 10, 61 levels of K from 10⁻⁵ to 0.04378).
2. **Odd orders: the index is 0** (WRITTEN ARGUMENT for invariant circles that contain a symmetric profile). FLOATING POINT: 0 on all 275 odd-order circles, and the reversal reverses the orientation of every one, so each contains two symmetric profiles.
3. **Consequence for D (WRITTEN ARGUMENT, given 1):**
   - For every even order and every Lagrangian plane, the projection of the order surface onto that plane is singular somewhere on every such circle. No generating function exists over any fixed plane, even on a neighbourhood of one circle.
   - For the chart (slope ratio, length) in particular, a singular point lies on the half with slope ratio ≥ 1. So D fails even for profiles taken modulo reversal.
   - FLOATING POINT: the chart (slope ratio, length) has folds on every sampled circle of every order 0–10 except one (order 1 at K = 0.038). They sit at the turning points of the slope ratio (§6). The "near-standstill" of the counterexample search, §5.3, is this fold.
4. **Idea E is false on the attached families** (FLOATING POINT, §7). The Maslov index does not decide E; a direct test does.
   - There are pairs of distinct profiles of one order with the same K, the same slope ratio κ > 1 and the same length ℓ, and they are not reversals of each other.
   - Explicit pairs were solved at orders 1–6 for K from 10⁻⁴ to 0.02, each checked by shooting both profiles from their other axis. The two arcs cross at 4·10⁻⁴ to 0.51 rad.
   - A crossing of the same kind is present at nearly every sampled level for orders 1–10. For orders 7–10 the crossing angle drops to 10⁻⁸–10⁻⁵, which is near the resolution.
5. **Odd orders have no chart either** (FLOATING POINT, §8).
   - Searched: 171 500 Lagrangian kernels on a grid in four symplectic charts, plus 40 local refinements.
   - None is transverse to the whole sampled surface of order 1, 3, 5, 7 or 9. The best one leaves 36–40 % of the points on the wrong side.
   - Even a single fixed-K circle admits a transverse kernel only at the sampled level closest to the top of the order.
6. **At an even resonance the attached surface is not immersed** (WRITTEN ARGUMENT, §4.3, assuming the surface and the reversal are smooth there). At its top point (c(Kₙ), Kₙ), (t, κ, V, u_R) has rank ≤ 1. That is why the attached even surface, a disk, can carry circles of index −2.

**Bottom line.** D and E cannot be proved as global statements about an order, because both already fail on the attached families: D at every order sampled, E at orders 1–6 at least. For even orders the failure of D is topological. It cannot be removed by changing the chart within the Lagrangian Grassmannian, and it does not depend on the numerics beyond the input listed in §4.4.

## 2. The Lagrangian structure and the coordinates

### 2.1 The structure (WRITTEN ARGUMENT)

[ADS_VARIATION.md](../../../ADS_VARIATION.md) (1), with the left slope normalized to 1, κ = k_R the inward right slope, and t = log K:

    dU_L + κ dU_R = (2/3)(ℓ + 1 + κ) dt.

With u_i = U_i − 2t/3 and V = 2ℓ/3 this is **du_L + κ du_R = V dt** (a).

Taking d of (a) on any two-parameter family M gives dV∧dt − dκ∧du_R = 0. So M is isotropic for

    ω = dt∧dV + dκ∧du_R = dq₁∧dp₁ + dq₂∧dp₂,   q = (t, κ),  p = (V, u_R).

Wherever F = (t, κ, V, u_R) is an immersion, M is Lagrangian.

Exactness, two equivalent ways:
- the form V dt − κ du_R is a primitive of −ω and restricts to du_L on M (the reviewer's reading);
- the form t dV + κ du_R is a primitive of ω and restricts to d(tV − u_L).

The immersion of ADS_LAGRANGIAN §2, (X, P) = (u_R, t, −κ, V), has canonical form P dX = du_L and symplectic form dP∧dX = −ω. **The reviewer's reading is confirmed, signs included, up to this overall sign of ω.** That sign is irrelevant for Lagrangian-ness and only flips the sign convention of Maslov indices.

Coordinate planes:
- Lagrangian (usable as generating-function charts): (κ, V), (V, u_R), (t, κ), (t, u_R).
- Symplectic: (t, V) and (κ, u_R). The brief's suggestion to rotate (κ, V) "toward (κ, u_R)" is therefore not a family of Lagrangian charts. §8 searches the whole Lagrangian Grassmannian instead.

### 2.2 The coordinates of a computed profile

The shooter is `ms_shoot.cpp`, a copy of the counterexample search's `cx_shoot.cpp` with one addition: the end geometry. The left axis is at x = 0 with Q_x(0) = 1 (UNIFORM_SHOT normalization).

| quantity | definition and how it is obtained | output |
|---|---|---|
| t | log K (input) | |
| U_L | 2 log g + log p (U = log G²P at the left axis; exact from the input) | |
| κ = k_R/k_L | log κ = log q(cut) − log q̃(δ). Here q = √Q at the cut r = −32 (where t = Q/Q_x² = δ = 1/1024), and q̃(δ) = √δ·R̃(δ), with log R̃(δ) = ∫₀^δ C/H dt (C = 6G − 2, H = 1 − 2Ct), evaluated by power series of the fitted regular right germ | out[16] |
| ℓ | x_cut + κ·x̃(δ), with x̃(δ) = ∫₀^δ R̃/H dt the distance from the cut to the right axis in unit right slope | out[17] |
| U_R | 2 log g_R + log p_R of the fitted regular right germ | out[6], out[7] |

- **Validity.** All right-end quantities are meaningful only at refined solutions (|It − n − 1| ≲ 10⁻¹⁰). Off the solution set the fitted germ absorbs the singular right mode. Its sensitivity is up to ~10³ in p_R per unit of It at the hairpin (§9 caveats).
- **Comparison with cx_shoot.** cx_shoot's out[5] freezes C on the last segment, which costs ~10⁻⁶ in log κ. Its out[8] = x_cut omits κ x̃(δ) ≈ κ/1024; for example 3.2 out of ℓ = 6624 at K = 10⁻⁴, order 5.
- **Census profiles.** The census profiles of `prof.pkl` (SCRATCH of the order-four review) carry k = κ and l = ℓ/(1 + κ). On 40 random census profiles my log κ and ℓ agree with their independent joining to 1.2·10⁻⁹. cx_shoot's out[5] is off by up to 2·10⁻⁶, and x_cut by 2–6·10⁻⁴ relative ([ms_prof_check.py](ms_prof_check.py) → [prof_check.txt](prof_check.txt)).

### 2.3 Acid test of the conventions (FLOATING POINT)

[ms_acid.py](ms_acid.py) recomputes exact neighbouring solutions of the same order: on rays θ ± 10⁻³ at the same K, and on the same ray at K e^{±10⁻³}. It then checks (a) by central differences.

Over 6990 points (every 30th ray, 61 levels, orders 0–10; 6923 solved):

| region | K-direction: residual / ((2/3)(ℓ + 1 + κ)Δt), median / max | along the circle: residual / \|ΔU_L\|, median / max |
|---|---|---|
| K ≤ 0.035, n ≤ 7 | 4.0·10⁻⁸ / 4.9·10⁻⁴ | 2.4·10⁻⁶ / 0.13 |
| all orders, levels more than 1 % below Kₙ | 1.4·10⁻⁷ / 8.1·10⁻⁴ | (as below) |
| K > 0.035 | 2.4·10⁻⁵ / 7.6·10⁻² (the maxima at levels 0.14 % below Kₙ, where the step 10⁻³ is comparable to the distance to the top) | 1.9·10⁻⁶ / 3·10⁻⁴ |
| n ≥ 8 | 2.9·10⁻⁷ / 7.6·10⁻² | 1.3·10⁻⁴ / 41 (U_R precision at log κ up to 20) |

The K-direction test contains V explicitly, so it checks the length and the slope-ratio conventions. The circle residual is the O(Δθ²) chord error where it is ~10⁻⁶. Per level and order: [acid_summary.txt](acid_summary.txt); per point: [acid_points.txt](acid_points.txt).

## 3. The Maslov index of a fixed-K circle (WRITTEN ARGUMENT)

**Setting.**
- γ is a closed fixed-K curve of M, parametrized by α. F is immersive on γ, and K is a regular value of t|M near γ.
- Frame: e₁ = ∂_αF = (0, κ_α, V_α, u_α) and e₂ = (1, κ_t, V_t, u_t), where e₂ is any tangent vector with dt = 1.
- The Lagrangian condition ω(e₁, e₂) = 0 reads V_α = κ_α u_t − u_α κ_t.
- Hence F is immersive on γ iff (κ_α, u_α) ≠ 0.
- μ(γ) is the winding of det(X + iY)², where z = q + ip, X are the q-rows of the frame and Y its p-rows.

**Lemma 1 (reduction).** μ(γ) = 2·wind(κ_α + i u_α) = −2·rot(γ̂). Here γ̂ = (log κ, U_L)(α) is a closed regular plane curve and rot is its turning number.

*Proof.*
1. Deform e₁(s) = (0, κ_α, sV_α, u_α) and e₂(s) = (1, sκ_t, V_t, s u_t) for s ∈ [0, 1].
2. ω(e₁(s), e₂(s)) = −sV_α + s(κ_α u_t − u_α κ_t) = 0, so every plane is Lagrangian.
3. The planes stay two-dimensional, since dt(e₂) = 1, dt(e₁) = 0 and e₁(s) ≠ 0.
4. At s = 0, det(X + iY) = −(1 + iV_t)(κ_α + i u_α). The first factor has argument in (−π/2, π/2) and contributes no winding.
5. At fixed K, (a) gives dU_L + κ dU_R = 0. So (κ_α, u_α) = diag(κ, −1/κ)·((log κ)_α, U_{L,α}).
6. That loop of diagonal matrices of signature (+, −) is homotopic to the constant reflection, which reverses winding. ∎

*Validation* ([ms_validate.py](ms_validate.py) → [validate.txt](validate.txt)):
- The winding code gives exactly 2, 2, 4, 0, 0, 2 on S¹ × R, the Clifford torus (two loops), a graph of dS, a figure-eight product, and the reduced form with arbitrary t-data.
- A demo shows why the surface data are evaluated through Lemma 1. In badly scaled coordinates (κ up to e¹⁵, u_R differences ~1/κ) the sampled phase misses half-turns unless it is sampled ~10³ times more densely.

## 4. The reversal (WRITTEN ARGUMENT)

The reversal ι reads a profile from its other axis. It preserves K and the order, and κ∘ι = 1/κ, U_L∘ι = U_R, ℓ∘ι = ℓ/κ.

### 4.1 Parity of the turning number

**Lemma 2.** Suppose ι maps γ to itself.
- (a) If ι has no fixed point on γ, then rot(γ̂) is odd. Hence μ(γ) ≡ 2 (mod 4), and μ ≠ 0.
- (b) If ι has a fixed point on γ, then rot(γ̂) = 0 and μ(γ) = 0.

*Proof.*
- **Tangent relation.** Differentiate x∘ι = −x and y∘ι = U_R, using dU_R = −dU_L/κ (x = log κ, y = U_L): γ̂′(ια)·ι′(α) = −diag(1, 1/κ(α))·γ̂′(α).
- **Notation.** Φ is a continuous lift of the tangent angle of γ̂. h_c is the lift of the angle map of diag(1, 1/c), normalized by h_c(0) = 0. It fixes the multiples of π/2, commutes with +π, and h_{1/c}∘h_c = id.
- **(a)** A free involution of a circle preserves orientation and is conjugate to a half-turn. Take ι(α) = α + π. Then Φ(α + π) = π + h_{κ(α)}(Φ(α)) + 2πm, with an integer m constant in α. Apply this twice and use κ(α + π) = 1/κ(α): Φ(α + 2π) = Φ(α) + 2π(1 + 2m). So rot = 1 + 2m is odd.
- **(b)** An involution with a fixed point reverses orientation and has fixed points α₀ and α₀ + π. Take ι(α) = 2α₀ − α. Then Φ(2α₀ − α) = h_{κ(α)}(Φ(α)) + 2πm.
  - At α₀, κ = 1 and h is the identity, so m = 0.
  - At α₀ + π, again κ = 1, so Φ(α₀ − π) = Φ(α₀ + π). Hence 2π·rot = 0. ∎

**Even orders are never symmetric.**
- A profile with ι(P) = P has W(ℓ − x) = −W(x), because G‴ changes sign under x ↦ ℓ − x.
- So W is odd about the midpoint and changes sign there; its other sign changes come in mirror pairs.
- The number of sign changes is therefore odd, unless W ≡ 0.
- Hence ι is free on every ι-invariant even-order circle, and Lemma 2(a) applies.

**Theorem.** For every even order n, every reversal-invariant fixed-K order-n circle on which F is immersive has μ ≡ 2 (mod 4).

### 4.2 Consequences

- **No fixed chart.** Let L₁ be any Lagrangian plane. If T_x ∩ L₁ = 0 along γ, the Gauss map of γ avoids the Maslov cycle Σ(L₁), whose complement is contractible, and then μ = 0. So on every such even circle some point x has T_x ∩ L₁ ≠ 0: the projection along L₁ is singular there. If all crossings are transverse, their signed count is μ, so there are at least two such points; in any case ιx is a second one for the chart (κ, V) (next item).
- **D modulo reversal.** (κ, V)∘ι = φ∘(κ, V) with φ(κ, V) = (1/κ, V/κ) a diffeomorphism. Hence the chart (κ, V) is singular at x iff it is singular at ιx ≠ x. One of the two points has κ ≥ 1. So the chart (slope ratio, length) is singular on the half with slope ratio ≥ 1 of every such even circle.
- **Closed families.** On a closed family on which F is an immersion (for example a detached family under the hypothesis of ADS_LAGRANGIAN §1), μ is a homomorphism on H₁. Any ι-invariant regular fixed-K circle of even order in it is therefore not null-homologous; a detached even-order sphere has no such circle. This is a necessary condition only.

### 4.3 The even apex

At an even resonance the attached circles shrink to the homogeneous profile c(Kₙ). Assume M is smooth there and ι is smooth.

1. The apex is fixed by ι, and the fixed point is isolated, since there are no symmetric even-order profiles. So dι = −id on T.
2. From t∘ι = t: dt = 0 on T.
3. From V∘ι = V/κ at κ = 1: −dV = dV − V dκ, so dV = (V/2)dκ.
4. From the Lagrangian condition with dt = 0: dκ∧du_R = 0.

So dκ, dV and du_R are proportional on T, and F has rank ≤ 1 at the apex. There is no contradiction with index −2 on the circles around it.

Sketch, not written out in full: a second-order expansion on small circles suggests that the reversal symmetry forces the quadratic part of U_L to be proportional to cos 2α. The image (log κ, U_L) of a small circle would then be a doubled parabola at second order, with its turning number (±1, by Lemma 2) fixed at third order. Numerically the circles near the tops are still regular with turning number +1, e.g. K = 0.04327 against K₄ = 0.043273.

### 4.4 What the written argument takes as input

- (i) The fixed-K order-n set contains a reversal-invariant circle. The census finds one circle per order at each of its 61 levels, and ι maps the order-n set of a level to itself.
- (ii) F is immersive on it. Measured: the curve (log κ, U_L) is regular on all sampled circles.
- (iii) K is a regular value of t near the circle.

Inputs (i)–(iii) are FLOATING POINT facts about the attached families. The local theory of [BIFURCATION.md](../../../BIFURCATION.md) near an even resonance could supply (i) and (iii) rigorously for small circles; see §11.

## 5. The index on 594 circles (FLOATING POINT)

**Method.** [ms_surface.py](ms_surface.py), for each census level (61 levels, 360 or 180 rays) and each order 0–10 that has one crossing per ray:
1. Refine the crossing of It = n + 1 on every census ray to |It − n − 1| < 10⁻¹¹; at deep orders the floor is 10⁻⁷.
2. Take central differences in three directions with steps adapted so that It moves by about 3·10⁻⁵.

[ms_analyze2.py](ms_analyze2.py) → [maslov_table.txt](maslov_table.txt) then computes, per circle:
- **σ**, the orientation of ι on the circle. It is read from the ray angle of the right-axis data along the half with κ > 1.
- **rot**, the turning number of the closed curve formed by the κ > 1 half (measured) and the reversal images (−log κ, U_R) of the same points, which form the κ < 1 half. At higher order the κ < 1 half is the hairpin at A_dbl (see the observation below), which 360 rays cannot resolve.
- the extrema of log κ on the κ > 1 half (the vertical tangents of γ̂), counted with sign;
- rot of the plain ray polygon, which does not use the reversal.

**Results.**

| | even orders 0–10 | odd orders 1–9 |
|---|---|---|
| circles | 319 | 275 |
| σ | +1 at all | −1 at all |
| extrema of log κ on the κ > 1 half | 1, 3 or 5 (always odd) | 1, 3 or 5 |
| rot (reconstructed) | +1.00 at all | 0.00 at all |
| μ = −2 rot | **−2** | **0** |

Independent checks:
- **Reversal-free polygon.**
  - It agrees on 522 of 594 circles, and on all 146 where no vertex turns by more than 2.5 rad.
  - The 72 others are orders ≥ 3 at K ≤ 0.029, where 360 rays miss the hairpin tip.
- **Dense hairpin sectors.** Merging the 600-ray sectors of the counterexample search gives [merge_check.txt](merge_check.txt). In all 43 cases where the tip is resolved (min log κ = −max log κ to 0.02), the reversal-free turning number agrees: +1 even, 0 odd. There is no disagreement.
- **The 4D index directly** ([maslov4d_check.txt](maslov4d_check.txt)): det(X + iY)² of the full frames, on 17 circles where the phase is resolved (largest phase step ≤ 1.6 rad).
  - −2.000 for orders 0, 2, 4 and 0.000 for orders 1, 3, 5.
  - Lagrangian residual |ω(e₁, e₂)|, relative, has median 10⁻⁹–10⁻⁸.
  - This confirms Lemma 1 on the actual surface.
- **Constant in K** within each order, as homotopy invariance requires.

**Observation.** At higher order and small K, the half with slope ratio κ < 1 of each circle is squeezed into the narrow hairpin at A_dbl: the reversal maps the long κ > 1 arc into the hairpin. For example it takes 13 of 360 rays for order 4 at K = 10⁻³, against half the rays for order 0 at K = 0.02. This accounts for the hairpin of the counterexample search §5.2 and for the accumulation at A_dbl in FIXED_K_TAIL §5. It is also why the turning number cannot be read from census rays at higher order: the sign of the half-turn at the hairpin tip is the whole difference between even and odd (figure, panel b).

## 6. Folds of the chart (slope ratio, length): idea D (FLOATING POINT)

[ms_folds.py](ms_folds.py) → [folds_kappaV.txt](folds_kappaV.txt) tracks the sign of the Jacobian of (κ, V) on the surface along each κ > 1 half, with sign runs shorter than 3 points treated as noise. [ms_E_D.py](ms_E_D.py) → [E_D_tests.txt](E_D_tests.txt) gives the fold positions and crossings of consecutive levels.

- **Number of folds.** On every level of every order there is an odd number of folds (1, 3 or 5) on the κ > 1 half, mirrored on the κ < 1 half.
- **Exceptions:**
  - order 1 at K = 0.038, with no fold;
  - noise at orders 7–10 for K ≤ 10⁻³, where extra sign changes appear.
- **Position.** For orders 4, 5, 6 the folds coincide with the extrema of log κ, to within 0.13, 0.03 and 0.006 in log κ. The reason: on the surface the Jacobian is −κ_α(V_t − κ_t u_t) − u_α κ_t², and u_α = −U_{L,α}/κ is small at large κ. So the folds are the turning points of the slope ratio, which is where the counterexample search saw the chart "nearly stop" at every K.
- **Order 0** has one fold per level, not near its extremum, because κ is moderate there.
- **Consecutive levels cross.** The κ > 1 curves (log κ, log ℓ) of consecutive census levels intersect:
  - at 31 of 31 level pairs at order 0, 43/43 at order 1, 45/49 at order 2;
  - at 11–17 pairs at orders 4–10, mostly at small K.
  - At larger K the fold is present but the crossing between levels 5–15 % apart in K is too small to be seen.

## 7. Idea E is false on the attached families (FLOATING POINT)

Every unordered profile has exactly one reading with κ ≥ 1. So E (modulo reversal) on the attached family is equivalent to: the κ > 1 half of each fixed-K circle is injective in (κ, ℓ).

[ms_E_D.py](ms_E_D.py) counts self-intersections of that curve:
- For every order 1–10 there is a single "far" self-crossing (both segments more than 20 rays from the κ = 1 ends) at nearly every level: 23–43 levels per order for orders 1–6, more at orders 7–10.
- Crossings next to the κ = 1 ends are near-coincidences of the two hairpin walls and are **not** counted.

[ms_E_verify.py](ms_E_verify.py) re-solves 16 extra rays inside each crossing segment ([E_verify.txt](E_verify.txt), [E_verify_far.txt](E_verify_far.txt)). All 27 far crossings tested at orders 1–6 survive dense re-solution, and 11 of 16 at orders 7–10.

[ms_E_pairs.py](ms_E_pairs.py) solves F(θ_A, θ_B) = (Δlog κ, Δlog ℓ) = 0 by Newton's method ([E_pairs.txt](E_pairs.txt)). Both profiles of each pair are also shot from their other axis: they return It = n + 1 (to 4·10⁻⁵ or better), −log κ (to 4·10⁻⁵) and ℓ/κ (to 2·10⁻⁸ relative).

| K | order | log κ | ℓ | profile A (log g, log p) | profile B (log g, log p) | U_L (A, B) | angle (rad) |
|---|---|---|---|---|---|---|---|
| 10⁻⁴ | 1 | 4.2397424981 | 139.35547357 | (−0.12643, −6.10587) | (−4.72025, 0.82904) | −6.359, −8.611 | 0.51 |
| 0.02 | 1 | 0.8704874659 | 7.33989007 | (−0.84957, −2.38806) | (−2.05289, 0.02466) | −4.087, −4.081 | 0.057 |
| 10⁻³ | 2 | 4.5760982773 | 197.19010156 | (−0.28488, −5.04897) | (−3.49411, 0.73742) | −5.619, −6.251 | 0.025 |
| 10⁻³ | 3 | 6.3861934406 | 1202.2306076 | (−0.23717, −4.82423) | (−3.38460, 0.74113) | −5.299, −6.028 | 0.078 |
| 0.02 | 4 | 4.7453046639 | 317.30161787 | (−0.67080, −2.61290) | (−2.06436, 0.27606) | −3.955, −3.853 | 3.4·10⁻³ |
| 0.02 | 5 | 6.1162600403 | 1241.2278895 | (−0.63225, −2.55978) | (−1.99024, 0.26823) | −3.824, −3.712 | 1.3·10⁻³ |
| 0.02 | 6 | 7.3764090024 | 4368.3903421 | (−0.63633, −2.56951) | (−1.99034, 0.26940) | −3.842, −3.711 | 4.0·10⁻⁴ |

Within each pair the two profiles agree in K, κ and ℓ to ~10⁻¹². Their U_L differ by 0.006–2.3, so they are distinct profiles. Neither is the reversal of the other, since both have κ > 1.

The two members lie on opposite sides of c(K), at ray angles 5.35–5.58 and 1.72–1.83. Their right-axis values U_R nearly coincide (to 2·10⁻⁴ at orders 5–6).

So the strategy note's probe 4 statement that E is supported "for K ≥ 0.002" does not hold. The counterexample search's "no coincidence was found, and none was searched for" is now resolved: exact coincidences exist.

## 8. Odd orders: search for a transverse Lagrangian plane (FLOATING POINT)

[ms_chart.py](ms_chart.py) → [chart_search_odd.txt](chart_search_odd.txt).

**Points.** All levels of one order. The κ > 1 half is measured, with u_R components taken from (a); the κ < 1 half is its reversal image, with frames oriented by (θ, t). That gives 18 000–37 000 points per order.

**Kernels.**
- Every Lagrangian plane is a graph p = Sq (S symmetric) in at least one of four splittings: (t, κ; V, u_R), (t, u_R; V, −κ), (V, κ; −t, u_R), (V, u_R; −t, −κ).
- The grid takes S entries in {0, ±10ᵏ : |k| ≤ 8}, i.e. 4·35³ = 171 500 kernels, including the four coordinate charts.
- Transversality of T and L₁ is a 2×2 determinant. Its equivalence with det[e₁ e₂ b₁ b₂] and the Lagrangian property of each L₁ were unit-tested.

| order | levels | coordinate charts: sign changes per circle (median; never 0) | best grid kernel: points with the minority sign | single circles with a transverse kernel |
|---|---|---|---|---|
| 1 | 44 | 2 | 35.8 % | 3 of 44 (K = 0.036–0.038 only) |
| 3 | 53 | 2 | 36.8 % | 1 of 53 (K = 0.0425) |
| 5 | 57 | 2 | 37.7 % | 1 of 57 (K = 0.0435) |
| 7 | 60 | 2 | 38.3 % | 1 of 60 (K = 0.04373) |
| 9 | 61 | 2–4 | 39.9 % | 0 of 61 |

- The best signed margin over the whole sample is −1 for every order: some points have the opposite sign with no cancellation.
- Local Nelder–Mead refinement of the 40 best grid kernels did not reduce the minority fraction.
- **No plane was found, and no plane comes close.** This is a sampled search, not a proof that none exists.

## 9. What is not covered, and caveats

- **Range.** K < 10⁻⁵ and K > 0.04378; orders above 10.
- **Odd windows.** The odd windows (Kₙ, Mₙ) are not covered; there the circles do not surround c(K), so rays cross twice or not at all. Also not covered: order 5 at K = 0.043524, whose circle is smaller than the first ray sample.
- **The even apex itself** (§4.3 is a written argument under a smoothness assumption).
- **Detached families.** Nothing is computed for them. §4.2 gives only a necessary condition.
- **Deep orders at small K.**
  - U_R and the frames lose precision: circle residual of (a) up to O(1) for n ≥ 8.
  - Folds at orders 7–10 for K ≤ 10⁻³ are noisy.
  - The E crossings at orders 7–10 have angles 10⁻⁸–10⁻⁵ and are at the edge of resolution.
  - The turning numbers use only log κ, U_L and σ, which stay robust there.
- **Sign convention.** The sign −2 depends on the orientation convention (z = q + ip with q = (t, κ), p = (V, u_R)); the note's −ω flips it. Only |μ| and parity matter.
- **Census right-axis data.** The census right-axis data out[6], out[7] are valid only at refined solutions. Interpolated between census samples they are meaningless: p_R < 0 on 59 of 360 rays for order 0 at K = 10⁻³.
- **Rounding.** Shooting is in double precision (`long double` is double on this arm64 machine).

## 10. Findings about the notes and earlier reviews

1. **Strategy note, probe 2 and idea D.**
   - "Each order from three up looks like a single-valued surface over (slope ratio, length)" is not correct. The chart has folds on every sampled circle of every order 0–10 except one (§6). At even orders this is forced by the Maslov index (§4.2).
   - "No crossing between consecutive levels at orders 4 and 5" is consistent with my coarse-level test at K ≥ 0.003, but the chart is singular there.
   - The correction "a fold is possible and not excluded" can be strengthened: the near-standstill **is** a fold.
2. **Strategy note, idea E and probe 4.** Uniqueness from (K, slope ratio, length) is false on the attached families of orders 1–6 at least (§7). E cannot be a theorem about an order, even in the bulk: the pair at order 4, K = 0.02, has ratio e^4.75 ≈ 115, length 317.
3. **Counterexample search §5.3 and §8 finding 3.**
   - The near-standstill of (slope ratio, length) at the turning point of the slope ratio is a fold of the chart (§6).
   - The near-coincidences of probe 4 include exact coincidences (§7). The search's note "none was searched for" is resolved by §7.
4. **cx_probe4.py.** It uses x_cut as the length (missing κ x̃(δ) ≈ κ/1024) and the frozen-C slope ratio (≈10⁻⁶ in log κ). Neither changes its qualitative findings.
5. **Census right-axis data.** See §9; anyone using them for reversal checks must refine first.
6. **ADS_LAGRANGIAN.**
   - §2 is confirmed; the immersion's symplectic form is −ω.
   - §1's rank statement concerns non-affine compact components. The attached even surfaces violate it only at their affine apex (§4.3), so there is no conflict with the note.
7. **The brief.** (κ, u_R) is a symplectic plane, so it is not a chart for a generating function (§2.1).

## 11. What the next step would cost

- **A proof that D fails, for one even order.**
  - Ingredients: one reversal-invariant even-order circle with (log κ, U_L) regular along it, plus regularity of K. Lemma 2 does the rest.
  - Route 1: the local theory near an even resonance in BIFURCATION.md (parameters (t, ε), reversal (t, ε) ↦ (−t, −ε)) gives invariant small circles. Immersion of small circles needs the third-order term of §4.3. Estimate: a few days of analysis, no computation.
  - Route 2, CERTIFIED: a validated continuation of one fixed-K order-4 circle (validated It with derivatives, which does not exist yet; 1–2 weeks to build, per the radial-phase README), then ~10³–10⁴ validated shots for the circle.
- **A certified counterexample to E.** An interval Newton on F(θ_A, θ_B) = 0 at order 1 or 4 with validated shots, about 10³ validated shots per pair. Order 1 at K = 10⁻⁴ (crossing angle 0.51 rad) is the easiest.
- **Odd orders.** A proof that no Lagrangian chart exists would need a structural argument that was not found. The sampled search costs ~3 CPU-minutes per order.

## 12. Files and replay

| file | content |
|---|---|
| `ms_shoot.cpp`, `ms_lib.py` | shooter (cx_shoot.cpp plus end geometry: out[16] log κ, out[17] ℓ, out[18] x̃(δ)) and its interface |
| `ms_surface.py` | refined crossings on census rays, with local differences |
| `ms_frames.py` | coordinates, frames, reversal map Ψ, winding and turning numbers |
| `ms_validate.py` → `validate.txt` | Maslov code on exact examples |
| `ms_analyze2.py` → `maslov_table.txt` | σ, vertical tangents, turning numbers and μ for 594 circles |
| `ms_merge.py` → `merge_check.txt` | reversal-free check with the dense hairpin sectors |
| `ms_maslov4d.py` → `maslov4d_check.txt` | 4D det² winding where resolved |
| `ms_acid.py` → `acid_summary.txt`, `acid_points.txt` | acid test of (a) between exact neighbouring solutions |
| `ms_prof_check.py` → `prof_check.txt` | κ and ℓ against independently joined census profiles |
| `ms_folds.py` → `folds_kappaV.txt`; `ms_E_D.py` → `E_D_tests.txt` | idea D: folds and level crossings; idea E: self-intersections |
| `ms_E_verify.py` → `E_verify.txt`, `E_verify_far.txt`; `ms_E_pairs.py` → `E_pairs.txt` | dense re-solution of crossings; explicit pairs with reversed shots |
| `ms_chart.py` → `chart_search_odd.txt` | Lagrangian-kernel search, odd orders |
| `ms_figure.py` → `figure_maslov.png` | figure |
| `run_maslov.sh` | full replay |

**Figure** ([figure_maslov.png](figure_maslov.png)):
- (a) the order-4 circle at K = 0.01 in (log κ, U_L);
- (b) its unwrapped tangent angle for orders 2–5: 2π for even orders, 0 for odd, with the difference made at the hairpin tip;
- (c) order-4 arches in (log κ, log ℓ) with the folds of the chart;
- (d) the self-crossing of the order-1 curve at K = 10⁻⁴ (one E pair), shown with a linear trend removed.

**Replay.** The bulk data (about 180 MB of npz) stay in SCRATCH (program3/maslov in the session scratchpad): `SCRATCH/data`, `SCRATCH/data_sector`.

~~~sh
OUT=<this folder>; WORK=/path/outside/the/repo
# CENSUS_ROOT = the counterexample search's scratch folder holding census/ and sector/
PY=python3 sh $OUT/run_maslov.sh CENSUS_ROOT $WORK 2
~~~

About 1 h on 2 processes of the loaded machine, using Python 3.13 with NumPy, SciPy and Matplotlib, and clang++.
