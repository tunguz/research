# PC-3461 · New lines, 17 December 2026: the critical-value diagram

The question. As K varies, the order-n set {Θ(·, K) = n + 1} can gain or lose a component only at a K where Θ(·, K) has a critical point of value exactly n + 1. At integer values those critical points do not depend on the phase convention: they are the points where the order-n surface in (A, K) has a horizontal tangent plane. So "no detached family" reduces to "apart from the known tops, no critical point of the phase has an integer value". This folder proves that reduction (§2), draws the diagram of all critical points for three phases (§3–§5), and estimates what a certified version would cost (§6).

Labels. **WRITTEN ARGUMENT**: §2 only. **FLOATING POINT**: everything else (double-precision shooting; on this arm64 machine `long double` is the 64-bit double). Nothing here is **CERTIFIED**.

Notation. PROJECT is the PC-3461 folder; SCRATCH the scratch folder of the runs (§9). A = (log g, log p) are the axis data; X the scaled frame of the hand-over study (A = A_hom + J X); c(K) the lower homogeneous point; D(K) the open return region, bounded by the stable curve. Depth means distance to the stable curve along the ray from c(K), relative to that ray's length R; u = −log₁₀(depth). The phases:

- **Θ½ and Θ0.6**: the mid-section Prüfer phase of [the radial-phase study](../radial-phase/README.md), with section fraction f = ½ and 0.6;
- **It**: the half-time phase of [the counterexample search](../counterexample/README.md).

The normalized gradient gn = |∇Θ|·depth/(ω/πγ) is O(1) on generic points near the curve; a converged critical point has gn ≤ 10⁻⁷.

## 1. Verdict

1. **The reduction holds** (WRITTEN ARGUMENT, §2).
   - **Convention independence (Lemma A).** Near the order-n surface Z_n, any two phases of the angle-difference type satisfy Θ_a − (n+1) = κ·(Θ_b − (n+1)) with κ > 0 smooth. So they have the same critical points of value n + 1, with the same Morse index. The matrix C = H/∂_KΘ is the same for both; it is the second fundamental form of Z_n written as a graph K(A).
   - **Morse theory of K on Z_n (Lemma B).** The fibre Z_n(K) changes only at those critical points:
     - a circle is born where the Hessian is definite and ∂_KΘ < 0;
     - a circle dies where it is definite and ∂_KΘ > 0;
     - circles merge or split at a saddle.
   - **The certificate (Theorem C).** Take an interval J. Suppose that on Z_n over J the only critical point is the cap at the top (H > 0, ∂_KΘ > 0), and that Z_n is empty at one level above the top. Then Z_n over J is one disk. So no detached order-n component meets J.
   - **What it does not see.** It needs one base count per order. A family that exists over all of J and never meets a critical value is invisible without that count. The base can be a value-only statement at the top of J: at γ = 0.06 the minimum of Θ is 27.95, so orders 0–26 are absent there.
2. **The diagram** (FLOATING POINT). Every critical point was found from piecewise-linear (PL) Morse classification on polar grids, refined by Newton and continued in K:
   - Θ0.6 and Θ½ at 32 levels from K = 10⁻⁷ to γ = 0.06;
   - It at 66 full-circle levels from 10⁻⁷ to γ = 0.06, with branches continued down to 10⁻⁹.

   No critical point other than the basin minimum has an integer value at any sampled level. The smallest distance from an integer is:

   | phase | critical points besides the basin minimum | values | distance from the nearest integer |
   |---|---|---|---|
   | Θ0.6 | **none**, at all 32 levels | – | – |
   | Θ½ | one min/saddle pair for K ≤ 1.14·10⁻³; they annihilate there | 2.137–2.224 | ≥ 0.137 |
   | It | (a) a min/saddle pair for K ≤ 1.07·10⁻³, annihilating there | (a) 2.247–2.350 | ≥ 0.247 |
   | | (b) a second low min/saddle pair for K ≤ 1.433·10⁻⁴, annihilating at 0.6146 | (b) 0.580–0.615 | ≥ 0.385 |
   | | (c) a saddle next to the G ≥ 1 sliver at K = 10⁻⁵, 10⁻⁴ and 10⁻³ | (c) 1.657–1.673 | ≥ 0.327 |
3. **The basin minimum crosses each integer exactly at the known top** (FLOATING POINT, §4.2). This holds for every phase and for n = 0–11: at K_n (even n) and at M_n of odd_maxima.csv (odd n), to ≤ 8·10⁻¹⁶ relative.
   - **The tangency point is the same in all three conventions.** The positions of A* agree to ≤ 4·10⁻⁹.
   - So does the cap matrix C = H/∂_KΘ: to ≤ 4·10⁻⁶ at even n, and to ≤ 2·10⁻² at odd n, where finite differences limit the accuracy.
   - H and ∂_KΘ separately are convention-dependent. ∂_KΘ differs by a factor of 2.1 between Θ0.6 and It at n = 0. This confirms Lemma A numerically.
4. **The double end A_dbl** (FLOATING POINT, §5).
   - **The ray reversals of the radial-phase study are not critical points.** At the 5 Θ0.6 reversals resolved on 121 × 81 grids, the angular derivative at every fold point has one sign, at 6·10²–5.7·10⁴ per radian. No cell of those grids has a nonzero gradient index. At the 2 Θ½ reversals the 2-D grid is too coarse to resolve the fold, and the index test also finds nothing.
   - **The PL extrema on the tongue walls are grid artifacts.** Newton converged from none of 276 such seeds; the median of the smallest gn near a seed is 0.14.
   - **The tongue floor rises monotonically.** It does so on every angular-extremum curve, in windows of ±4·10⁻⁴ rad, at K = 10⁻⁴, 0.01 and 0.03 (It) and K = 0.01 (Θ0.6).
   - **The walls hit the precision limit.** Beyond depth 10^(−5.4) (K = 10⁻⁴) to 10^(−6.05) (K = 0.03), the phase steps by more than 0.05 over 2·10⁻¹¹ rad. That is below double-precision resolution, so no statement is made there.
5. **What is not covered.**
   - Pairs of critical points born and annihilated between two sampled levels, or closer together than a grid cell. The It pair was missed by the census grid at 5·10⁻⁴–10⁻³ and recovered only by continuation.
   - K < 10⁻⁹ (It), K < 10⁻⁷ (Θ), and K above γ = 0.06.
   - Depth below 10⁻⁹. This is left to the deep-end band, where ∂_rΘ > 0 excludes critical points, but that band is not proved.
   - The walls at A_dbl beyond the precision limit.
   - A crease-like line next to the G ≥ 1 sliver at K ≤ 10⁻³ in It. There Newton converges only to the saddle (c), and the gradient index alternates along a line, with values 1.60–1.67.
   - The G ≥ 5/4 hole of Θ at K ≤ 10⁻³. By §2.5 no Z_n reaches it.
6. **Cost** (§6). With one consistent box model (W = 4, the same data), the critical-value certificate needs 0.34–0.37 times the gradient-enclosure boxes of the S(K) certificate, plus a similar number of value-only boxes. About 90 % of the boxes the sample grid cannot decide lie within 0.3 rad of A_dbl. Scaled to the radial study's estimate of 2·10⁵ boxes for S(K), that is about 7·10⁴ gradient boxes and 3–5·10⁴ value boxes: roughly half the cost of S(K), 15–300 core-hours in C++. The same validated C² shooter is needed (1–2 weeks). The value test helps least near K_*, where 90 % of the boxes straddle an integer.

## 2. The reduction (WRITTEN ARGUMENT)

### 2.1 Setting and hypotheses

Fix an open interval J ⊂ (0, K_*). Let Ω_J = {(A, K): K ∈ J, A ∈ D(K)}. Let U ⊂ Ω_J be the open set where a phase Θ is defined: the shot reaches the cut, and its G stays below the continuation cap. Write Z_n = {(A, K) ∈ U: Θ = n + 1}, Z_n(K) for its fibre, and π(A, K) = K.

- **(H0) Integer levels.** Z_n is exactly the completed order-n set (non-affine order-n profiles plus the order-n affine resonances). For I this is UNIFORM_SHOT.md's theorem. For Θ and It it is the integer-level argument of their READMEs: the lifted angle difference never crosses a multiple of π, and the frame maps commute with +π.
- **(H1) Regularity.** Θ is C² (in fact real analytic) on U. This includes the affine locus d₀ = 0 and c(K): the divided mode is analytic there (UNIFORM_SHOT §3), even though the shooter's 0/0 at c(K) is numerical.
- **(H2) Divergence at the stable curve.** For every compact J' ⊂ J and every L, the set {Θ ≤ L} ∩ π⁻¹(J') stays at positive distance from the stable curves. The deep-end band of the radial-phase study (§4.2 there) and the passage lemma of the collar study are the evidence. This is not proved for K → K_* or at A_dbl, where the growth is slower along the tongue floor (§5.3).

### 2.2 Lemma A (convention independence at integer levels)

Let Θ_a, Θ_b be two phases of the angle-difference type. That is, Θ_x = (ĝ_x(θ_L) − ĝ_x(φ_R))/π, where:
- θ_L and φ_R are the lifted angles, at a section s_x(A, K) that depends smoothly on (A, K), of the left divided mode y_L and of the regular right solution y_R of the same linear mode equation y′ = M(s)y;
- ĝ_x is the lift of the angle map of a smooth orientation-preserving frame.

Then near Z_n there is a smooth κ > 0 with Θ_a − (n+1) = κ(Θ_b − (n+1)).

**Consequences.**
- (i) ∇_{(A,K)}Θ_a = κ∇Θ_b on Z_n.
- (ii) The critical points of Θ_a(·, K) and Θ_b(·, K) of value n + 1 coincide.
- (iii) At such a point H_a = κH_b and ∂_KΘ_a = κ∂_KΘ_b. So the index, the nondegeneracy, the sign of ∂_KΘ and C = H/∂_KΘ are the same for both.
- (iv) Where ∂_KΘ ≠ 0, Z_n is locally the graph K = k(A) with ∇k = −∇_AΘ/∂_KΘ. A critical point of value n + 1 is a horizontal tangency, and ∇²k = −C there.

**Proof.**
1. Liouville's formula (tr M = −r/2) makes W(A, K) = det(y_L(s), y_R(s))·exp(½∫₀ˢ r) independent of s. So W is one analytic function on U.
2. At a section s_x put δ = θ_L − φ_R. Then sin δ = W·exp(−½∫₀^{s_x} r)/(|y_L||y_R|).
3. On Z_n, δ = (n+1)π. Near Z_n, ε := δ − (n+1)π = (−1)^{n+1}·W·β_x, where β_x = exp(−½∫r)/(|y_L||y_R|)·(arcsin z/z)|_{z = sin ε} > 0.
4. Since ĝ_x(θ + π) = ĝ_x(θ) + π, Θ_x − (n+1) = (ĝ_x(φ_R + ε) − ĝ_x(φ_R))/π = ε·μ_x/π, with μ_x = ∫₀¹ĝ_x′(φ_R + tε)dt > 0.
5. Hence Θ_x − (n+1) = (−1)^{n+1}W·λ_x with λ_x = β_xμ_x/π > 0, and κ = λ_a/λ_b.
6. (i) follows by differentiating Θ_a − (n+1) = κ(Θ_b − (n+1)): the term (Θ_b − n − 1)∇κ vanishes on Z_n. (iii) follows by differentiating twice at a point where also ∇_AΘ_b = 0. (iv) follows by implicit differentiation of Θ(A, k(A)) = n + 1. ∎

The three phases here are of this type: they use the same left divided mode and the same right direction, at the mid-section or the half-time section, in the Prüfer or the E₊ frame.

### 2.3 Lemma B (Morse theory of the height K on Z_n)

Assume (H0)–(H2). Fix n and suppose:
- (a) the set Crit_n = {p ∈ Z_n: ∇_AΘ(p) = 0} over J is finite;
- (b) at each p ∈ Crit_n the A-Hessian H is nondegenerate and ∂_KΘ ≠ 0.

Then:
- Z_n ∩ π⁻¹(J) is a smooth surface, since dΘ ≠ 0 on it.
- h = K|_{Z_n} is a proper Morse function whose critical points are exactly Crit_n, with Hessian −C.
- For K, K′ in one component of J \ π(Crit_n), the fibres Z_n(K) and Z_n(K′) are isotopic. This is Ehresmann's theorem for the proper submersion h. In particular they have the same number of circles, with the same nesting.
- Crossing π(p) upward:
  - adds a circle if C is negative definite (for a minimum of Θ: ∂_KΘ < 0; for a maximum: ∂_KΘ > 0);
  - removes one if C is positive definite (for a minimum: ∂_KΘ > 0, the basin minimum rising through n + 1, a cap);
  - attaches a one-handle if C is indefinite: two circles merge, or one splits.

**Properness** is the only global input. Take a sequence in Z_n with K in a compact J′ ⊂ J. By (H2) it stays away from the stable curves. It stays away from the hole H (where the phase is not continued) by §2.5. It is bounded because D(K) is bounded, uniformly on J′. Its limits lie in U, and by continuity in Z_n.

### 2.4 Theorem C (the certificate) and its base case

Let J = (K_a, K_b) and fix n with top_n ∈ J, where top_n = K_n for even n and M_n for odd n. Suppose:
- **(C1)** Crit_n over J consists of one point (A*, top_n), with H positive definite and ∂_KΘ > 0;
- **(C2)** Z_n(K₁) = ∅ for some K₁ ∈ (top_n, K_b).

Then:
- Z_n(K) is empty on (top_n, K_b) and a single point at top_n.
- Z_n(K) is one circle on (K_a, top_n), since it is a small circle just below top_n by the Morse lemma.
- Z_n ∩ π⁻¹(J) is an open disk (a cylinder over (K_a, top_n) capped at top_n), so it is connected.

**No detached component.** The set of affine points A_n = Z_n ∩ {d₀ = 0} is closed and nonempty: it contains the order-n Kerr resonances for K < K_n. Let V be a component of Z_n \ A_n over J whose closure misses A_n. Then V would be open and closed in the connected disk, so V would be the whole disk, which contradicts A_n ≠ ∅. Every component therefore has Kerr in its closure, and no detached order-n component meets J. Components that live entirely below K_a are not excluded.

**For orders with top_n ≥ K_b** the same argument needs:
- (C1′) Crit_n = ∅ over J;
- a count at one level, for example the census's single circle.

**Base for many orders at once.** If min_A Θ(·, K_b) > N + 1, then (C2) holds for every n ≤ N at the level K_b. That is one value-only statement at one level, and it needs no derivatives. At γ = 0.06 the minimum is 27.95 for all three phases (§4.2), so N = 26.

**What the numerics must therefore show:** no critical point of Θ(·, K), at any K ∈ J, has an integer value, except the cap at each top. Critical points between integers are harmless. This is weaker than S(K) of the radial-phase study and survives where S(K) fails:
- the f = ½ band at small K;
- the ray reversals at A_dbl;
- the odd windows (K_n, M_n], where the cap is the only event.

### 2.5 The boundary of the domain

- **The G ≥ 1 sliver and the hole.** At K ≤ 5·10⁻³ some return shots overshoot G = 1 before the cut. Θ is continued up to G < 5/4 and is undefined beyond: the hole H, at K ≤ 10⁻³. It is continued up to G < 3; the census grids at K = 10⁻⁵, 10⁻⁴, 10⁻³ and 3·10⁻³ have no interior sample without It.
  - Let H₁ be the set of shots whose G exceeds 1 before the cut. H₁ is open, by continuous dependence on a finite segment, and contains H.
  - Every point of Z_n is a complete profile with 0 < G < 1 (MATCHING §1), so Z_n ∩ H₁ = ∅. Hence cl(Z_n) ∩ H = ∅.
  - So Z_n is at positive distance from H on compact K-ranges. The hole does not affect Lemma B. Critical points of Θ near the hole are irrelevant unless their value is an integer, and Z_n never comes near.
- **The affine locus and c(K).** Θ is analytic across them (H1). At the even resonances c(K_n) is the cap. At the odd resonances Z_n passes through c(K_n) with ∇Θ ≠ 0. That point is not a critical point, and the fibre's topology does not change at the odd K_n: only its Kerr marks merge.
- **How D(K) moves.** Lemma B uses only properness of h on Z_n. It does not need star shape or any parametrization of D(K) by K. Star shape from c(K) was observed at all levels but is not used.

### 2.6 What is new

The notes already use critical values of the projection to K on the order surfaces:
- TRANSITION_DIAGRAM.md and TAIL_BANDS.md §4, at high order and asymptotically;
- DETACHED_LEVELS.md, where the endpoints of a detached interval are critical values.

The new parts are:
- Lemma A: the critical points of a well-conditioned phase at integer values are convention-free, so one may hunt for them with any phase;
- the observation that critical points at non-integer values are irrelevant;
- the base case from one value-only statement at the top of J.

## 3. Method (FLOATING POINT)

1. **PL Morse classification** ([cv_morse.py](cv_morse.py)). This is done on polar grids from c(K), triangulated by the diagonal (i, k)–(i + 1, k + 1). The centre is one vertex, and the stable curve is a virtual vertex at +∞. The result is a sphere, so #min − #saddle + #max = 2 holds by construction (checked).
   - Grids reused:
     - the radial study's 420 and 220 rays at 21 levels (Θ½, Θ0.6);
     - the census's 360 and 1440 rays at 61 + 6 levels, base samples, u ≤ 11 (It);
     - the 8 A_dbl sectors.
   - New grids:
     - 240 rays × 90 samples to depth 10⁻⁹ at 11 extra levels (Θ½, Θ0.6) and 5 extra levels (It: 10⁻⁷, 10⁻⁶, γ = 0.15, 0.10, 0.06), in [cv_polar.py](cv_polar.py);
     - windows ±0.05 rad × 241 sinh-spaced rays around A_dbl at 7 levels for all three phases.
2. **Newton** on ∇Θ = 0 ([cv_newton.py](cv_newton.py)) from every PL critical point.
   - Finite-difference stencil with step 2·10⁻³·depth; the depth is recomputed by bisection at each step.
   - Steps are clipped to 0.3·depth.
   - Converged means gn < 10⁻⁷; the type comes from the Hessian.
3. **Continuation in K** ([cv_follow.py](cv_follow.py)). Factor 1.02–1.03 steps, a warm start, and bisection of the end of each branch.
4. **Failed seeds** ([cv_gnmin.py](cv_gnmin.py)): 310 seeds where Newton did not converge. For each, the smallest gn on a disk of radius ½·depth was found by Nelder–Mead, followed by Newton again.
5. **Tops** ([cv_tops.py](cv_tops.py)): secant iteration in K on min_A Θ = n + 1, then H, ∂_KΘ and C at the tangency.
6. **A_dbl** ([cv_reversal.py](cv_reversal.py), [cv_angular.py](cv_angular.py), [cv_zoom.py](cv_zoom.py), [cv_index.py](cv_index.py)):
   - 1-D location of each reversal on its ray;
   - 2-D grids with the winding number of the finite-difference gradient around every cell;
   - angular-extremum curves: at a critical point ∂_αΘ = 0, so Θ restricted to such a curve has derivative ∂_uΘ there. If Θ increases along every curve, the window has no critical point.

## 4. Results

### 4.1 The diagram

![critical-value diagram](figure_critical_values.png)

- **Panel (a).** Every converged critical point with 10⁻⁹ ≤ K ≤ 0.03 (circles), and the continued branches: minima solid, saddles dashed.
- **Panel (b).** The basin minimum near the top against K_* − K, with the tangency points at the tops (squares).

Table: [critical_values.csv](critical_values.csv) (phase, K, type, value, depth, source; 3135 rows).

**Branches besides the basin minimum.** Logs: [logs/follow1.txt](logs/follow1.txt), [logs/follow2.txt](logs/follow2.txt), [logs/gnmin.txt](logs/gnmin.txt).

| phase | branch | K range | values | end |
|---|---|---|---|---|
| Θ½ | min | 1.05·10⁻⁸ – 1.1525·10⁻³ | 2.1371 – 2.2236 | annihilates with the saddle at K ≈ 1.14–1.15·10⁻³, value 2.2235 |
| Θ½ | saddle | 2.05·10⁻⁶ – 1.1417·10⁻³ | 2.1776 – 2.2233 | below 2·10⁻⁶ Newton stalls at gn ≈ 2·10⁻⁴ (soft eigenvalue 4·10⁻⁵); the near-critical point stays at 2.176–2.18 down to 10⁻⁷ |
| It | min | 1.2·10⁻⁹ – 1.0753·10⁻³ | 2.2468 – 2.3496 | annihilates with the saddle at K ≈ 1.07–1.08·10⁻³, value 2.349 |
| It | saddle | 1.49·10⁻⁷ – 1.0707·10⁻³ | 2.2858 – 2.3494 | same pair |
| It | second min, saddle | 1.0·10⁻⁹ – 1.4332·10⁻⁴ | 0.5804 – 0.6146 and 0.5950 – 0.6146 | annihilate at K = 1.4332·10⁻⁴, value 0.6146 |
| It | saddle next to the G ≥ 1 sliver | found at 10⁻⁵, 10⁻⁴, 10⁻³ | 1.6566, 1.6581, 1.6727 | max G = 0.958 at the saddle (K = 10⁻⁴); see §5.4 |
| Θ0.6 | – | 32 levels, 10⁻⁷ – γ = 0.06 | – | only the basin minimum; 2 PL seeds next to the hole at K ≤ 10⁻⁶ have gn ≈ 0.45 |

As K → 0 the branch values converge:
- Θ½ minimum: 2.1401, 2.1378 and 2.1371 at 10⁻⁶, 10⁻⁷ and 10⁻⁸;
- It minimum: 2.2468 at 10⁻⁹.

They do not approach the integer 2. By Lemma A they could not touch it without every phase acquiring a critical point of value 2 there. That is a horizontal tangency of the order-1 surface, which the order-one proof excludes.

The Θ½ and It minima at small K sit at nearly the same point: X = (−22.80, −4.60) and (−22.77, −4.59) at K = 10⁻⁴. Their values differ (2.165 against 2.280), and Θ0.6 has nothing there. This is a convention effect of nearly equal sections, as the radial study found for the f = ½ band.

### 4.2 The tops: one tangency point, three conventions

[tops_table.txt](tops_table.txt); logs [logs/tops_0123.txt](logs/tops_0123.txt), [logs/tops_4_11.txt](logs/tops_4_11.txt).

| n | top | max \|K* − top\|/top | spread of A* between phases | \|A* − c\| | ∂_KΘ (Θ½ / Θ0.6 / It) | eigenvalues of C (It) | relative spread of C |
|---|---|---|---|---|---|---|---|
| 0 | K₀ = 0.0277690418108 | 0 | 0 (at c) | 0 | 42.2 / 48.9 / 23.3 | 0.0232, 0.0688 | 9·10⁻⁷ |
| 1 | M₁ = 0.0384916351358 | 4·10⁻¹⁶ | 4·10⁻¹⁰ | 2.9·10⁻² | 207 / 174 / 198 | 0.0283, 0.0886 | 8·10⁻⁶ |
| 2 | K₂ | 0 | 0 | 0 | 537 / 607 / 447 | 0.0247, 0.0980 | 1·10⁻⁶ |
| 3 | M₃ | 2·10⁻¹⁶ | 6·10⁻¹¹ | 6.3·10⁻³ | 1419 / 1317 / 1369 | 0.0215, 0.1022 | 1·10⁻⁴ |
| 4–11 | K_n, M_n | ≤ 8·10⁻¹⁶ | ≤ 4·10⁻⁹ (odd n) | 2.1·10⁻³ … 2.5·10⁻⁴ (odd n) | 2.8·10³ … 8.6·10⁴ | 0.011–0.019, 0.105–0.111 | ≤ 4·10⁻⁶ (even), ≤ 2·10⁻² (odd) |

Reading the table:
- At every top, H is positive definite and ∂_KΘ > 0. Each top is a cap (index 2 of h): a circle that dies as K increases.
- At the even tops the tangency point is c(K_n). There |∇_AΘ| ≤ 4·10⁻⁷ by finite differences, and min Θ − (n+1) ≤ 9·10⁻¹³.
- At the odd tops the minimiser is found independently for each phase, and the three agree to ≤ 4·10⁻⁹.
- The odd-n spread of C grows with n (10⁻⁴ … 2·10⁻²). That is the finite-difference Hessian on a stencil of 5·10⁻⁴·|A* − c|, with values accurate to about 10⁻¹².
- C is nearly the same for all n. The eigenvalue along the affine direction decreases slowly, and the other tends to about 0.11.
- The basin minimum increases with K at all sampled levels (panel (b)). It crosses each integer once, at the top, and reaches 27.95 at γ = 0.06 in all three phases.

## 5. The weak places

### 5.1 Small K

- **Θ0.6.** Only the basin minimum, at all levels down to 10⁻⁷.
  - The f = ½ band of the radial study (reversals at Θ ≈ 2.2, K ≤ 10⁻³) is the min/saddle pair of §4.1. It is between levels 2 and 3, with margin ≥ 0.137.
- **It.** The shallow minimum of the counterexample README §5.5 (It ≈ 2.26–2.30) is the minimum of the pair (a). It and its saddle exist from below 10⁻⁷ up to K ≈ 1.07·10⁻³. They are not "gone by K = 10⁻³" (§7, finding 2).
  - Pair (b), at 0.58–0.61, lies below the It ≥ 1 threshold of that README's extrema search.
- **The G ≥ 1 sliver.** Θ is undefined on 1–6 samples of the grids at K ≤ 10⁻³ (the hole). The PL seeds next to it do not converge (gn ≈ 0.45).

### 5.2 The ray reversals at A_dbl are not critical points

[reversal.txt](reversal.txt). For each reversal listed in the radial study's rp_dbl_f*.txt:
- the reversal was located on its ray with 1601 points in u ∈ [2, 6];
- Θ was computed on a 121 × 81 grid, ±3·10⁻³ rad × ±0.25 in u;
- the fold points (∂_uΘ = 0) and the gradient index of every cell were found.

| phase | K | reversal on the ray (Θ) | fold points | ∂_αΘ at the folds (per rad, scaled) | nonzero-index cells |
|---|---|---|---|---|---|
| Θ0.6 | 10⁻⁴ | 8.0885 → 8.0791 at u = 4.41 | 23 | −4.5·10⁴ … −3.9·10⁴ | 0 |
| Θ0.6 | 5·10⁻³ | 8.9887 → 8.9765 at u = 4.43 | 10 | 4.8·10⁴ … 5.1·10⁴ | 0 |
| Θ0.6 | 0.01 | 9.2763 → 9.2316 at u = 4.17 | 26 | 4.4·10⁴ … 5.0·10⁴ | 0 |
| Θ0.6 | 0.015 | 9.4127 → 9.3881 at u = 3.87 | 22 | 6.5·10² … 4.6·10⁴ | 0 |
| Θ0.6 | 0.03 | 12.5817 → 12.5693 at u = 4.00 | 10 | 6.3·10³ … 5.7·10⁴ | 0 |
| Θ½ | 5·10⁻³ | 8.8226 → 8.8200 at u = 4.36 | 0 on the grid | – | 0 |
| Θ½ | 0.01 | 8.8852 → 8.8807 at u = 3.99 | 0 on the grid | – | 0 |

Θ0.6 at K = 10⁻³ (a 2·10⁻³ reversal) was not reproduced at this resolution. For the two Θ½ rows the reversal (2.6·10⁻³ and 4.5·10⁻³ in Θ) is found on the 1-D ray scan but not resolved by the 2-D grid (Δu = 0.006), so only the index test applies there.

**What a reversal is.** It is a ray that is tangent to a level curve twice. A level curve near a hairpin wall bends slightly across the nearly radial ray. At the two tangencies the derivative along the ray vanishes, but the gradient does not: it points across the wall, with an angular derivative of 6·10²–5.7·10⁴ per radian. The PL "maxima" of these grids (up to 15 per window) all sit in cells of index 0: they are the anisotropic-grid ridges that the counterexample search also saw.

### 5.3 The tongue and its walls

- **No Newton convergence on the walls.** On the census, the sectors and the ±0.05 rad windows, the PL maxima and saddles on the tongue walls sit just below even integers: 3.6–3.9, 5.3–5.9, 7.4–7.8, 9.3–9.8, 11.5–11.7, 13.6. From none of them did Newton converge.
- **Smallest gradient near the seeds.** The smallest gn on a disk of radius ½·depth around each seed has median 0.14 and 5th percentile 2.3·10⁻³. The lowest values away from small K are:
  - 1.3–2.4·10⁻³ at K = 0.01, Θ ≈ 13.6–13.8, depth 7–9·10⁻⁷;
  - 3.6·10⁻⁴ at K = 0.003, Θ ≈ 15.35, depth 10⁻⁸.

  Both lie in or beyond the precision-limited part of the walls.
- **Angular-extremum curves** ([ang_it_0.0001.txt](ang_it_0.0001.txt), [ang_it_0.01.txt](ang_it_0.01.txt), [ang_it_0.03.txt](ang_it_0.03.txt), [ang_th60_0.01.txt](ang_th60_0.01.txt)). The windows are ±4·10⁻⁴ rad, u = 3–6.5, 71 radii, with adaptive angular sampling to ΔΘ ≤ 0.05.
  - The tongue floor is one minimum curve. Θ increases along it at every step:
    - It, K = 10⁻⁴: from 2.24 to 4.61, step increments ≥ 0.005 per Δu = 0.05;
    - It, K = 0.01: from 3.27 to 5.04;
    - It, K = 0.03: from 4.56 to 7.75;
    - Θ0.6, K = 0.01: from 3.64 to 5.26.
  - All other curves increase too, before the precision limit. The single decrease (It, K = 0.01, u = 6.45) lies beyond it.
- **The precision limit.** Beyond u = 5.40 (K = 10⁻⁴), 5.85 (K = 0.01) and 6.05 (K = 0.03), the walls contain steps of more than 0.05 in phase over ≤ 2·10⁻¹¹ rad.
  - At K = 0.01, u = 6.6, sampling down to 10⁻¹⁶ rad finds tens of spurious extrema within 10⁻¹² rad of the wall at Θ ≈ 11.2–13.
  - Along a ray the phase stays smooth. Across the walls, double precision cannot resolve it there.

### 5.4 Next to the G ≥ 1 sliver (It, K ≤ 10⁻³)

- Newton converges only to the saddle (c), and only in narrow K-windows.
- A 121 × 81 zoom (±0.03 rad, ±0.6 in u; [logs/zoom_sliver.txt](logs/zoom_sliver.txt)) shows a line of PL minima and maxima at It = 1.60–1.67, with gradient indices alternating ±1 along the line (sum 0). That is the signature of a crease, not of isolated nondegenerate critical points.
- So the Newton-confirmed counts at K = 10⁻⁴ (3 minima, 3 saddles) do not close the Euler count #min − #saddle + #max = 1. The missing point is in this crease.
- The likely cause is the shooter's side and cap logic near G = 1. Nothing here is closer than 0.33 to an integer, and no solution lies there.
- This is not resolved.

## 6. Cost of a certified version

**Boxes.** [cost_f0.60.txt](cost_f0.60.txt), [cost_f0.50.txt](cost_f0.50.txt), from [cv_cost.py](cv_cost.py).

The model:
- Polar boxes on the ray data of the radial study, ρ ∈ [0.05, 1 − 10⁻³], with wrapping factor W = 4.
- A **value box** passes if Θ_centre ± W(|∂_ρΘ|w_ρ + |∂_αΘ|w_α)/2 contains no integer. This needs a C¹-validated shot.
- A **gradient box** passes if the enclosure of ∂_ρΘ or of ∂_αΘ excludes 0. This needs a C² shot with ∇Θ.
- Otherwise the box is split. Boxes below the sample spacing count as **grid-limited**.
- S(K) uses the same model with the ∂_ρΘ > 0 test on every box above Θ_c.

| | CV: value boxes | CV: gradient boxes | CV: grid-limited | S(K): gradient boxes | S(K): grid-limited | share of CV boxes needing the gradient |
|---|---|---|---|---|---|---|
| f = 0.6, 21 levels | 3.7·10⁴ | 9.3·10⁴ | 2.3·10⁴ | 2.5·10⁵ | 4.3·10⁴ | 0.47 (K = 10⁻⁴) … 0.96 (γ = 0.06) |
| f = ½, 21 levels | 5.6·10⁴ | 1.3·10⁵ | 2.7·10⁴ | 3.8·10⁵ | 7.3·10⁴ | 0.40 … 0.96 |

**Reading.**
- The critical-value certificate needs 0.34–0.37 times the gradient boxes of S(K), plus value boxes worth about 0.15–0.2 of S(K). In total that is about half.
- About 90 % of the grid-limited boxes lie within 0.3 rad of A_dbl: 910 of 1044 at K = 0.01, 964 of 1025 at K = 0.0438. The rest are in the band ρ > 0.99.
- The value test helps most at small K, where integers are sparse, and least near K_*: there 90 % of the boxes straddle an integer and the certificate is essentially S(K) with either gradient component allowed.
- The absolute numbers of this model are about 10 times the radial study's (2·10⁵ for S(K) over 10⁻⁴ ≤ K ≤ γ = 0.06). That is because of the pessimistic sample-based enclosures and the deeper region. The ratio is the meaningful output.

**What the certified version would need**, scaled to the radial study's estimate:
- **Bulk.** About 7·10⁴ C² boxes and 3–5·10⁴ C¹ boxes over 10⁻⁴ ≤ K ≤ K(γ = 0.06): 15–300 core-hours in C++.
- **Shooter.** The validated C² shooter with ∇Θ, which does not exist yet: 1–2 weeks.
- **K-direction.** Slabs as in the radial study, about 70. Plus the gap between slabs: a box in (A, K) passes the value test only if the K-enclosure also misses the integers.
- **Tops.** One local cap certificate per order (H > 0 and ∂_KΘ > 0 enclosed on one box around (A*, top_n)): minutes each.
- **Deep end** (depth < 10⁻³ … 10⁻⁹). No critical point follows from ∂_rΘ > 0. That is the deep-end band, the same written argument that S(K) needs.
- **Base.** min Θ(·, K_b) > N + 1 at one level K_b: value boxes only, of the order of 10³–10⁴ boxes for N = 26 at γ = 0.06 (rough estimate; the margin is 0.95).
- **Not covered by boxes in double precision.**
  - The A_dbl walls beyond the precision limit (§5.3): a local analysis or a multiple-precision shooter.
  - The crease next to the G ≥ 1 sliver at K ≤ 10⁻³ for It (§5.4). Θ0.6 avoids it, so use Θ0.6.
  - K → K_* and K → 0.

The phase to certify is **Θ0.6**. It is the only one of the three with no critical point besides the basin minimum, so the gradient test is never asked to separate two nearby critical points.

## 7. Findings about the notes and earlier reviews

1. **Radial-phase README, §7 finding 6 and §5.2: the A_dbl reversals are not critical points.**
   - That README says "Next to A_dbl, isolated pairs of critical points sit between integer levels in both variants". The local maximum and minimum it found are critical points of Θ restricted to the ray, not of Θ.
   - At the 5 Θ0.6 reversals resolved in 2-D the angular derivative at every fold point is one-signed (6·10²–5.7·10⁴ per radian), and at all 7 reproduced reversals no grid cell has a nonzero gradient index (§5.2).
   - Its conclusion that "none of these touches an integer level" stands. The integer statement there is unaffected.
2. **Counterexample README, §5.5: the shallow It minimum is not "gone by K = 10⁻³".** It persists, with its saddle, to K ≈ 1.07·10⁻³ at It ≈ 2.35. Between 5·10⁻⁴ and 10⁻³ the 360-ray census grid does not resolve the pair; continuation in K does. Also:
   - "Only one was found" holds for its search, which looked at extrema with It ≥ 1. A second low min/saddle pair (It = 0.58–0.61, K ≤ 1.43·10⁻⁴) lies below that threshold.
   - A saddle at It ≈ 1.66 sits next to the G ≥ 1 sliver, and that search looked at extrema only.
   - All of these lie between integers, so the conclusions there stand.
3. **The census grids miss close pairs.** The resolution statement of the counterexample README ("a closed curve smaller than a grid cell can be missed") applies to critical points too. The pair (a) was invisible at 5·10⁻⁴ and 7·10⁻⁴. A critical-value search must continue branches in K rather than rely on PL classification at fixed levels.
4. **Precision at the walls.** At A_dbl the walls of the tongue contain phase steps of more than 0.05 over ≤ 2·10⁻¹¹ rad beyond depth 10^(−5.4) to 10^(−6.05) (K = 10⁻⁴ to 0.03). In angle, this is below double-precision resolution.
   - This does not affect the ray-based results of the radial and counterexample studies, which sample along rays.
   - It does limit what the 600-ray sectors (spacing 5.3·10⁻⁴ rad) and any angular analysis can say there. The counterexample README's "inside the tongue beyond 10⁻⁸ ρ_s even the sectors do not resolve the hairpins" is, for the walls, already true at about 10⁻⁶.
5. **No error found** in:
   - K_n and M₁ … M₁₁ of odd_maxima.csv (reproduced to ≤ 8·10⁻¹⁶ as the zeros of min Θ − (n+1), in three conventions);
   - Θ(c(K_n)) = n + 1;
   - the radial README's statement that ∇Θ(c(K_n)) vanishes at even and not at odd resonances;
   - the use of critical values of K in TRANSITION_DIAGRAM.md and TAIL_BANDS.md.

## 8. Files

**Code**

| file | what |
|---|---|
| [cv_morse.py](cv_morse.py) | PL Morse classification on a triangulated polar grid (self-test: `python cv_morse.py`) |
| [cv_phase.py](cv_phase.py) | the three phases at a point; distance to the stable curve |
| [cv_newton.py](cv_newton.py) | Newton on ∇Θ = 0 with depth-scaled stencils |
| [cv_grid.py](cv_grid.py) | PL critical points of the radial-study and census grids |
| [cv_refine.py](cv_refine.py) | Newton from every PL critical point of those grids |
| [cv_sector.py](cv_sector.py) | the same on the census's A_dbl sectors |
| [cv_polar.py](cv_polar.py) | new polar grids (full circle or A_dbl window), PL and Newton |
| [cv_follow.py](cv_follow.py) | continuation of critical points in K |
| [cv_tops.py](cv_tops.py) | integer crossings of the basin minimum; H, ∂_KΘ and C at the tangency |
| [cv_collect.py](cv_collect.py) | collects the seeds where Newton failed |
| [cv_gnmin.py](cv_gnmin.py) | smallest gradient near each of those seeds, then Newton |
| [cv_zoom.py](cv_zoom.py) | fine local grid in (angle, u) |
| [cv_index.py](cv_index.py) | gradient winding number of every cell of a grid |
| [cv_reversal.py](cv_reversal.py) | the radial study's reversals: 1-D location, 2-D index test |
| [cv_angular.py](cv_angular.py) | angular-extremum curves in the tongue |
| [cv_cost.py](cv_cost.py) | box counts, critical-value certificate against S(K) |
| [cv_diagram.py](cv_diagram.py) | the table and the figure |
| [cv_toptable.py](cv_toptable.py) | the table of §4.2 |
| [run_all.sh](run_all.sh) | all passes in order |

**Results**

| file | what |
|---|---|
| [figure_critical_values.png](figure_critical_values.png), [critical_values.csv](critical_values.csv) | the diagram and its table |
| [tops_table.txt](tops_table.txt) | §4.2 |
| [reversal.txt](reversal.txt), [ang_*.txt](ang_it_0.01.txt) | §5.2, §5.3 |
| [cost_f0.60.txt](cost_f0.60.txt), [cost_f0.50.txt](cost_f0.50.txt) | §6 |
| [logs/](logs/) | every run: PL and Newton per level, continuation, gradient minimization, windows, zooms |

Bulk data (grids, npz) stay in SCRATCH/data, about 30 MB.

## 9. Reproduce

Python 3.13 with NumPy, SciPy and Matplotlib; clang++. Times are wall-clock with 2 processes on a loaded 36-core machine; about 45 min in all.

~~~sh
SCRATCH=/path/outside/the/repo
OUT=<this folder>
RAYS=<radial-phase SCRATCH>/data          # rays_K*_c_f0.50.npz, rays_K*_c_f0.60.npz
CENSUS=<counterexample SCRATCH>           # census/, census1440/, sector/
mkdir -p $SCRATCH/code
cp $OUT/*.py $OUT/run_all.sh $SCRATCH/code/
cp $OUT/../radial-phase/rp_lib.py $OUT/../counterexample/cx_lib.py $SCRATCH/code/
clang++ -O3 -std=c++20 -shared -fPIC $OUT/../radial-phase/rp_shoot.cpp -o $SCRATCH/librpshoot.so
clang++ -O3 -std=c++20 -shared -fPIC $OUT/../counterexample/cx_shoot.cpp -o $SCRATCH/libcxshoot.so
sh $SCRATCH/code/run_all.sh python3 $SCRATCH $OUT $RAYS $CENSUS PROJECT/odd_maxima.csv
~~~

The tops table is printed from SCRATCH/data/tops*.npy by [cv_toptable.py](cv_toptable.py).
