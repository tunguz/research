# PC-3461 · New lines, 17 December 2026: monotonicity as a Sturm comparison (Hellmann–Feynman test)

**The question.** UNIFORM_SHOT §4 puts the mode of a shot in Liouville form Y'' + VY = 0. If the order-n set is the zero set of the n-th eigenvalue λ_n of a self-adjoint problem built on this equation, Hellmann–Feynman gives ∂λ_n as a weighted integral of the variation of V, plus boundary terms. Suppose that variation, taken at matched times along rays from c(K), had one sign pointwise along every shot. Then every order would cross every ray once, for all orders at once, from one inequality. This folder sets up the eigenvalue problem, derives the formula with all its boundary terms, and tests the pointwise sign.

Labels: **CERTIFIED** (interval arithmetic): nothing here. **WRITTEN ARGUMENT**: §2, as marked. **FLOATING POINT**: §3–§4 (double precision; `long double` is the 64-bit double on the machine used).

Notation: PROJECT is the PC-3461 folder and SCRATCH the scratch folder of the runs (§8). Units Λ = −1, unit axis slope. The shot is UNIFORM_SHOT (6) in proper distance s, with state X = (r, G, A, u, v) and q = √Q (q' = rq/2). S = s_cut is the time of the cut r = −32, and h_R is the right ratio there. Rays, the scaled frame, c(K), Θ (the mid-section phase, f = ½) and R (the distance from c(K) to the stable curve along the ray) are as in [the radial-phase study](../radial-phase/README.md). "Outside the dip" means Θ > Θ_c := Θ(c(K)).

## 1. Verdict

**No: there is no comparison-type proof of single crossing from a pointwise inequality.** None of the natural matched times gives a pointwise sign, even outside the dip and even on the core of the shot alone. The obstruction is the bulk term, not the boundary terms. In detail:

1. **The eigenvalue problem exists and is exact.** WRITTEN ARGUMENT (§2.1–2.3): −Y'' − VY = λY on (0, S], with the regular (limit-point) left end and the Robin condition Y'/Y = β := 40 + 320/h_R at the cut. Then sign λ_n = sign(n + 1 − I), so {λ_n = 0} = {I = n + 1} is the order-n set, and λ_n has exactly n interior zeros. Beyond the cut the regular mode has no zero. A concatenated version that runs to the virtual right axis has the same zero sets and the same signs.
   - FLOATING POINT checks:
     - 360 census solutions (orders 0–5): |λ_n| ≤ 1.5·10⁻¹⁰, at most 2·10⁻¹⁰ of the gap λ_{n+1} − λ_n, and λ_{n−1} < 0 < λ_{n+1}.
     - An independent finite-difference matrix reproduces the eigenvalues, in sorted order, to O(h²) (≤ 1.2·10⁻⁴).
     - sign λ_n = sign(n + 1 − Θ) on all 58,328 eigenvalues of the survey.
2. **Hellmann–Feynman** holds for every matched time ξ, with an explicit Schwarzian term and Robin and moving-end boundary terms (§2.4). FLOATING POINT check: computed in two different times, it agrees with itself to 3·10⁻⁵ relative and with finite differences of λ_n to 1.5·10⁻⁵ (15,257 checks, median 2.5·10⁻⁸).
3. **Pointwise sign.** Survey: 12 levels from K = 10⁻⁴ to γ = 0.15, 64 rays per level, 49 samples per ray. Of these, 36,240 samples lie outside the dip. For seven time variables (§3.2), pointwise 𝒱 ≥ 0 holds on the **whole** shot on:

   | time | whole shot |
   |---|---|
   | left-anchored s (Hadamard form) | 23 % |
   | right-anchored s | 3.6 % |
   | r-time (r is monotone on only 64 % of the shots) | 0.8 % |
   | dilation s/S | 0 % |
   | volume x/x_cut | 0 % |
   | both passage-adapted weights | 0 % |

   Restricted to the core |r| ≤ 3 the best time is the dilation, at 67 %. Its pass rate falls with depth: 88–93 % for ρ/R < 0.6 and 41–43 % for ρ/R ≥ 0.9. A family of tanh-step passage times, optimised for each sample, reaches 49–94 % on the core, depending on K (§3.5).
4. **Where and which term.**
   - (a) **Right end** (r < −3), for every time that is not a translation there: the cut sits at a fixed distance ≈ 1/16 from the virtual right axis, whose inverse-square singularity a dilation mismatches.
   - (b) **Left end** for fixed-s matching: the sign of the O(s²) coefficient of δV.
   - (c) **Core**: lobes in the approach to E₊ (r ≈ 1–1.8 at small K, r ≈ 0.3–0.6 near K_*). They come from the focus components of the variational field, and at small K from forbidden pockets (V < 0) inside the core, where stretching contributes 2ξ'V < 0.

   The boundary terms are not the obstruction. In the Hadamard form the cut term has the right sign:
   - V(S) + β² > 314 by a written bound;
   - δS > 0 on 100 % of the samples.

   For every time that fixes both ends with ξ' > 0 at the cut, the Robin term has the **wrong** sign (β < 0). That term is tiny, Y(S)²/∫Y² ≤ 3·10⁻⁹, but it means "pointwise sign in a time fixing both ends" is not by itself sufficient (§6, item 1).
5. **Weaker conditions.**
   - **Weighting by φ_n² rescues the integral, not the inequality.** With the dilation, the negative set of 𝒱 carries a median 4·10⁻⁵ of the φ_n² mass, but up to 0.61. The ratio ∫𝒱⁻φ²/∫𝒱⁺φ² has median 2·10⁻⁵, 99th percentile 0.69 and maximum 1.38. ∂λ_n < 0 at 99.6 % of the eigenvalues next to zero. The 225 exceptions all have |λ_n| ≥ 0.15, so no integer level is affected (§3.4).
   - **The best n-independent condition is a two-mode one.** On the core, the 2×2 matrix M_ij = ∫𝒱 Y_iY_j over a basis of λ = 0 solutions must be PSD for *any* core-supported matched time to give a pointwise sign. This is necessary always (WRITTEN ARGUMENT) and sufficient when the solutions turn by at least π (sketch). It is a "positive path" in Arnold's sense.
     - FLOATING POINT: with dilation at the core ends M is PSD on 97.8 % of 18,072 samples outside the dip. Its median μ_min/μ_max is 0.54–0.93.
     - It fails (i) next to the dip (ρ/R ≤ 0.12, Θ − Θ_c ≤ 0.022) and (ii) at K ≤ 10⁻³ on deep samples (ρ/R ≥ 0.95) in a sector of directions.
   - Neither weaker condition is cheaper to certify than ∂_rΘ itself (§5).
6. **Sample-dependent times add nothing** (WRITTEN ARGUMENT, sketch, §2.6). If the time may depend on the sample, the comparison inequalities can be met at a point of the order-n set exactly when ∂λ_n ≤ 0 there. So the comparison carries information beyond Hellmann–Feynman only through a *sample-independent* rule for the time, and no such rule was found.

**What is new and useful.** The eigenvalues λ_n are well-conditioned functions whose zero sets are the order sets. At census solutions of order 5, λ_5 ≤ 1.5·10⁻¹⁰, while the cut phase I is off by up to 5.5·10⁻³ (it is a staircase). The Hellmann–Feynman form also gives ∂λ_n at the order set from the shot's own mode Y = q^{1/2}v alone.

## 2. The eigenvalue problem (WRITTEN ARGUMENT)

### 2.1 Liouville form and the Robin problem

**The λ-mode equation.** UNIFORM_SHOT §4: Y = q^{1/2}v satisfies Y'' + VY = 0 with V = (35/2)G − 5/2 − (35/16)r². Check: Y' = q^{1/2}(10u − (5/4)rv). In Y'' the u-terms cancel, and the v-terms give −V. For general λ, put

  u' = ru − (G + λ/10)v,  v' = 10u − (3/2)rv.

The same computation then gives Y'' + (V + λ)Y = 0. So the λ-problem is the mode equation of (6) with G → G + λ/10 in the u-equation only, along the frozen background (r(s), G(s)) of the shot.

**Left end** (the axis, s → 0). Q = x + (3g − 1)x² + … and s = 2√x(1 − (3g − 1)x/6 + …), so r = (2/s)(1 + (3g − 1)s²/3 + O(s⁴)). This gives

  V = −35/(4s²) + 10/3 + O(s²),

with a **universal** constant term (consistent with V = 10/3 + (35/6){x, s} of research/detached/general/projective.md §2):
- The indicial roots are 7/2 and −5/2. The coefficient 35/4 ≥ 3/4, so the end is limit-point and non-oscillatory.
- The L² solution is the regular one, Y ~ s^{7/2}(1 − (10/3 + λ)s²/16 + …), i.e. v ~ s³: the divided mode of UNIFORM_SHOT §3.
- The shooter starts the λ-mode from the divided λ = 0 germ with u → u − λ s₀ v/80 (error O(λ s₀⁴), s₀ ≈ 0.02).

**Right end** (the cut, s = S). The regular right direction is (u, v) ∝ (32, h_R) at r = −32. In Liouville variables this is the Robin condition

  Y'/Y = 10u/v − (5/4)r = 320/h_R + 40 =: β.

- UNIFORM_SHOT §2 gives |h_R + 10/3| < 0.2. Hence β ∈ (−62.2, −50.5), so β < 0.
- V(S) = (35/2)G(S) − 2242.5 with 0 < G < 5/4, so V(S) + β² > 2557 − 2243 > 314.

**The operator.** L = −d²/ds² − V on L²(0, S), with no condition at 0 (limit-point) and the Robin condition at S, is self-adjoint and bounded below, with discrete spectrum λ_0 < λ_1 < …. Its n-th eigenfunction has exactly n zeros in (0, S): this is standard oscillation theory for one regular end and one limit-point non-oscillatory end.

### 2.2 Zero sets and signs

Let φ(s; λ) be the lifted angle of (Y', cY), c > 0, for the left-regular solution, with φ(0⁺) = 0.
- φ(S; λ) is continuous and strictly increasing in λ, with ∂_λφ = c∫₀^S Y²/(Y'² + c²Y²)(S).
- φ(S; λ) lies in (0, π/2) for λ → −∞ and tends to +∞ as λ → +∞.
- The Robin direction has angle φ_β = arg(β + ic) ∈ (π/2, π).

Hence λ_n is the unique λ with φ(S; λ) = φ_β + nπ.

The map (u, v) ↦ (Y', cY) = q^{1/2}(10u − (5/4)rv, cv) is linear with determinant 10cq > 0. Its lifted circle map is increasing and commutes with +π. It sends the left angle θ of UNIFORM_SHOT (7) to φ, on the same branch (no zero on the germ), and the right direction arctan(h_R/32) ∈ (−π/2, 0) to φ_β − π. Therefore

  I(0) > n + 1 ⟺ φ(S; 0) > φ_β + nπ ⟺ λ_n < 0,  and  {λ_n = 0} = {I = n + 1}.

The affine case uses the divided (auxiliary) mode, as in UNIFORM_SHOT §3. Since ⌊Θ⌋ = ⌊I⌋ (radial-phase README §2.1), also sign λ_n = sign(n + 1 − Θ).

### 2.3 The end piece beyond the cut

On the virtual right germ (t ∈ [0, δ], s-length < 1) the regular mode has d ≠ 0 and e = dh with h < 0 (UNIFORM_SHOT §2). So u and v, and hence W, never vanish there.

**Concatenated problem.** Concatenate the shot on (0, S) with the virtual germ, run to the virtual right axis. The potential is C² across S, since the two pieces share (r, G, A, u) at the cut. The new right end is again limit-point with V = −35/(4d²) + 10/3 + O(d²), where d is the distance to that axis.
- The concatenated operator has the same zero sets {λ_n = 0} = {I = n + 1}.
- It has the same index: the zero mode has no zero beyond the cut.
- Its eigenvalues have the same signs (same Prüfer argument, with a λ-dependent right angle that decreases in λ).
- Off the zero sets its eigenvalues differ from the Robin ones.

All numerics use the Robin form.

### 2.4 Hellmann–Feynman with a matched time

**The matched variation.** A one-parameter family of shots (parameter ρ along a ray) is compared through a family of times τ(s; ρ), with matching field ξ = ∂_ρ s|_τ. The Liouville transformation Z = σ'^{−1/2}Y, s = σ(τ), gives Z_ττ + ṼZ = −λσ'²Z with Ṽ = σ'²(V∘σ) + ½{σ, τ}. Its variation at fixed τ is σ'²𝒱, where

  𝒱 = δV|_s + ξV' + 2ξ'V + ½ξ'''   (in s units; for λ ≠ 0 replace V by V + λ).

For λ = 0 and any solution Y of Y'' + VY = 0:

  (ξV' + 2ξ'V + ½ξ''')Y² = (d/ds)B_ξ(Y),  B_ξ(Y) = ξY'² + ξVY² − ξ'YY' + ½ξ''Y².

**The formula.** For the Robin problem with ξ(S) = δS (the cut is matched to the cut):

  δλ_n ∫Y_n² ds = −∫₀^S 𝒱 Y_n² ds − Y_n(S)² [δβ + βξ'(S) − ½ξ''(S)].

The left end contributes nothing because Y_n ~ s^{7/2}. Two special cases:
- **Hadamard form** (left-anchored s, ξ = 0, moving cut): δλ_n ∫Y_n² = −∫δV|_s Y_n² − Y_n(S)²[δβ + (V(S) + λ_n + β²)δS]. At λ_n = 0 the bracket is δβ + (V(S) + β²)δS, and V(S) + β² > 314.
- **Times fixing both ends** with ξ'(S) > 0 (dilation: ξ'(S) = δS/S): the term βξ'(S)Y(S)² is negative, so the Robin term pushes λ_n *up*.

At a point of the order-n set, Y_n is the shot's own mode q^{1/2}v. So ∂λ_n there is computable from the shot and its variational field alone.

**Connection to existing notes.** research/detached/general/projective.md §3 ("a nonzero infinitesimal variation through regular profiles also changes the potential in both directions") is the case δλ_n = 0 along the order set, in the dilation or volume time. Rays meet the order sets obliquely, so their variation has a tangential part with both signs. This is a structural reason to expect mixed signs.

### 2.5 The two-mode criterion (positive paths)

Let ξ = ξ₀ + η with η supported in the interior of the core [a, b]. Then 𝒱 changes by L*η = ½η''' + 2Vη' + V'η. The identity above gives ∫_a^b (L*η) Y_iY_j = 0 for all solutions Y_i, Y_j.

**Necessity (proved).** If some such η gives 𝒱 ≥ 0 on [a, b], then M_ij = ∫_a^b 𝒱_{ξ₀} Y_iY_j is positive semi-definite.

**Sufficiency (sketch).** If the solution curve s ↦ (Y_1(s), Y_2(s)) turns by at least π on [a, b], the nonnegative quadratic forms on it are sums of squares. By Farkas (Hahn–Banach), PSD then suffices.

**Interpretation.** M ≥ 0 says the variation of the transfer matrix over [a, b] is a positive path in SL(2, ℝ). Every solution's Prüfer angle at b then increases, which is an all-levels statement independent of frames (compare review/strategy-2026-12-17-beyond-orders §F). The base ξ₀ enters only through its 2-jets at a and b.

### 2.6 Remark: sample-dependent times (sketch, not checked in detail)

On the whole interval (0, S], admissible times are dilation-like at the axis (ξ = κs + …) and have free ξ'(S), ξ''(S) at the cut. In the Farkas dual:
- The singular axis removes every test function except the squares of the regular left solution. Y_2² is not integrable. Y_LY_2 has boundary form 3κW ≠ 0 at 0, where W is the Wronskian of Y_L and Y_2.
- The free jets at the cut force that solution to satisfy the Robin condition.

Hence a time with 𝒱 ≥ 0 and a nonnegative Robin term exists at a sample of the order-n set iff ∂λ_n ≤ 0 there. Off the order sets the cut jets alone can satisfy the inequalities, so they carry no information. The comparison therefore adds content only through a fixed rule for the time.

## 3. Numerics (FLOATING POINT)

### 3.1 Tools and checks

[hf_shoot.cpp](hf_shoot.cpp) is the radial-phase shooter (rp_shoot.cpp, unchanged) plus an extension:
- `shot_dense`: the shot to the cut, with the first five Taylor coefficients in s of (r, G, A, u, v, q, x) on the absolute grid s_j = 0.01 j.
- `mode_dense`: the left-regular λ-mode and I(λ).
- `mode_right`: the Robin solution carried back from the cut.

λ_n is the root of I(λ) = n + 1 (Illinois regula falsi).

The variation δ = ∂_ρ (ρ in scaled units along the ray) is a central difference at fixed s, with step h = 10⁻⁴·min(ρ, R − ρ, 0.05R). For each time, the matched variation is formed exactly from the Taylor data: 𝒱 = T²(∂_ρF|_s + F_s ξ), where T = τ_s, F = (V + λ − T''/(2T) + ¾(T'/T)²)/T² and ξ = −∂_ρτ|_s/T. Changing h by a factor 10 changes 𝒱 by ≤ 10⁻⁵ of its scale.

Checks ([hf_checks.txt](hf_checks.txt), [hf_survey_tables.txt](hf_survey_tables.txt) Table 6):
- **Census.** 360 solutions (60 per order 0–5, K = 10⁻⁴ … 0.0435): |λ_n| ≤ 1.5·10⁻¹⁰, |λ_n|/(λ_{n+1} − λ_n) ≤ 2.1·10⁻¹⁰, and λ_{n−1} < 0 < λ_{n+1} in all cases.
- **Independent discretisation.** 18 shots (K = 10⁻⁴, 0.02, 0.0425; two rays; ρ/R = 0.3, 0.9, 0.999), all eigenvalues up to n = 22. The second-order finite-difference matrix (Dirichlet at s₀, Robin by ghost point, h = 0.0025) agrees to ≤ 1.2·10⁻⁴, an O(h²) difference. The sorted index equals the Prüfer index, and I(λ) increases on 400-point λ grids.
- **Right mode.** At a census solution of order 3, Y_L ∝ Y_R to 1.3·10⁻⁹.
- **Hellmann–Feynman.** Computed in the left-anchored s and in the dilation for 58,328 eigenvalues, it agrees to 3.2·10⁻⁵ relative. Against finite differences of λ_n (15,257 cases) the difference is at most 1.5·10⁻⁵ (median 2.5·10⁻⁸). On single samples all seven times agree to 6–7 digits.
- **Signs.** sign λ_n = sign(n + 1 − Θ) on all 58,328 eigenvalues.

### 3.2 Survey

Levels: K = 10⁻⁴, 10⁻³, 0.005, 0.01, 0.02, 0.03, 0.037, 0.0384, 0.041, 0.0425, 0.0436, 0.04381156477 (γ = 0.15).

Rays: the radial-phase ray files (f = ½) give the angles and R. Per level, 60 uniform rays plus 4 at about 0.01, 0.03, 0.1 and 0.25 rad from the A_dbl direction.

Samples per ray (49): ρ/R = 0.01, 0.03, 0.06, 0.09; 34 linear in 0.12–0.95; and 11 log-spaced in depth 10^{−1.5} … 10^{−6.5}. All 37,632 shots completed. 36,240 lie outside the dip, with at least 38 per ray (at least 40 except on a few rays at K = 0.005 and 0.01) and 1,392 inside.

Time variables:

| name | τ(s) | ends |
|---|---|---|
| sL | s | left matched, cut moves (Hadamard) |
| sR | s − S | cut matched |
| dil | s/S | both |
| vol | x/x(S), x the volume coordinate | both |
| rt | ½ − arctan(r/2)/π (valid only where r' < 0 on the whole shot) | both |
| pass05, pass20 | ∫w/∫w with w = d²/(d² + d₀²), d the scaled distance to E₊, d₀ = 0.05, 0.2 | both |

Zones: L = {r > 3}, the core C = {|r| ≤ 3}, R = {r < −3}. A zone passes when 𝒱 ≥ −10⁻⁶ max|𝒱| everywhere in it.

### 3.3 Pointwise sign

Share of the samples outside the dip on which 𝒱 ≥ 0 holds, 12 levels pooled. Per-level numbers are in Tables 2–4 of [hf_survey_tables.txt](hf_survey_tables.txt).

| time | core | left end | right end | whole shot |
|---|---|---|---|---|
| sL (Hadamard) | 31.8 % | 48.3 % | 100 % | 23.3 % |
| sR | 12.8 % | 100 % | 19.0 % | 3.6 % |
| dil | **66.8 %** | 99.7 % | 0 % | 0 % |
| vol | 39.3 % | 91.3 % | 8.8 % | 0 % |
| rt (64.3 % of the samples valid) | 2.9 % | 47.6 % | 29.8 % | 0.8 % |
| pass05 | 40.5 % | 95.9 % | 1.8 % | 0 % |
| pass20 | 24.5 % | 88.6 % | 5.2 % | 0 % |

- Combining the dilation's left end and core with the translation's right end gives 12.1 %.
- Core pass rates of dil by ρ/R: 88 % [0.1, 0.3), 93 % [0.3, 0.6), 63 % [0.6, 0.9), 43 % [0.9, 0.99), 42 % [0.99, 0.9999), 41 % [0.9999, 1). Inside the dip: 16.5 %.
- By K, the dil core rate is 47–68 % up to K = 0.0384 and 76–93 % above.
- Negative parts are not small: in the core, min 𝒱/max 𝒱 reaches −0.5 to −1.5 for dil (Table 3).
- Location (Table 9): for K ≤ 0.02 the median most-negative core point of dil sits at r ≈ 0.7–1.7, which is the approach to E₊ (r = 2γ = 1.2–1.4). From K = 0.005 a quarter of these points sit at the core's right edge, r ≈ −3, and for K ≥ 0.041 most of them do.

### 3.4 Boundary terms, Hellmann–Feynman sign, weighted conditions

**Boundary terms** (Table 5):
- δS > 0 on all 36,240 samples (minimum 3.5·10⁻⁴).
- The Hadamard cut coefficient δβ + (V(S) + β²)δS is ≥ 0 on 100 %.
- The dilation coefficient (δβ + βδS/S) is < 0 on 100 %.
- For the other times the sign is mixed.
- In all cases Y_n(S)²/∫Y_n² ≤ 3.0·10⁻⁹ (median 2.7·10⁻¹¹).

**Sign of ∂λ_n** for the two eigenvalues next to zero, outside the dip: negative on 58,103 of 58,328 (99.6 %). The 225 exceptions:
- **143 at K = 10⁻⁴ and 79 at K = 10⁻³**, all with λ_n ≤ −0.15:
  - where: ρ/R = 0.925–0.999, in two sectors of directions;
  - Θ − n − 1 ∈ (0.17, 0.95);
  - this is the place and level of the radial-phase study's small-K reversal of Θ (its §5.1).
- **3 at K = 0.037**, at ρ/R = 0.01 next to c, with λ_1 = +0.47.

None is near a zero of λ_n. So λ_n is not monotone along every ray even outside the dip, but its sign changes are single crossings.

**Weighted conditions, dilation** (Tables 7–8):
- Mass of Y_n² on {𝒱 < 0}: median 3.7·10⁻⁵, 90th percentile 0.16, maximum 0.61.
- ∫𝒱⁻Y_n²/∫𝒱⁺Y_n²: median 1.8·10⁻⁵, 99th percentile 0.69, maximum 1.38. The maximum occurs at the exceptions above.

For sL the negative mass has median 0.14. So "a sign only where φ_n² is non-negligible" fails too, on a minority of samples, and it is n-dependent in any case.

**The all-levels cut phase.** With the shot's own λ = 0 mode as weight, J = ∫δV|_s Y² + Y(S)²[(V(S) + μ²)δS + δβ], with μ = Y'/Y at the cut. J is, up to a positive factor, the radial derivative of the cut phase I at every level. It is positive on only 2.7–4.2 % of the samples. The cut phase decreases on its plateaus, in agreement with radial-phase §2.2 (I "decreases by about 10⁻⁵ on 93–100 % of the rays"). So the Robin/cut formulation gives sign information at the integer levels only. An all-levels statement needs a mid-section phase.

### 3.5 Two-mode test and passage-adapted steps

[hf_psd.py](hf_psd.py): 12 levels × 60 rays × 26 samples (18,072 outside the dip); [hf_psd_tables.txt](hf_psd_tables.txt).

**The two-mode matrix.** M is computed over a λ = 0 basis on the core, and its extreme Rayleigh quotients μ_min ≤ μ_max over all solutions (generalized eigenvalues against the Gram matrix):
- With dilation at both core ends, M is PSD on 17,670 of 18,072 samples (97.8 %), with median μ_min/μ_max between 0.54 (K = 10⁻³) and 0.93 (γ = 0.15).
- With dilation at a and translation at b it is PSD on 84.5–100 % per level; with fixed-s ends, on 91.0–100 %.

The 402 failures of the dilation version:
- **172 next to the dip** (ρ/R ≤ 0.12, Θ − Θ_c ≤ 0.022), at K = 0.01, 0.02, 0.037, 0.041 and 0.0425, on one half-plane of directions.
- **230 deep** (ρ/R ≥ 0.95) at K = 10⁻⁴ and 10⁻³, in a sector of directions (about half of the rays at K = 10⁻⁴, a quarter at 10⁻³). Here μ_min < 0 grows in proportion to μ_max with depth: at K = 10⁻⁴, ray 0, ρ/R = 1 − 3·10⁻⁷, μ_min = −1.3·10⁴ and μ_max = 1.1·10⁵. The small-K approach has a forbidden pocket (V < 0) inside the core, where any stretching contributes negatively.

**End conditions** (n-independent weights; see the hf_psd.py header):
- The left end with the own mode and the dilation is ≥ 0 on 98–100 %.
- The right end with the Robin solution and the translation is ≥ 0 on only 48–72 %. It is small, though: ≤ 5·10⁻³ of the core term, and 2.9·10⁻² at one level.

**Tanh-step passage times.** ξ = δS·(χ((s − s_c)/L) − χ₀)/(χ₁ − χ₀), with χ = ½(1 + tanh), L·γ ∈ {0.5, 1, 2, 4} and s_c within ±3/γ of the closest approach to E₊. Taking the best of these 52 per sample, the core sign holds on 49–94 % of the samples (dilation: 45–94 %). On the deep samples of one ray examined (K = 0.02) the best step lowers min 𝒱/max 𝒱 from −0.33 to −10⁻³ … −10⁻⁵, but does not reach zero.

![comparison](figure_comparison.png)

**Figure.**
- (a), (b): 𝒱 on the core for sL, dil and pass20 (each scaled to its core maximum), with Y_n² and V/10, at K = 0.02 for a mid-ray sample and a deep sample.
- (c): core pass rate against ρ/R.
- (d): K = 10⁻⁴ in the (ρ/R)·e(angle) plane. Grey: the dip. Green: dil core sign holds. Blue: it fails but M is PSD. Red: M is not PSD.

## 4. Why it fails (reading of §3)

1. **Right end.** V ≈ −35/(4d²) with d = S_vR − s ≥ 1/16, where S_vR ≈ S + 1/16 is the position of the virtual right axis. Only a translation there matches the singularity. With the dilation, δV|_s ≈ −V'δS and 𝒱 ≈ (δS/S)(2V − (S − s)V') ≈ −(δS/S)·35/(32d³) < 0 near the cut. That is about −360 at K = 0.02, ρ = R/2, against −267 measured. The weight there is ≤ 3·10⁻⁹, but the sign is wrong.
2. **Approach to E₊.** Along a ray the shots differ in the approach at O(1) (not only in depth). The variational field contains the focus modes (rate −γ/2 ± iω), so δV oscillates at frequency ω. Any time that is nearly a translation there (sL, passage-adapted) inherits these lobes. A dilation adds (δS/S)(2V + sV'), which is positive where V > 0 but large and negative in the forbidden pockets that the small-K approach has inside the core (V dips to about −0.3 at r ≈ 1.9 at K = 10⁻⁴).
3. **Deep regime.** The stretching term 2ξ'ω² of the passage dominates the *integral*. The approach lobes scale with the same δS/S, however, so the pointwise ratio does not improve with depth: on the ray examined (K = 0.02), min/max ≈ −0.33 for dil from ρ/R = 0.99 to 1 − 10⁻⁷.
4. **Near c(K).** The dip is intrinsic: every local quantity takes both signs there (radial-phase §1).

## 5. What could be proved, and cost

- **A pointwise comparison with a natural time: no.** Seven natural times and a family of passage-adapted steps fail on 7–97 % of the core samples outside the dip, and every one of them fails at one of the ends. By the remark of §2.6, a time chosen per sample reduces exactly to the Hellmann–Feynman sign, so no comparison shortcut exists.
- **Hellmann–Feynman at the order sets** (per order). ∂λ_n = −[∫𝒱Y² + Y(S)²·bd]/∫Y² with Y = q^{1/2}v, the shot's own mode. Certifying its sign on enclosures of the order-n set needs a validated shot, the variational field and the mode: the same integrator as the radial-phase §6 estimate (1–2 weeks of development, then 30–600 core-hours in C++). The eigenvalue form adds nothing to the cost.
- **The eigenvalue as a certification target** is a genuine improvement in conditioning. λ_n is smooth, with |λ_n| ≈ 10⁻¹⁰ at census solutions where |I − (n + 1)| reaches 5.5·10⁻³. Validated eigenvalue enclosures (interval Prüfer shooting, Temple or Lehmann–Goerisch bounds) are standard. Locating order sets by λ_n = 0 instead of I = n + 1 would make box tests for the hand-over study's per-order hypothesis H1 better conditioned. That needs the same validated integrator.
- **The two-mode (positive-path) test** is n-independent and holds on 97.8 % of the samples. It fails deep at K ≤ 10⁻³ in two sectors and next to the dip, so it would need patches there. Its certification needs two mode solutions on top of the shot and its variation, which is no cheaper than ∂_rΘ.
- **Still open, cheap and low expected payoff:** times built from the background spiral (e.g. a fixed reference solution's Prüfer angle) to cancel the approach lobes. That would take a few hours of floating-point experiment. §2.6 implies that success would still be a pointwise test of the same difficulty.

**Not covered.**
- K < 10⁻⁴ and γ < 0.15.
- The odd windows (K_n, M_n].
- Depths below 10^{−6.5}.
- Shots with G ≥ 5/4 (the A_dbl sliver at K ≤ 0.005; no sample hit it).
- A_dbl itself beyond four rays per level.
- Nothing is certified. The two-mode sufficiency and the §2.6 remark are sketches.

## 6. Findings about the premise, the notes and earlier reviews

1. **The premise needs the boundary term.** "One sign of δV pointwise in a time that fixes both ends ⇒ single crossing" is incomplete. For such times (ξ(S) = δS with ξ'(S) > 0, e.g. the dilation) the Robin term −Y(S)²(δβ + βξ'(S) − ½ξ''(S)) has the wrong sign, because β < 0. It is tiny (≤ 3·10⁻⁹ of the norm) and can be bounded, but it is not signed. In the Hadamard form (left-anchored s) the boundary term is signed by V(S) + β² > 314 and δS > 0. There, though, δV|_s fails pointwise on 68 % of the cores.
2. **The cut phase I is a poor residual.** At census solutions of order 5, |I − (n + 1)| is as large as 5.5·10⁻³ while λ_5 ≤ 1.5·10⁻¹⁰ (orders 0–4: up to 7·10⁻⁸ … 1.6·10⁻⁴ against ≤ 8·10⁻¹²). Any accuracy statement phrased as |I − (n + 1)| understates the accuracy of census solutions. The census's own residual ("mismatch" ≈ 10⁻¹⁰) is consistent with λ_n.
3. **On radial-phase README §5.1 ("a convention effect").** That is confirmed for Θ: f changes it. In the same sector and depth at K ≤ 10⁻³, however, the convention-free eigenvalue λ_{⌊Θ⌋−1} also increases outward (222 samples, all with λ ≤ −0.15). The region has genuinely non-monotone structure away from the integer levels. This is not an error in that README, but its "convention" wording should not be read as "nothing happens there".
4. **UNIFORM_SHOT §4 checked.** Y = q^{1/2}v and V are as stated; the constant 10/3 at the axis is universal. No error found. The notes contain no Hellmann–Feynman or Hadamard formula (grep). Related prior work: projective.md §3 (both-sign potential variations along order sets) and review/strategy-2026-12-17-beyond-orders §F (positive paths), both used above.

## 7. Files

All files are in this folder. Bulk data (survey pickles, about 0.2 GB) stay in SCRATCH/data.

| file | what |
|---|---|
| [hf_shoot.cpp](hf_shoot.cpp) | rp_shoot.cpp (unchanged) + `shot_dense`, `mode_dense` (λ-mode, I(λ)), `mode_right` (Robin solution) |
| [hf_lib.py](hf_lib.py) | ctypes wrapper, truncated Taylor-series arithmetic, eigenvalues λ_n, eigenfunctions, right mode |
| [hf_core.py](hf_core.py) | the seven time variables, matched variation 𝒱, boundary coefficients, Hellmann–Feynman integrals |
| [hf_survey.py](hf_survey.py), [run_survey.sh](run_survey.sh) | the survey of §3.2–3.4 |
| [hf_psd.py](hf_psd.py), [run_psd.sh](run_psd.sh) | two-mode test, end conditions, tanh steps (§3.5) |
| [hf_checks.py](hf_checks.py) | census, finite-difference matrix, monotonicity of I(λ) |
| [hf_analyze.py](hf_analyze.py), [hf_analyze_psd.py](hf_analyze_psd.py), [hf_figure.py](hf_figure.py) | tables and figure |
| [rp_lib.py](rp_lib.py) | unchanged copy of the radial-phase helper (scaled frame, c(K)); the scripts bind it to libhfshoot.so |
| [hf_survey_tables.txt](hf_survey_tables.txt), [hf_psd_tables.txt](hf_psd_tables.txt), [hf_checks.txt](hf_checks.txt), [figure_comparison.png](figure_comparison.png) | results |

## 8. Reproduce

RAYDIR is the folder of the radial-phase ray files rays_K<K>_c_f0.50.npz (from PROJECT/review/new-lines-2026-12-17/radial-phase/rp_rays.py). CENSUS_PKL is the census pickle (33,912 solutions of orders 0–5; list of dicts with K, n, L = {g, p, …}).

~~~sh
SCRATCH=/path/outside/the/repo; OUT=<this folder>
mkdir -p $SCRATCH/code $SCRATCH/data $SCRATCH/logs
cp $OUT/*.py $OUT/*.sh $OUT/hf_shoot.cpp $SCRATCH/code/
clang++ -O3 -std=c++20 -shared -fPIC $SCRATCH/code/hf_shoot.cpp -o $SCRATCH/libhfshoot.so
sh $SCRATCH/code/run_survey.sh python3 $SCRATCH $RAYDIR 2      # 12 levels, about 10 min with 2 processes
sh $SCRATCH/code/run_psd.sh python3 $SCRATCH $RAYDIR 2         # about 3 min
HF_LIB=$SCRATCH/libhfshoot.so python3 -B $SCRATCH/code/hf_checks.py $CENSUS_PKL $RAYDIR $OUT/hf_checks.txt   # 2 min
python3 -B $SCRATCH/code/hf_analyze.py $SCRATCH/data $OUT/hf_survey_tables.txt
python3 -B $SCRATCH/code/hf_analyze_psd.py $SCRATCH/data $OUT/hf_psd_tables.txt
python3 -B $SCRATCH/code/hf_figure.py $SCRATCH/data $OUT/figure_comparison.png
~~~

Times are wall-clock on a shared 36-core machine (load about 10).
