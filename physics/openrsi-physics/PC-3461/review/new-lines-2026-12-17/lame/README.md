# PC-3461 · New line: the Lamé structure of the K → K_* limit

17 December 2026. Reviewer's question: the limit oscillator of [BOUNDED_DEFICIT.md](../../../BOUNDED_DEFICIT.md) §3 is a Weierstrass ℘-function, and its Jacobi equation is a Lamé equation with n = 3. Does this finite-gap structure make the estimates (E2)–(E5) of the [limit README](../../depth-program-2026-12-17/limit/README.md) (Theorem F) explicit? Does it affect (E1), the finite orders, or the conditional n₁?

**Labels.**
- **CERTIFIED**: python-flint arb interval arithmetic, outward rounding.
- **WRITTEN ARGUMENT**: a proof written here. Polynomial identities in these proofs were checked by exact computer algebra (sympy, `lame_symbolic.py`).
- **FLOATING POINT**: mpmath at 20–30 digits, or scipy DOP853 at rtol 10⁻¹².

Notation is that of BOUNDED_DEFICIT §3:
- q'' = (q² − 1)/2, q(0) = d₀, q'(0) = 0, −1 < d₀ < 1;
- z'' = qz, with z = z₀(Y + t q'), Y = ∂q/∂d₀ and t = tan φ;
- H(d₀, t) = s(t) + s(−t) = πω, ω = (4τ/15)^{1/4}.

The notes never mention Lamé, Hermite–Halphen, finite-gap theory or Weierstrass ℘. A grep over PROJECT (excluding PROJECT/official) finds only "Weierstrass preparation" and "Hermite interpolation", which are unrelated. The only elliptic object in the notes is T_ζ through K(2ζ/(1+ζ)).

## 1. Verdict

1. **The reviewer's observation is correct, with one correction.** q = 12℘(r + ω₁ + ω₃; g₂ = 1/12, g₃ = d₀(d₀² − 3)/432), and z'' = qz is the n = 3 Lamé equation at B = 0. The shift is by the *middle* half-period ω₁ + ω₃, where ℘ = e₂ = d₀/12. A shift by ω₃ alone starts the same real orbit at its minimum q₋. (WRITTEN ARGUMENT, exact algebra.)
2. **Everything on the limit side has a closed form**:
   - q, q', ∫q and Y = ∂q/∂d₀ are Jacobi or Weierstrass expressions;
   - the travel time is R₀ = 2K(m)(1 − m + m²)^{1/4};
   - the phase condition is the inversion of an explicit monotone function;
   - at the Kerr vertex, m = 2ζ/(1+ζ), ρ_K = log(1 − m), d_max = (2m−1)/√(1−m+m²) and τ = (15/4)(2K/π)⁴(1 − m + m²).

   These forms reproduce the point constants of the limit study's grid table (d_min, d_max, h₀, ρ_K, dτ/de at 19 levels) without any ODE integration. The reproduction is CERTIFIED in arb (13 s; the ODE route took 15 min, though it also computed margins at 75–190 points per level) and was also checked in floating point at 30 digits.
3. **The Jacobi operator sits exactly on a band edge.** B = 0 is the lower edge E₃ of the second of the three gaps of −∂² + q. The band-edge eigenfunction is q' = 12℘' (translation), and the monodromy is a Jordan block with off-diagonal entry −2R₀'(d₀). (WRITTEN ARGUMENT; FLOATING POINT check.)
   - The spectral curve is w² = P₇(B), given explicitly in §3.
   - The Hermite–Halphen solutions, the Floquet discriminant and the resolvent diagonal are explicit, and all were checked against the ODE.
4. **(E3), the inverse of the limit operator, is the estimate this structure helps** (WRITTEN ARGUMENT, sketch). Linearized in r, the limit system is triangular, and both diagonal blocks are this Lamé operator. Its inverse is therefore explicit: Volterra integrals with the Cauchy kernel [Y(r)q'(s) − Y(s)q'(r)]/a₀, plus a finite bordered system whose nondegeneracy is the already certified |∇H| > 0 and dτ/de > 0.
   - **(E2), (E4), (E5)** are helped only on their limit side. Their rates are set by finite-l Legendre and fast-mode terms, which are not Lamé objects.
   - **(E1) is not affected.**
5. **The finite-l operators have no usable finite-gap structure, and the conditional n₁ estimates are unchanged.** One side finding bears on the rate problem R8: the inserted limit profile has Legendre coefficients decaying like i^{−5/2}, not the i^{−3/2} used in (10) (§4).

## 2. The elliptic dictionary

All formulas below are a WRITTEN ARGUMENT. The polynomial identities were checked exactly (`lame_symbolic.py`, S1–S3), and every formula was checked numerically (`lame_dictionary.py`, `lame_floquet.py`).

**℘ form.**
- 12℘'' = 72℘² − 6g₂ and (q² − 1)/2 = 72℘² − 1/2, so q = 12℘ solves the oscillator if and only if g₂ = 1/12.
- The first integral (21), (q')² = q³/3 − q + d₀ − d₀³/3, forces g₃ = d₀(d₀² − 3)/432. The discriminant is g₂³ − 27g₃² = (1 − d₀²)²(4 − d₀²)/6912 > 0.
- The roots are 12(e₁, e₂, e₃) = (q₊, d₀, q₋), with q± = (−d₀ ± √(12 − 3d₀²))/2.

**Jacobi form.** Put m = k², N = √(1 − m + m²), λ = 1/(2√N) and x = λr.

| quantity | closed form |
|---|---|
| d₀ ↔ m | d₀ = (2m − 1)/N;  m = 1/2 + 3d₀/(2√(12 − 3d₀²)) |
| q(r) | (3m cd²(x) − 1 − m)/N = 12℘(r + ω₁ + ω₃) |
| q'(r) | −(6m(1−m)λ/N)·sn x cn x/dn³x = 12℘'(r + ω₁ + ω₃) |
| periods | ω₁ = R₀ = 2K(m)N^{1/2} (travel time top → bottom), ω₃ = 2iK'(m)N^{1/2} |
| time to q = −1 | cd²(λs_m) = (1 + m − N)/(3m) |
| J(r) = ∫₀^r q | [(2−m)x − 3ℰ(x) + 3m sn x cd x]/(λN) = −12[ζ(r+ω₂) − ζ(ω₂)], with ℰ(x) = E(am x\|m) |
| mean of q | q̄ = (2 − m − 3E/K)/N |
| Y = ∂q/∂d₀ | [q'(J + c₃r/2) − 2q² + c₃q + 4]/N_d, with c₃ = d₀(d₀² − 3) and N_d = (1−d₀²)(4−d₀²) |
| ∫₀^s Y | [q(s)(J(s) + c₃s/2) + c₃J(s)/2 − 6q'(s) + s]/N_d, using ∫q² = 2q' + r |
| Wronskian | W(Y, q') = −a₀ = (d₀² − 1)/2 |
| monodromy | Y(r + 2R₀) = Y(r) − 2R₀'(d₀)q'(r), with R₀'(d₀) = −R₀(q̄ + c₃/2)/N_d |

Up to normalization, Y is Halphen's second solution at B = 0: y₂ = ℘'(ζ − (3g₃/2g₂)u) + 2℘² − (3g₃/g₂)℘ − g₂/3. In ℘ terms, Y = −(144/N_d)[℘'(u)(ζ(u) − ζ(ω₂) − 18g₃(u − ω₂)) + 2℘² − 36g₃℘ − 1/36], with u = r + ω₂.

**The phase condition.** On (0, R₀), F₀ = Y/(−q') = −(J + c₃r/2)/N_d + (2q² − c₃q − 4)/(q'N_d). This is explicit and strictly decreasing from +∞ to −∞. Then:
- s(t) = F₀⁻¹(t), H = s(t) + s(−t), and ∂s/∂t = −q'(s)²/a₀;
- the symmetric point (d_min) solves q'(s)(J(s) + c₃s/2) = 2q(s)² − c₃q(s) − 4 with s = πω/2;
- h² = πω⁵(1 − d₀²)/(8∫(Y + tq')), and ρ = log|z'(s₊)/z'(−s₋)| with Y' = [q''(J + c₃r/2) + q'(3c₃/2 − 3q)]/N_d.

**Kerr vertex (t → ±∞).** The vertex condition is R₀(d_max) = πω. With m the vertex parameter, the elliptic data match the Kerr data of eq. (25):
- m = 2ζ/(1+ζ), so ζ = m/(2−m);
- d_max = (2m−1)/N = (3ζ−1)/√(1+3ζ²), q₋ = −(1+3ζ)/√(1+3ζ²), q₊ = 2/√(1+3ζ²);
- T_ζ = 2K/√(1+ζ), D₁ = 2K²(2−m)/π², e = E₁ = 2K²m/π²;
- τ = (15/4)(2K/π)⁴(1 − m + m²) = (15/4)D₁²(1+3ζ²);
- ρ_K = log(1 − m) = 2 log k'.

On the vertex, q = (−D₁ + 3E₁x)/ω² is affine in x. The three Kerr factors 1 − x, 1 + x and D₁ − E₁x are proportional to e₂ − ℘, ℘ − e₃ and e₁ − ℘. Kerr's B = (1−x²)(D₁ − E₁x) is therefore a constant times ℘'², the square of the band-edge eigenfunction.

**Checks.**
- **FLOATING POINT** (`lame_dictionary.txt`, Part A, eight values of d₀ ∈ [−0.95, 0.94]):
  - closed forms against the ODE: q, q', J agree to 3·10⁻¹³; Y, Y', ∫Y agree to 10⁻¹¹ (the ODE error);
  - R₀ three ways (closed form, ODE turning time, BOUNDED_DEFICIT's integral after (24)): agreement to 10⁻¹³ and 10⁻¹⁵;
  - s_m against BOUNDED_DEFICIT's integral: 2·10⁻¹⁷;
  - the monodromy relation: 10⁻²⁸; the R₀' formula against finite differences: 10⁻¹⁸.
- **FLOATING POINT** (Part B, all 19 levels at 30 digits): d_max, ρ_K, dτ/de, d_min and dH/dd₀ at the symmetric point lie inside the certified enclosures of `limit_cert_table.txt`. The identity (3ζ−1)/√(1+3ζ²) = d_max holds to 10⁻³⁰.
- **CERTIFIED** (`lame_arb.py`, arb at 128 bits, closed forms only, no ODE):
  - at all 19 levels: d_min and d_max are bracketed to 2·10⁻¹²; h₀ is enclosed to ≤ 7·10⁻¹⁰ (4·10⁻⁹ at τ = 4, 3.5·10⁻⁸ at τ = 3.8); ρ_K to ≤ 7·10⁻¹¹; dτ/de to ≤ 5·10⁻⁷. The limit table has dτ/de only to ±0.03–0.7.
  - The logic uses BOUNDED_DEFICIT (22) and (24), both WRITTEN ARGUMENTs in the notes. F₀ decreasing gives Y > 0 ⇔ r < s₀ on (0, R₀). H(·, 0) and R₀ are increasing. At d_min, s₀ = πω/2 exactly.
  - Each of d_min, d_max, ρ_K and dτ/de overlaps the table's ball at every level.

## 3. Lamé n = 3: spectral curve, Floquet theory, Green's functions

Write z'' = (12℘(u) + B)z with u = r + ω₂, and E = −B for the operator −∂² + q.

**Squared eigenfunctions and spectral polynomial** (WRITTEN ARGUMENT, exact algebra, `lame_symbolic.py` S4–S5).
- The product of two solutions is F(℘; B) = ℘³ − (B/5)℘² + (2B²/75 − g₂/4)℘ − B³/225 + g₂B/15 − g₃/4.
- P₇(B) = F'² − 2FF'' + 4(12℘ + B)F² does not depend on u. At g₂ = 1/12:

  P₇ = B(16B² − 8d₀B + 5d₀² − 20)(256B⁴ + 128d₀B³ − 16(d₀² + 22)B² + 40d₀(d₀² − 7)B + 25(1 − d₀²)²)/51840000.

- In the Jacobi eigenvalue h = 4(1+m) − 4NB, the roots are the classical n = 3 values: h = 4(1+m) (sn cn dn), 2 + 5m ± 2√(1 − m + 4m²), 5 + 2m ± 2√(4 − m + m²) and 5(1+m) ± 2√(4 − 7m + 4m²).

**Band structure** (FLOATING POINT, `lame_floquet.txt`, d₀ = −0.5, 0.3, 0.7).
- Spectrum: [E₀,E₁] ∪ [E₂,E₃] ∪ [E₄,E₅] ∪ [E₆,∞), with |Δ| = 2 at the seven predicted edges to 10⁻⁹. A 3000-point scan up to E₆ + 25 finds |Δ| > 2 nowhere else: every further gap is closed.
- **E₃ = 0**, with eigenfunction q'. The gap above it ends at E₄ = (2√(1 − m + 4m²) − 2 + m)/(4N). Its width is 0.085, 0.41 and 0.60 at d₀ = −0.5, 0.3 and 0.7.
- dΔ/dE(0) = (16/5)(4 − d₀²)R₀'(d₀)²; this agrees with the ODE to 10⁻⁹. It follows from ∫₀^{2R₀}q'² = (4/5)R₀'N_d.
- **WRITTEN ARGUMENT (new, short; it relies on the classical theorem of Ince that at a Lamé-polynomial eigenvalue the second solution is not periodic).** At E = 0 the monodromy is [[1, 0], [−2R₀', 1]]. If R₀' = 0, both solutions would be periodic: a coexistence at the Lamé-polynomial eigenvalue of ℘', which Ince's theorem excludes. Hence R₀' ≠ 0 on (−1, 1), which gives the monotonicity of R₀ in (24) once the sign is fixed at one point. Consistently, the gap above E₃ is open: 4(1 − m + 4m²) − (2 − m)² = 15m² > 0, so E₄ > E₃ for 0 < m < 1.

**Hermite–Halphen solutions** (FLOATING POINT check).
- ψ(u) = ∏_{j=1}^{3} σ(u − b_j)/σ(u)³ · exp(u Σ_j ζ(b_j)), where ℘(b_j) are the three roots of F(·; B). This gives B = 5Σ℘(b_j).
- One sign class of b_j = ±a_j, up to global sign, gives the two Floquet solutions.
- Floquet multiplier: μ(B) = exp(2Σ_j(ω₁ζ(b_j) − η₁b_j)), with discriminant Δ = μ + 1/μ.
- Check, at 15 values of E (bands, gaps, below the spectrum): propagating (ψ, ψ') with the ODE agrees with the closed form to ≤ 8·10⁻¹⁰ relative, and the multipliers agree with the monodromy eigenvalues to ODE accuracy (≤ 4·10⁻¹⁰ relative). The other sign classes fail (relative error ≥ 0.14).

**Green's functions.**

| kernel | formula | check |
|---|---|---|
| G1 Cauchy (initial-value) kernel of L₀ = ∂² − q at B = 0 | G_c(r,s) = [Y(r)q'(s) − Y(s)q'(r)]/a₀ | against the ODE to 7·10⁻¹¹ |
| Resolvent on the line, E in a gap | G(r,r';E) = ψ₋(r_<)ψ₊(r_>)/W; diagonal (Gelfand–Dikii) G(r,r;E) = ±F(℘(r+ω₂); −E)/√P₇(−E), sign −, +, −, + below E₀ and in gaps 1–3 | ratio to the ODE kernel ±1 to 10⁻⁹ (10⁻⁶ at the worst point, where the decaying solution is tiny) |
| G5 reduced Dirichlet kernel on the nodal interval I = [−s₋, s₊] | see below | below |

The nodal interval is the relevant one: there B = z² vanishes at the horizon ends. The Dirichlet problem is singular there, because 0 is the lowest Dirichlet eigenvalue, with eigenfunction z. The reduced kernel (WRITTEN ARGUMENT) is

G̃(r,s) = −(1/(a₀z₀)){𝟙[r>s](z(s)q'(r) − z(r)q'(s)) − ẑ(s)(q'(r)Z₁(r) − z(r)Q₁(r))} + c(s)z(r),

with ẑ = z/‖z‖, Z₁ = ∫_{−s₋}^r zẑ, Q₁ = ∫_{−s₋}^r q'ẑ, and c(s) fixed by orthogonality to z. Here v = −q'/(a₀z₀) is the solution with W(z, v) = 1.

FLOATING POINT check, τ = 4.5, 10, 30:
- the L²-norm equals 1/E₁(I), where E₁(I) is the second Dirichlet eigenvalue, to 6·10⁻⁶;
- the kernel is symmetric to 4·10⁻¹⁴;
- the kernel inverts L₀ on z^⊥.

**Size of these constants on the circle** (FLOATING POINT, `lame_green.txt` G2: 35 points, τ ∈ {4, 4.5, 6, 10, 20, 30, 50}, five points per level from d_min to near d_max):
- sup_{I×I}|G_c| grows from 1.02 (τ = 4) to 19.4 (τ = 50, near the vertex);
- sup_I|Y| ≤ 10.9;
- E₁(I) falls from 2.91 (τ = 4) to 0.52 (τ = 50), so ‖G̃‖ ≤ 1.94;
- the closed-form |∇_{(d₀,φ)}H| at these points ranges 1.1–21.6.

Near the seed, the variation of H along the circle is H(d₀,0) − R₀(d₀) ≈ 2m. The gap above E = 0 closes faster, E₄ ≈ (15/16)m². So the polar degeneration of the chart at τ → 15/4 is not a gap effect.

## 4. Which estimates involve the limit operator

The linearization of the limit system in r is δq'' = qδq + f₁ and δz'' = qδz + zδq + f₂, with moving Dirichlet ends, H = πω and ∫z = 2ω (WRITTEN ARGUMENT, sketch). It is triangular, and both diagonal blocks are L₀ (Lamé, B = 0). The solution is:
- δq = δd₀·Y + 𝒱f₁;
- δz = αY + βq' + 𝒱(zδq + f₂), where 𝒱 is the Volterra operator with kernel G_c;
- the end and normalization conditions form a bordered system (5×5 with the slice ℓ). Its determinant is the nondegeneracy that is already certified: |∇H| > 0 on bands, and dτ/de > 0 at the vertices.

| estimate | involves the limit (Lamé) operator? | what becomes explicit | what does not |
|---|---|---|---|
| (E3) limit inverse β | yes, entirely | kernels in closed form (Y, q', J, z); the finite core in closed form, CERTIFIED at the grid levels by `lame_arb.py`; sizes in §3 | the conversion between the variables of (12) (p, W, μ±, h, ξ, in the y-coordinate) and the r-form: y = −cos θ, r = ωθ − s₋, j = z/sin θ, U = (5/2)(ω²q + 1), and the 𝒦 and U kernels. These are elementary but not done; the normalized margin m(τ) was not recomputed |
| (E2) residual ε at x̄ ∈ C_∞ | partly: x̄ is the explicit profile | endpoint expansions: M = √j·U has M = M(∓1) + M₁√(1 ± y) + …, with M₁ = √2·√j(0)·(5/2)ω³q'(−s₋), j(0) = ωz'(−s₋) (mirror at +1). Normalized Legendre coefficients are asymptotically exact to 10⁻⁵ at degree 400, decaying like i^{−2.494} (theory −5/2) (FLOATING POINT, G4). This beats the i^{−3/2} of PHASE_COORDINATES (6) used in (10), and would make the slow-part middle-degree residual O(l^{−3/2}) instead of O(l^{−1/2}) (estimate, not a proof) | the fast-mode terms N/b, bG₁² and V_d·v of (8), whose content near degree l is a Legendre-product (3j) question. With ‖ℛ_ξ‖_{L²→Z_l} ≲ l they alone still give l^{−1/2} |
| (E4) ‖(K_l − K_∞)K_l‖ | only K_∞ | the image of K_∞ (smooth, explicit expansions) | K_l − K_∞: Legendre multipliers and the arcsine weak limit (16) |
| (E5) Lipschitz | the limit second derivatives only (∂²q/∂d₀² solves L₀Z = Y², explicit through G_c) | | the finite-l complex radius (j_* > 0, U-iteration), as in R5 |
| (E1) capture | no | | everything. Capture concerns all order-n solutions, including those far from the circle; the integrability of the limit gives no a-priori bound for the finite system. Still needed (README R1): explicit forms of BOUNDED_DEFICIT (2), (3), (7) and a quantitative "missing points" argument. |

## 5. Finite l

**No usable finite-gap structure** (WRITTEN ARGUMENT, qualitative).
- **Fast operator.** Conjugated by √(sin θ), the Legendre operator is −∂_θ² − 1/4 − 1/(4 sin²θ). This is a Pöschl–Teller (trigonometric Treibich–Verdier) potential with coupling m(m+1) = −1/4, i.e. m = −1/2. The finite-gap cases need integer m, so this one is exactly solvable (hypergeometric) but not of finite-gap type; the slow V_d makes it generic.
- **Slow system at finite l.** It carries O(b) terms: Φ_b, b(U')², 3bU'F', and the non-averaged fast part. These break the first integral C of (20), which is what makes the limit integrable.
- **Exact affine family at finite l.** Its linearizations are Heun-type, with singular points ±1, 1/ζ and ∞. Their exponents vary continuously with l and b, so they are not of Treibich–Verdier finite-gap type.
- **Perturbation of a finite-gap operator.** The only usable remnant is that the finite-l Jacobi operator is Lamé plus O(b). The edge E₃ = 0 is simple, and the gap above it is open (width E₄ > 0, explicit), so the edge and its Jordan structure persist under small perturbations, with first-order shifts given by explicit integrals against q'². This gives qualitative reassurance, not a quantitative tool for (E1), (E2) or (E4).

**Conditional n₁: unchanged.**
- V6 of the limit README uses measured distances, so it is untouched.
- The Z_l scenario (residual C_Y l^{−1/2} log l, n₁ ≈ 72 to 4.6·10⁴ at tolerance 0.5; reproduced here) is set by the finite-l residual rate, which Lamé does not touch.
- For orientation only: if the *whole* residual had the rate C_Y l^{−3/2} log l, n₁ would be about 0–33 at tolerance 0.5 and 5–126 at tolerance 0.1, for C_Y = 1–30. Section 4 supports this rate for the slow part only.

## 6. Errors and imprecisions found

1. **The reviewer's shift** must be by ω₁ + ω₃, not ω₃, for q(0) = d₀. This is cosmetic.
2. **The h₀ column of `limit_cert_table.txt` is not h(d_min, 0).** `limit_cert.py` evaluates the symmetric-point data at d₀ = d_min,float + 10⁻¹⁰ with ω = H/π there.
   - The offset is 1–1.5·10⁻¹⁰, outside the printed radius. The certified h₀ of `lame_arb.py` is disjoint from the table's ball at τ = 8, 17.5, 20, 30 and 40.
   - The FLOATING POINT value at the offset point lies inside the printed ball at every level, within a 10⁻¹¹ slack for the printed rounding of d_min. This confirms the diagnosis.
   - It is immaterial for every conclusion. The dH/dd₀ column has the same offset but lies within its radius.
3. **No error found in BOUNDED_DEFICIT §3.** Checked: (21), q₋, s_m, the R₀ integral, the Wronskian a₀, (24) (H(d₀,0) > R₀, both increasing, in floating point) and (25).
4. **PHASE_COORDINATES (6)** (C i^{−3/2}) is valid but not sharp for the limit profile (i^{−5/2}). This is a looseness, not an error. It does not by itself decide R8.

## 7. Not covered, and the cost of the next step

**Not covered.**
- No estimate (E1)–(E5) is proved here.
- The bordered inverse of §4 is a sketch; its operator norm in the variables of (12) is not computed.
- Normalized margins and band certificates were not redone in closed form.
- The near-degree-l content of the fast terms was not analysed.
- The finite-l statements of §5 are qualitative.

**Next steps.**
- **Closed-form certification of the limit side.** Use arb ℘, ζ and K, plus the monotone inversion of F₀, to replace `arb_flow.py`. This would make the V2 bands cheaper and might close [3.8, 4] and [50, 64]. The steep ∂s₊/∂φ at τ ≥ 50 is intrinsic (∂s/∂t = −q'(s)²/a₀). About 1–2 days.
- **Explicit β for (E3)** from §4 with certified kernel bounds: about 3–5 days.
- **(E2) slow part at rate l^{−3/2}** with certified endpoint expansions: about 1 week. Without a matching bound on the fast-mode terms near degree l (1–2 weeks, not helped by Lamé), the n₁ scenario does not move.
- **(E1)**: unchanged, weeks.

## 8. Files and reproduce

| file | content | runtime (1 core) |
|---|---|---|
| `lame_core.py` | closed forms (mpmath): orbit, J, Y, F₀, s(t), H, area, vertex | — |
| `lame_symbolic.py`, `lame_symbolic.txt` | exact identities S1–S5 | 1 s |
| `lame_dictionary.py`, `lame_dictionary.txt` | closed forms vs ODE; grid constants vs the certified table | 45 s |
| `lame_arb.py`, `lame_arb.txt` | CERTIFIED grid constants from closed forms | 15 s |
| `lame_floquet.py`, `lame_floquet.txt` | band edges, finite-gap scan, Hermite–Halphen, multipliers, Gelfand–Dikii | 35 s |
| `lame_green.py`, `lame_green.txt`, `lame_green_g5.txt` | Cauchy kernel, constants on the circle, seed scaling, Legendre decay; reduced Dirichlet kernel (argument `G5`) | 2.5 min + 15 s |

Run from this folder with Python 3.13, mpmath, numpy, scipy, sympy and python-flint 0.9:

~~~sh
python -B lame_symbolic.py
python -B lame_dictionary.py        # reads ../../depth-program-2026-12-17/limit/limit_cert_table.txt
python -B lame_arb.py
python -B lame_floquet.py
python -B lame_green.py && python -B lame_green.py G5
~~~
