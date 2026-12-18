# PC-3461 · New lines, 17 December 2026: one analytic treatment of the order tops (local analysis at the constant profile)

The question. Can one Lyapunov–Schmidt reduction at the constant profile describe the order sets near c(K) for all orders at once, uniformly in n, with an explicit validity radius? If so, it could replace the near-peak chart of the depth program's piece 3 ([upper-parts README](../../depth-program-2026-12-17/upper-parts/README.md)) and supply the known events (births at K_n, odd peaks at M_n) for a critical-value argument.

Labels: **CERTIFIED** (interval or validated arithmetic), **WRITTEN ARGUMENT** (a proof written here or cited), **FLOATING POINT** (numerics, including exact rational data that is only compared in floating point). Nothing in this folder is CERTIFIED. The cited results of the notes keep their own labels.

Notation: PROJECT is the PC-3461 folder and SCRATCH a scratch folder. l = n + 3, λ = l(l+1), b = b_n = 10/(3λ − 8), m = m_n = (1 − b)/3, K_n = K_hom(m_n) with K_hom(m) = 8m³(1−m)²(1−2m). The scaled level is τ = b⁻² log(K_*/K), Δτ = τ − τ_n = −log(K/K_n)/b². The sheet coordinates are those of [PHASE_CHART.md](../../../PHASE_CHART.md): F = log(G/m)/b, s = ⟨pF⟩, Z = ⟨ηF⟩, with p = √3 X and η = √(2l+1) P_l(X), and Γ = log(K/K_n)/b² = −Δτ. The tilt t is that of [BIFURCATION.md](../../../BIFURCATION.md); at first order s = √3 t. The axis plane is scaled as in the hand-over study: A = (log g, log p) = A_hom + J X with J = [[0, γ^{3/2}], [γ², −2γ^{3/2}]], so that X = (μ, ν). Y = X − X_c is the scaled offset from c(K), and R̄ is the mean distance from c(K) to the stable curve over uniform scaled angles.

## 1. Verdict

**The local reduction works and is uniform in n. Its reach does not.**

1. **One reduced equation describes every order near its seed.** (§3; WRITTEN ARGUMENT, checked in FLOATING POINT.)
   - Near (c(K_n), K_n) the order-n sheet is the graph K = κ_n(Y) of an analytic function over the scaled axis plane.
   - For any phase with the order sets as integer levels, the gradient and Hessian at the centre are fixed by κ_n:
     - g(K_n) = −Θ_c′(K_n)∇κ_n(0) at every order;
     - H(K_n) = −Θ_c′(K_n)∇²κ_n(0) at even orders.
   - Here Θ_c′ is the K-slope of the explicit Jacobi formula. κ_n is given to second order by closed-form Legendre data: BRANCH_TOPOLOGY (9)–(10) at odd n, the even quadratic form at even n.
   - **Check against the radial phase.** With no integration, these formulas reproduce the radial phase's finite-difference centre data ([rp_centre_f0.50.txt](../radial-phase/rp_centre_f0.50.txt)) at all twelve resonances n = 0, …, 11:
     - odd gradients to 3·10⁻⁶ or better;
     - even Hessian eigenvalues to 5·10⁻⁵, and to 4.5·10⁻⁴ for the small eigenvalue at n = 8, 10, which is the finite-difference floor.
2. **The second-order reduced equation reproduces the known events.** (FLOATING POINT.)
   - Births at K_n.
   - The odd peaks M_n against the certified enclosures of [odd_maxima.csv](../../../odd_maxima.csv). The relative error of the window M_n − K_n is:

     | route | n = 1 | n = 3 | n = 5 | n = 7 | larger n |
     |---|---|---|---|---|---|
     | phase-chart coordinates | 6.7·10⁻³ | 8.7·10⁻⁴ | 2.1·10⁻⁴ | 7.3·10⁻⁵ | about l⁻⁵: 2.1·10⁻⁸ at n = 51 |
     | independent volume-coordinate computation (this folder) | 5.8·10⁻³ | 2.3·10⁻³ | 1.0·10⁻³ | 4.9·10⁻⁴ | |
     | axis-plane model K_n + dip/Θ_c′ with the radial phase's dip | 2.3·10⁻² | 2.6·10⁻³ | 1.7·10⁻³ | about 5·10⁻⁴ | |
   - The large-n limits of all coefficients are explicit (§3.6). Two of them are new here:
     - g(K_n) → (13/(5√3π)) γ^{3/2};
     - H(K_n) → diag(1/(9√(10/3)), 32/(3π²))/γ.
3. **Uniform in n in scaled variables: yes.** (FLOATING POINT, WRITTEN ARGUMENT for the leading constants.)
   - In (s, Z, Δτ), and in (μ, ν) with R̄ → 2.044, every coefficient converges.
   - The order-n ellipses at fixed Δτ have the same size in units of R̄ at n = 2, 4, 10 (§4.3).
   - The proved chart radii of the notes are uniform: R = 1/200 for n ≥ 197 and R = 0.019 for 13 ≤ n ≤ 196.
4. **The validity radius is the obstacle.**
   - **What is proved.** In the notes the analytic charts reach about 0.3–1.2 % of the intrinsic radius: |(s, Z)| < 0.005–0.019 against |Z_c| ≈ 1.6, i.e. Δτ ≤ 4·10⁻⁴–6·10⁻³, or 1–4 % of R̄ in the axis plane. Complete fibres, which need capture, are proved only for Δτ ≤ 10⁻⁵.
   - **What would be enough near the peak.** Piece 3's near-peak window (Δτ ≲ 0.35) needs a radius about 0.15 in Z and 0.27 in s.
   - **The intrinsic radius** (FLOATING POINT, §4.2):
     - along the reflection-fixed line, the nearest singularity is at |Z| ≈ 1.6 for n ≥ 5 (0.78 at n = 1, 1.26 at n = 3);
     - along the Kerr direction, the affine family ends at t = 1.
   - **The bottom of each upper part (depth 10⁻²)** lies at Δτ = 57 (n = 4), 28.7 (n = 12) and 13.5 (n → ∞). In the natural coordinates that is:
     - 53 % (n → ∞) to about 90 % (n = 4) of the intrinsic radius along the reflection-fixed line;
     - t = 0.87 (n = 12) to 0.94 (n = 4) along the Kerr direction, and 0.735 as n → ∞, with the singularity at t = 1 (exact resonance curve, §4.2).
   - **Consequence.** A Kantorovich argument around the constant profile cannot replace the 10¹⁰-tile cover of the upper parts. With a polynomial predictor it can plausibly cover the near-peak window Δτ ≲ 0.35–1 uniformly in n, which is a few per cent of each upper part (§5).
   - **The binding constraint** for "nothing else near the top" is capture (a priori confinement), which the chart does not supply.

## 2. What is already proved near the seeds

All entries are results of the notes (CERTIFIED rational or interval checks plus WRITTEN ARGUMENT, as stated there). They were read, not re-checked.

| result | orders | region / radius | constants | uniform in n? |
|---|---|---|---|---|
| [BIFURCATION.md](../../../BIFURCATION.md) §§1–3 | every admissible resonance | an unspecified neighbourhood of the seed; sheet coordinates (t, ε) | none (implicit function theorem) | no radius |
| [BRANCH_TOPOLOGY.md](../../../BRANCH_TOPOLOGY.md) (9)–(10) | every odd n | first variation | closed form: K_ε = K_hom′(m) d < 0, with d through I₀₀ = ∫P_l³ | exact, all n |
| BRANCH_TOPOLOGY even quadratic; [EVEN_ORDERS.md](../../../EVEN_ORDERS.md) | every even n | the seed is a strict local maximum on the sheet | exact quadratic form for n ≤ 26; uniform polynomial certificates | definiteness all n, no radius |
| [FINITE_EVEN.md](../../../FINITE_EVEN.md) | every even n | global | M_n = K_n | yes |
| [ODD_PEAKS.md](../../../ODD_PEAKS.md) | odd n ≤ 25 | Krawczyk boxes of radius < 10⁻²⁶ at the peak | C_n to 2·10⁻¹⁹; analytic paths seed→peak at n = 1, 3 | per order |
| [PHASE_CHART.md](../../../PHASE_CHART.md) | odd n ≥ 197 | complex ball \|(s,Z)\| < R₀ = 1/200 | \|Γ\| ≤ 70R₀²; D²Γ < −0.95 on \|·\| ≤ r_* = 2.9·10⁻⁵; all profiles with K ≥ K_n captured; 165 < l⁹ log(M_n/K_n) < 225 | **yes**, explicit |
| [THRESHOLD_OVERLAP.md](../../../THRESHOLD_OVERLAP.md) | n ≥ 197, both parities | K ≥ K_n e^{−10⁻⁵b²}; capture radius 0.0022 inside R₀ | disk with one critical point | yes |
| [ODD_EXTEND.md](../../../ODD_EXTEND.md) | 13 ≤ n ≤ 196 | chart R = 0.019; capture ρ_l = 7.5·10⁻⁴ to 5.4·10⁻³; K ≥ K_n e^{−10⁻⁹b²} | 140 < l⁹ log(M_n/K_n) < 200 | yes, explicit |
| [FINITE_WIDE.md](../../../FINITE_WIDE.md), [FINITE_PROGRESS.md](../../../FINITE_PROGRESS.md) | every order | K ≥ K_n e^{−10⁻⁵b²}, i.e. Δτ ≤ 10⁻⁵; per-order disks at n = 1, …, 11 with −35I ≤ D²Γ ≤ −8I | angular and slope tables | **yes**, explicit |
| [HIGH_ORDERS.md](../../../HIGH_ORDERS.md), [PHASE_COORDINATES.md](../../../PHASE_COORDINATES.md), [BOUNDED_DEFICIT.md](../../../BOUNDED_DEFICIT.md) | n → ∞ | k ≥ −c_* l⁻⁴ (existential c_*); every bounded τ (existential) | l⁹ log(M_n/K_n) → 21125/108; Hessian → diag(−25/8, −320/π²) | limits only |

**In short.**
- The tops are already settled near the seed at every order, but only in a window of width Δτ ≤ 10⁻⁵.
- The analytic balls themselves reach Δτ ≈ 4·10⁻⁴ (R₀ = 1/200) and 6·10⁻³ (R = 0.019) along Z. Uniqueness of the critical point and capture are proved only on the smaller captured disks: radius 0.0022 (Δτ ≈ 8·10⁻⁵) and ρ_l ≤ 5.4·10⁻³ (Δτ ≤ 5·10⁻⁴).
- Explicit constants are uniform for n ≥ 13. Below 13 they come per order.
- No result gives a radius in the axis plane or in depth. §§3–4 supply that translation.

## 3. The reduced equation at the constant profile

### 3.1 Setting

At the seed (c(K_n), K_n) the profile is constant: G ≡ m, Q = bA with A = 1 − x² on [−1, 1]. Near it the order-n set is the local sheet S_n of BIFURCATION.md: non-affine order-n profiles together with the resonance curve. S_n is an analytic surface in (A, K), parametrized by the tilt t and an amplitude ε, for example ε = W(−1).

First-order axis data on [−1, 1] follow from P = rG′ + 2G(1 − G) at the axis, with r = Q′(−1). This is gauge-invariant, as are G and K.
- **Tilt.** Per unit u = bt the tangent is g₁ = x and q₁ = x³ − x. Then δG(−1) = −1 and δP(−1) = −(2/3)(1 − b).
- **Odd n** (l even). The transverse tangent is g₁ = d + aP_l (BRANCH_TOPOLOGY (9)), with
  - a = m/P_l‴(−1) = −48m/(λ(λ−2)(λ−6));
  - d = −48m(13λ−8)I₀₀/((λ−2)(3λ−8)N₃);
  - N₃ = ∫A³(P_l‴)² = 2(l+3)!/((2l+1)(l−3)!), and I₀₀ = ∫P_l³ (DLMF 34.3.21).

  The axis data are δG(−1) = d + a and δP(−1) = −abλ + 2(1 − 2m)(d + a). The angular constant moves at first order: K_ε = K_hom′(m)·d < 0 (checked exactly in [tops_seed.py](tops_seed.py)).
- **Even n** (l odd). The tangent plane is g₁ = ux + ηP_l. K is stationary there, and K − K_n = c₂u² + c₁uη + c₀η² + O(3). The c_i are exact rationals: BRANCH_TOPOLOGY's even_quadratic, i.e. projections ∫A³w[D(g₁,q₁)v + D(g₂,q₂)w] of products of Legendre polynomials. The axis data of P_l are δG = −1 and δP = bλ − 2(1 − 2m).
- **Phase coordinates.** At first order G − m = mb(√3 s x + √(2l+1) Z P_l(x)), so u = mb√3 s and η = mb√(2l+1) Z.

### 3.2 The sheet as a graph over the axis plane, and the centre identities (WRITTEN ARGUMENT)

Write Y = J(K)⁻¹(A − c(K)), with c′(K) = (1/m, (1−2m)/(m(1−m)))/K_hom′(m) at m = m₋(K). At the seed:
- Y_t = J⁻¹A_t is tangent to the affine locus;
- Y_ε = J⁻¹(A_ε − c′(K_n)K_ε) at odd n, and J⁻¹A_η at even n.

**(a) Graph.** If Y_t and the transverse tangent are independent, the map (t, ε) ↦ Y is a local analytic diffeomorphism. Then S_n = {K = κ_n(Y)} near (0, K_n), with κ_n analytic and κ_n(0) = K_n.
- Independence holds at n = 0, …, 11: the normal component n̂·Y_ε, or det[Y_u, Y_η], is nonzero (tops_seed.txt; floating-point evaluation of exact data).
- It also holds at every odd n ≤ 201 by the closed forms (tops_asym.txt), and asymptotically by §3.6.
- A proof for all n needs only the leading term n̂·Y_ε ≈ 3|a|γ^{−3/2} with an error bound. This was not written.

**(b) Centre identities.** Let Θ be analytic near (c(K_n), K_n), with Θ = n + 1 on S_n and Θ_c(K) := Θ(c(K), K). Differentiate Θ(c(κ_n(Y)) + J(κ_n(Y))Y, κ_n(Y)) ≡ n + 1 at Y = 0. The derivative of Θ(c(K) + J(K)Y, K) in K at fixed Y = 0 is Θ_c′(K). Hence:

  **g := ∇_YΘ(c(K_n)) = −Θ_c′(K_n) ∇κ_n(0).**

At even n, ∇κ_n(0) = 0 because K is stationary on the sheet. Every term of the second derivative that contains ∇κ_n then vanishes, and

  **H := ∇²_YΘ(c(K_n)) = −Θ_c′(K_n) ∇²κ_n(0).**

So ∇Θ/Θ_c′ at odd seeds and H/Θ_c′ at even seeds are intrinsic: every phase with these integer levels gives the same values. At odd seeds H itself is not intrinsic, since a change of phase f·(Θ − n − 1) adds ∇f⊗g + g⊗∇f. The radial phase Θ satisfies the hypothesis: its integer levels are the order sets (radial README §2.1), and analyticity across the affine locus comes from the divided variables of ODD_PEAKS §1. The same should hold for the half-time phase It, but its centre data were not checked here.

**(c) Explicit formulas.**
- **Odd n.** ∇κ_n ⊥ Y_t, because K_t = 0, so

  g_across(K_n) = −Θ_c′(K_n) K_ε/(n̂·Y_ε).

- **Even n.** With M = [Y_u, Y_η],

  ∇²κ_n = M^{−T} [[2c₂, c₁], [c₁, 2c₀]] M^{−1}.

- **Slope of the Jacobi formula.** Θ_c = (2/π) arg(x + iy), with x = √b W_ξ(0), y = √(10m) W(0), W = ₂F₁(−ν, ν+7; 4; (1+ξ)/2) and ν(ν+7) + 28/3 = 10/(3b). Hence

  Θ_c′ = (2/π)(x y′ − y x′)/(x² + y²),  dν/dK = 10/(b²(2ν+7)K_hom′(m)).

  At odd K_n (W(0) = 0) this is Θ_c′ = (2/π)√(10m/b)·∂_νW(0)/W_ξ(0)·dν/dK.

**(d) Consequences: the known events.**
- **Even n.** For K < K_n the order-n set near c is the ellipse

  ½ Yᵀ(−∇²κ_n)Y = K_n − K + O(|Y|³),

  with semi-axes √(2(K_n − K)/μ_i), where μ_i are the eigenvalues of −∇²κ_n.
- **Odd n.** M_n = max κ_n, attained at the reflection-fixed point s = 0. To second order:
  - on the sheet, M_n ≈ K_n exp(b²Γ_Z²/(4|Γ_ZZ|)) along the reflection-fixed line;
  - in a phase, M_n ≈ K_n + ½gᵀH⁻¹g/Θ_c′. Its convention-dependent part enters only through the non-intrinsic part of H, which (heuristically) is relatively O(l⁻⁴).

### 3.3 Coefficients in closed form, and their sizes

**Odd seeds.**
- K_ε = −48 m (13λ−8) I₀₀ K_hom′(m)/((λ−2)(3λ−8)N₃).
- In Z units, Γ_Z = A₁ = (𝓑/b)·gaunt·(13λ−8)/((λ−2)(3λ−8))·√(2l+1), with gaunt = (2l+1)·C(l, l/2)³/((3l+1)·C(3l, 3l/2)). This is the formula asserted in odd_maximum.py.
- [tops_series.txt](tops_series.txt) confirms it against the exact recursion to all printed digits at 10 orders. [tops_aplane.txt](tops_aplane.txt) recovers the same A₁ from K_ε of tops_seed.py: 0.74531 at n = 1, 0.30395 at n = 3.

**Second order.** The Z² coefficient Γ_ZZ comes from the exact recursion of PHASE_CHART §7 (PROJECT/odd_maximum.py, used unchanged):

| n | 1 | 3 | 5 | 7 | 9 | 11 | 15 | 21 | 31 | 51 | limit |
|---|---|---|---|---|---|---|---|---|---|---|---|
| (2l+1)γ₂ = Γ_ZZ | −16.548 | −16.344 | −16.283 | −16.257 | −16.243 | −16.235 | −16.225 | −16.219 | −16.215 | −16.213 | −160/π² = −16.211 |
| l^{5/2} A₁ | 23.85 | 26.80 | 28.47 | 29.51 | 30.22 | 30.73 | 31.41 | 32.01 | 32.53 | 33.00 | 130√2/(√3π) = 33.79 |

**An independent second-order computation** ([tops_oddquad.py](tops_oddquad.py)): the volume coordinate x, amplitude ε = W(−1), exact sympy rationals, without the phase recursion.
- It gives K_ε, K_εε and the quadratic peak with the window errors of item 2 of §1.
- The two quadratic truncations differ at third order, as expected, since Z and ε differ at second order.

**Even seeds** ([tops_evenlim.txt](tops_evenlim.txt); exact rationals, compared in floating point):

| n | 0 | 2 | 4 | 10 | 20 | 34 | limit |
|---|---|---|---|---|---|---|---|
| c₂/K_n | −24.63 | −15.97 | −14.90 | −14.28 | −14.13 | −14.09 | −225/16 = −14.0625 |
| (2l+1)c₀/K_n | −372.6 | −191.6 | −167.0 | −151.7 | −147.8 | −146.6 | −1440/π² = −145.90 |
| c₁/K_n | 13.2 | 0.61 | 0.15 | 0.017 | 0.0029 | 0.0007 | 0 |

The limit −225/16 agrees with the tilt entry −25/8 of the PHASE_COORDINATES Hessian if its tilt variable is t/b ≈ 3ξ, as its formula ∂(t/b)/∂ξ → 3 at ξ = 0 indicates; its ξ is our t. This identification was not checked further. Independently (WRITTEN ARGUMENT at leading order, Weyl/WKB), along the resonance curve E_n(t)/E_n(0) → (π/L(t))², with L(t) = ∫_{−1}^{1} dx/√((1−x²)(1−tx)). The homogeneous factor and the two spin factors then give the **global large-n Kerr curve**

  Δτ(t) = (15/4)((L/π)⁴ − 1) + (45/4) t² (L/π)⁴ = (225/16) t² + O(t⁴)

([kerr_vertex.py](kerr_vertex.py)). Two consistency checks:
- piece 3's measured tilt half-axis ρ_K = (0.518–0.530)√Δτ matches |ρ| = |log((1−t)/(1+t))| ≈ 2t, i.e. (8/15)√Δτ = 0.533√Δτ;
- its A_h = π/√160 is the Z limit.

### 3.4 Check against the radial phase (FLOATING POINT; [tops_seed.txt](tops_seed.txt))

| n | Θ_c′(K_n) | predicted | rp_centre (finite differences) | rel. diff. |
|---|---|---|---|---|
| 0 | 42.17 | eig H = (0.0394041, 1.07735) | (0.039404, 1.0773) | 3·10⁻⁶, 4·10⁻⁵ |
| 1 | 208.76 | g_across = −0.1080996 | −0.1081000 | 3·10⁻⁶ |
| 2 | 537.30 | (0.131156, 2.77843) | (0.13116, 2.7784) | 3·10⁻⁵, 1·10⁻⁵ |
| 3 | 1420.2 | −0.06775386 | −0.0677539 | 6·10⁻⁷ |
| 4 | 2834.2 | (0.209255, 4.16454) | (0.20925, 4.1645) | 2.5·10⁻⁵, 1·10⁻⁵ |
| 5 | 5667.4 | −0.04648348 | −0.0464835 | 3·10⁻⁷ |
| 6 | 9719.7 | (0.282425, 5.45478) | (0.28241, 5.4548) | 6·10⁻⁵, 4·10⁻⁶ |
| 7 | 16672 | −0.03422976 | −0.0342298 | 1·10⁻⁶ |
| 8 | 25949 | (0.353290, 6.70441) | (0.35345, 6.7044) | 4.5·10⁻⁴, 1·10⁻⁶ |
| 9 | 40387 | −0.02649932 | −0.0264993 | 8·10⁻⁷ |
| 10 | 58772 | (0.422894, 7.93308) | (0.42273, 7.9329) | 3.9·10⁻⁴, 2·10⁻⁵ |
| 11 | 85521 | −0.02127653 | −0.0212766 | 3·10⁻⁶ |

The remaining differences are at the level of the finite-difference step 10⁻⁴ of rp_centre.py. **No variational integration is needed at the resonances.**

### 3.5 The events from the reduced equation (FLOATING POINT)

**Odd peaks** ([tops_series.txt](tops_series.txt), [tops_oddquad.txt](tops_oddquad.txt), [tops_seed.txt](tops_seed.txt)). Columns:
- cert: the certified l⁹ log(M_n/K_n) from odd_maxima.csv;
- Z-quad: second-order truncation in Z;
- ε-quad: second-order truncation in ε;
- A-plane: K_n + dip/Θ_c′, with the radial phase's dip;
- the last three columns are relative errors of the window M_n − K_n.

| n | cert | Z-quad | Z-quad error | ε-quad error | A-plane error |
|---|---|---|---|---|---|
| 1 | 80.819 | 81.358 | 6.7·10⁻³ | 5.8·10⁻³ | −2.3·10⁻² |
| 3 | 102.192 | 102.281 | 8.7·10⁻⁴ | 2.3·10⁻³ | −2.6·10⁻³ |
| 5 | 117.784 | 117.809 | 2.1·10⁻⁴ | 1.0·10⁻³ | −1.7·10⁻³ |
| 7 | 129.161 | 129.171 | 7.3·10⁻⁵ | 4.9·10⁻⁴ | ≈ −5·10⁻⁴ (digits) |
| 9 | 137.724 | 137.728 | 3.1·10⁻⁵ | 2.6·10⁻⁴ | – |
| 11 | 144.369 | 144.371 | 1.5·10⁻⁵ | 1.5·10⁻⁴ | – |
| 21 | 163.141 | 163.141 | 1.1·10⁻⁶ | – | – |
| 51 | 180.179 | – | 2.1·10⁻⁸ | – | – |

The degree-D truncations (D = 22–60) agree with the certified enclosures to 10⁻³⁴ of the window. That is not independent: the certificates use the same recursion.

**Even births.** The ellipse of §3.2(d), tested against the true order sets in §4.3.

**Odd windows.** In scaled level, Δτ_w = log(M_n/K_n)/b²:
- 8.3·10⁻³ (n = 1), 1.4·10⁻³ (3), 3.8·10⁻⁴ (5), 1.3·10⁻⁴ (7), 2.7·10⁻⁵ (11);
- asymptotically (21125·9/10800) l⁻⁵ = 17.6 l⁻⁵.

The peak sits at Z* ≈ A₁/(2|Γ_ZZ|) ≈ 1.04 l^{−5/2}. In the axis plane that is a peak offset of about 1.91 Z* ≈ 0.97 l^{−5/2} R̄ (2.2·10⁻² R̄ at n = 1, 1.2·10⁻³ R̄ at n = 11; [tops_aplane.txt](tops_aplane.txt)).

### 3.6 Large-n limits (WRITTEN ARGUMENT at leading order; FLOATING POINT convergence in [tops_asym.txt](tops_asym.txt), [tops_aplane.txt](tops_aplane.txt), [tops_rbar.txt](tops_rbar.txt))

Leading-order inputs: b ≈ 10/(3l²), γ² ≈ b at K_n (ω̂ = 1 at τ = 15/4), K_hom′(m) ≈ (45/2)K_*b, l²I₀₀ → 4/(√3π) (the 3j asymptotic for an equilateral triangle) and N₃ ≈ l⁵.

| quantity | limit | n = 11 (or last computed) |
|---|---|---|
| Θ_c′(K_n)/(dν/dK) | 1 | 1.0061 (n = 11); 1.0001 (n = 121) |
| dν/dK at K_n | 10/(b²(2l+1)K_hom′(m)) ≈ 0.137 l⁵ | exact formula |
| l² I₀₀ | 4/(√3π) = 0.7351 | 0.7315 (n = 201) |
| g_across(K_n)/γ^{3/2} (odd n) | 13/(5√3π) = 0.4778 | 0.4739 (n = 11); 0.4785 (n = 41) |
| γ·H(K_n) (even n) | diag(1/(9√(10/3)), 32/(3π²)) = diag(0.0609, 1.081) | eigenvalues (0.0574, 1.077) at n = 10 |
| \|Y_s\|, \|Y_Z\| (Jacobian (s,Z) → (μ,ν)) | 5√3/2 = 4.330, √(2√(10/3)) = 1.911 | 4.386, 1.928 |
| order-n ellipse semi-axes at Δτ, scaled | (2.00, 0.4745)·√Δτ | (2.05, 0.473)·√Δτ at n = 10 |
| R̄(K_n) | 2.0442 (limit oval of NEAR_EXTREMAL_LIMIT (1) seen from (−5, 0)) | 2.0471 (n = 11), 2.0432 (n = 31) |
| depth at the seed ε_n(K_n) | e^{−π} = 0.043 | 0.072 (n = 11) |

The last digits at n ≥ 161 in tops_asym.txt are limited by the finite-difference slope of Θ_c in 40-digit mpmath. In the scaled axis plane, the odd gradient vanishes like γ^{3/2} and the Hessian grows like 1/γ. The odd tops therefore become "almost even", and the dip around c shrinks like γ⁴ (dip ≈ 0.105γ⁴, matching rp_centre's 2.6·10⁻⁵ at n = 11).

## 4. The validity radius

### 4.1 Proved radii against the events (WRITTEN ARGUMENT for the translation; FLOATING POINT numbers)

| | \|(s,Z)\| | Δτ reached (≈ 16.2 Z² on the Z-line, 4.69 s² on the tilt line) | axis plane | depth ε_n |
|---|---|---|---|---|
| PHASE_CHART ball (n ≥ 197) | 0.005 | 4.1·10⁻⁴ | 1.1 % of R̄ | unchanged from the seed value to 3 digits |
| ODD_EXTEND ball (13 ≤ n ≤ 196) | 0.019 | 5.9·10⁻³ | 4.1 % of R̄ | same |
| complete fibres, every order (FINITE_WIDE) | (capture) | 10⁻⁵ | 0.3 % of R̄ along μ | same |
| odd peak (Z*) | 1.04 l^{−5/2} (2.3·10⁻² at n = 1, 1.0·10⁻³ at n = 13) | Δτ_w = 17.6 l⁻⁵ | 0.97 l^{−5/2} R̄ | – |
| piece 3's near-peak window (quadratic law to 1 %) | Z ≈ 0.15, s ≈ 0.27 (t ≈ 0.16) | ≈ 0.35 | 0.59 R̄ (μ) × 0.14 R̄ (ν) | ε_n(K_n) × 0.95 |
| bottom of the upper part (depth 10⁻²) | Z ≈ 0.85 (n → ∞) to ≈ 1.4 (n = 4–5); t ≈ 0.735 (∞) to 0.94 (n = 4) | 13.5 (∞), 28.7 (n = 12), 57 (n = 4) | the curve reaches 0.95–1.0 R̄ and the quadratic model fails (§4.3) | 10⁻² |

So:
- the proved balls already contain every odd peak and odd window from n = 13 on, with a radius at least 19 times Z*;
- the even circles they contain extend to Δτ ≈ 6·10⁻³ only;
- to cover piece 3's near-peak window they are 8–30 times too small in Z and 14–54 times too small in s, and the complete-fibre statement is 3·10⁴ times too short in Δτ.

### 4.2 The intrinsic radius (FLOATING POINT; [tops_radius.txt](tops_radius.txt), [kerr_vertex.txt](kerr_vertex.txt))

**Reflection-fixed line (odd n).** Exact Taylor coefficients of Γ(0, Z) to degree 22–60 were analysed by root tests on the even and odd indices and by Padé [M/M] poles.

| n | 1 | 3 | 5 | 7 | 9 | 11 | 15 | 21 | 31 | 51 |
|---|---|---|---|---|---|---|---|---|---|---|
| nearest singularity \|Z_c\| | 0.78–0.82 | 1.26–1.30 | 1.48–1.51 | 1.55 | 1.58 | 1.57 | 1.59 | 1.60 | 1.59–1.62 | 1.57–1.64 |
| Δτ at Z = 0.5 / 0.75 / 1.0 | 5.1 / 19.7 / – | 4.36 / 11.1 / 23.9 | 4.26 / 10.4 / 20.7 | 4.23 / 10.2 / 19.9 | 4.22 / 10.1 / 19.6 | 4.21 / 10.0 / 19.4 | 4.20 / 9.96 / 19.2 | 4.20 / 9.92 / 19.1 | 4.20 / 9.91 / 19.0 | 4.19 / 9.90 / 19.0 |

- For n ≥ 5 there is a singularity at about +Z_c and another at about −Z_c. That explains the erratic ratio tests in tops_series.txt.
- At n = 1, 3 the singularity is a square-root branch point (fitted exponent 1.5), i.e. a fold of the Z-parametrization at Δτ ≈ 20 (n = 1) and ≈ 50 (n = 3).
- For n ≥ 5 its type is not resolved at these degrees. The Padé values beyond 0.75 Z_c (Δτ ≈ 34 at Z = 1.25 and 65 at Z = 1.5) are unconfirmed.
- Δτ(Z) converges in n. It is superquadratic: 16.2Z² at small Z, 19.0 at Z = 1.

**Kerr direction.** On the resonance curve the large-n relation of §3.3 gives the Kerr vertices at

| Δτ | 10⁻⁵ | 5.8·10⁻³ | 1 | 4 | 13.5 | 28.6 | 57 |
|---|---|---|---|---|---|---|---|
| t | 0.0008 | 0.020 | 0.26 | 0.48 | 0.735 | 0.867 | 0.944 |

At finite n the same quantity was computed with the exact resonance curve ([kerr_exact.py](kerr_exact.py), [kerr_exact.txt](kerr_exact.txt)): E_n(t) by Rayleigh–Ritz for H_t (Legendre basis of degree 60; E_n(0) reproduced to 10⁻¹¹), b = 10/(3E_n(t)) and the spin factors. The Kerr vertices of the bottom of each upper part (depth 10⁻², τ from the depth-experiments table) are at

| n | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | ∞ |
|---|---|---|---|---|---|---|---|---|---|---|
| Δτ_bot | 57.0 | 48.8 | 43.3 | 39.2 | 36.2 | 33.7 | 31.7 | 30.1 | 28.7 | 13.5 |
| t (exact E_n) | 0.940 | 0.928 | 0.917 | 0.906 | 0.897 | 0.888 | 0.880 | 0.873 | 0.867 | – |
| t (large-n formula) | 0.944 | 0.930 | 0.919 | 0.908 | 0.898 | 0.889 | 0.881 | 0.874 | 0.867 | 0.735 |

The Liouville length diverges logarithmically as |t| ↑ 1 (BIFURCATION §4; L(t) at large n), where the affine family ends. So K on the resonance curve is not analytic at t = ±1, and no expansion in the tilt can have radius above 1 (WRITTEN ARGUMENT; closer complex singularities at finite n were not examined).

**Reading.**
- The bottom of each upper part sits at 53 % (n → ∞) to about 90 % (n = 4–5) of |Z_c| along the reflection-fixed line, and at t = 0.87–0.94 (n = 12 to 4; 0.735 as n → ∞) along the Kerr direction.
- A Taylor or Kantorovich chart centred at the seed would need degrees of order 10²–10³ and complex-ball bounds within 10 % of the true singularity. I see no way to obtain such bounds from a Kantorovich argument.

### 4.3 How far the second-order equation holds in the axis plane (FLOATING POINT; [tops_rays.txt](tops_rays.txt))

The radial phase's crossings of Θ = n + 1 were located on 24 rays from c(K), at K = K_n e^{−b²Δτ} for even n, and compared with the ellipse of §3.2(d). Entries are median / max of |r/r_pred − 1|.

| Δτ | n = 0 | n = 2 | n = 4 | n = 10 | largest r/R̄ (n = 10) |
|---|---|---|---|---|---|
| 10⁻⁵ | 6.5·10⁻⁵ / 3.1·10⁻⁴ | 8.6·10⁻⁵ / 3.8·10⁻⁴ | 9.1·10⁻⁵ / 4.0·10⁻⁴ | 9.4·10⁻⁵ / 4.2·10⁻⁴ | 0.003 |
| 10⁻³ | 6.4·10⁻⁴ / 3.2·10⁻³ | 8.6·10⁻⁴ / 3.9·10⁻³ | 9.0·10⁻⁴ / 4.1·10⁻³ | 9.4·10⁻⁴ / 4.3·10⁻³ | 0.032 |
| 0.1 | 7.6·10⁻³ / 0.039 | 0.013 / 0.050 | 0.013 / 0.053 | 0.014 / 0.054 | 0.32 |
| 0.35 | 0.018 / 0.082 | 0.034 / 0.11 | 0.035 / 0.11 | 0.036 / 0.12 | 0.61 |
| 1 | 0.038 / 0.15 | 0.086 / 0.21 | 0.090 / 0.22 | 0.091 / 0.22 | 0.99 |
| 4 | 0.073 / 0.27 | 0.23 / 0.43 | 0.25 / 0.45 | 0.25 / 0.45 | 1.66 (prediction; the curve stays inside) |
| 13.5 (n = 4) | | | 0.44 / 0.66 | | |

- The error grows like 0.03√Δτ (median) and 0.13√Δτ (max). That is a cubic term in Y; the sheet's quadratic coordinate change is not included in the second-order model.
- The columns n = 2, 4, 10 are nearly identical: the reduction is uniform in n in the scaled frame.
- The second-order model is a 1 % description up to Δτ ≈ 0.1 (r ≈ 0.3 R̄) and a 10 % description up to Δτ ≈ 1 (r ≈ R̄ along the affine locus). This agrees with piece 3's measurement in its own chart.

### 4.4 Uniformity in n

**Yes**, in both senses.
- The proved radii in (s, Z) are n-independent from n = 13 on (R = 0.019, and 1/200 from n = 197).
- Every coefficient of the reduced equation converges in the scaled variables (§3.6): (s, Z, Δτ), and (μ, ν) with R̄ → 2.044. So do the measured intrinsic radius (|Z_c| → 1.6, t = 1) and the measured accuracy of the second-order model (§4.3).
- Near K_*, in the hand-over frame, c(K) → (−5, 0) and R̄ → 2.044. A radius fixed in (s, Z) is a fixed fraction of R̄ in the axis plane (factor 4.33 along μ and 1.91 along ν per unit of s and Z), and the depth at the seed tends to e^{−π}.

### 4.5 What a Kantorovich argument around the constant profile could reach (heuristic, FLOATING POINT; [tops_nk.txt](tops_nk.txt))

The Taylor coefficients of the profile itself on the reflection-fixed line are modest, in Z units:
- ‖F₁‖₂ = 1 and ‖F₂‖₂ = 0.59 (large n), 0.71 (n = 1);
- the root-test radius of ‖F_r‖ is 1.85–1.9 for n ≥ 11.

So the quadratic term equals the linear one only at Z ≈ 1.7. With sharp (L²-type) constants, a Newton–Kantorovich argument around the constant profile could plausibly close up to Z ≈ 0.3–0.5, one fifth to one third of the intrinsic radius.

The proved R = 0.005–0.019 is limited by norm bookkeeping:
- the |Γ| ≤ 70R² bound;
- sup norms carrying √l;
- the eigenvalue elimination.

It is not limited by the problem. A radius of about 0.3 would cover Δτ ≈ 1.5 along Z and 0.4 along s. That covers piece 3's near-peak window, and is still far from the upper part.

## 5. Plan and cost for a CERTIFIED version; what remains for the bulk

1. **Centre identities at the resonances** (cheap: hours).
   - Make the floating-point steps of tops_seed.py rigorous with Arb:
     - the frame (γ is algebraic in m₊);
     - Θ_c′ through the parameter derivative of ₂F₁ at a terminating index.
   - The sheet data are already exact rationals.
   - For all n, the closed forms of §3.6 need explicit O(1/l) remainders: a few days of analysis. The radial study needs them only as the centre end of its radial statement.
2. **A certified near-peak chart uniform in n** (the realistic target: 1–2 weeks of development).
   - **Predictor.** Replace the expansion around the constant profile by a Newton–Kantorovich (radii-polynomial) argument around a degree-D Taylor polynomial in (s, Z), with D ≈ 12–20.
   - **Bivariate jets.** Exact bivariate jets of the projected iteration already exist (PROJECT/odd_extend_jets.py, used by ODD_EXTEND). The even-parity analogue is the same iteration without the parity restriction.
   - **Inverses.** The linear inverses are the Legendre-diagonal ones of PHASE_CHART §3, corrected by a Neumann series for the polynomial part.
   - **Target.** A complex ball of radius 0.2–0.3 in (s, Z), i.e. Δτ ≈ 0.4–1.5.
   - **Cost per order.** Minutes to an hour of flint arithmetic for n ≤ 196, and a uniform set of rational inequalities for n ≥ 197.
   - **What it removes.** The near-peak part of piece 3. In area of the (s, Z) disk that is Δτ_max/Δτ_upper ≈ 1–10 % of each upper part, about 10⁸–10⁹ of its 10¹⁰ tiles. It is not the bulk.
3. **Capture** (the binding constraint, not addressed by any chart).
   - To say that the order-n set at Δτ ≲ 0.35–1 is only this circle, every competitor must be confined to the chart.
   - The existing confinement (ODD_RIGIDITY, THRESHOLD_OVERLAP, FINITE_WIDE) works for σ ≲ 2·10⁻³, i.e. Δτ ≤ 10⁻⁵.
   - Extending it by four to five orders of magnitude needs new a priori estimates. Otherwise it needs piece 3's exclusion of candidate boxes (§1.3 there: about 2·10⁴ boxes at n = 4; none built for n = 5–11).
4. **The bulk of the upper parts** (Δτ from about 1 to 13.5–57) lies beyond a third of the intrinsic radius.
   - Remaining routes:
     - piece 3's polynomial-predictor tiles (estimated there at 1–300 core-hours per order);
     - or a chain of local charts along the Kerr resonance curve.
   - The tilted affine seeds are explicit and BIFURCATION applies at every admissible t. A t-uniform version of the chart could cover a collar of the Kerr vertices up to t ≈ 0.9. The arc opposite the vertices (around the reflection-fixed points at Z ≈ 0.85–1.4) would still need tiles or a separate chart.
   - None of this is costed here.

## 6. Findings about the notes, the earlier reviews and the brief

1. **"c_* is not known numerically" / "a certified c_* would need the analytic chart radius, which is still open"** (depth-experiments README, Experiment 2; upper-parts README §1.2 caveat and §4 item 4). This is partly stale.
   - Explicit, certified chart radii exist (PHASE_CHART R₀ = 1/200 for n ≥ 197; ODD_EXTEND R = 0.019 for 13 ≤ n ≤ 196).
   - The complete-fibre window K ≥ K_n e^{−10⁻⁵b²} holds at every order (FINITE_PROGRESS, FINITE_WIDE, THRESHOLD_OVERLAP). This is an explicit c_* ≥ 10⁻⁵ b²l⁴ ≈ 1.1·10⁻⁴ at every order.
   - What is missing is a window about 3·10⁴ times longer (piece 3's floating-point proxy c_* ≈ 17–33 at 1 %, or Δτ ≈ 0.35 for the near-peak window). Capture is the limiting part, not the chart radius alone.
2. **The radial README's suggestion** (§4.1 end, §6 item 1) that g(K) and H(K) need first- and second-order variational equations. At the resonances they need none: §3.2 gives them from exact sheet data and the Jacobi slope. The agreement (§3.4) confirms the README's finite-difference values; its convention remark is right. Away from the resonances g and H depend on the phase convention and do need the variational route.
3. **The brief** says "∇Θ(c(K_n)) is about 0.1 at odd n" and "odd windows of relative width ~10⁻⁶ for n ≥ 5". The gradient is 0.108 only at n = 1 and decays like (13/(5√3π))γ^{3/2}, to 0.021 at n = 11. The relative windows are 8.8·10⁻⁷ at n = 5 and then decay like 196 l⁻⁹ (1.3·10⁻⁷ at n = 7, 2.7·10⁻⁸ at n = 9). The radial README's own numbers are correct.
4. **Upper-parts README §1.2.** "ρ_K = (0.518–0.530)√Δτ" is A_ρ·b in up_cstar.py, i.e. ρ itself, not ρ/b. Its limit is 8/15 = 0.533 (§3.3). That is a consistency, not an error, but the chart label "(ρ/b, h)" next to a half-axis quoted in ρ is easy to misread.
5. No error was found in BIFURCATION, BRANCH_TOPOLOGY (9)–(10), PHASE_CHART §7–8 or ODD_EXTEND in the parts used. The closed form of the first coefficient in odd_maximum.py and BRANCH_TOPOLOGY's d agree with each other (§3.3) and with the shooter (§3.4).

## 7. Files and replay

| file | content |
|---|---|
| [tops_seed.py](tops_seed.py), [tops_seed.txt](tops_seed.txt) | exact sheet data at n = 0–11, Θ_c′, predicted g and H against rp_centre; writes SCRATCH/seed.npy |
| [tops_asym.py](tops_asym.py), [tops_asym.txt](tops_asym.txt) | closed forms up to n = 201: Θ_c′/(dν/dK), l²I₀₀, g/γ^{3/2} |
| [tops_evenlim.py](tops_evenlim.py), [tops_evenlim.txt](tops_evenlim.txt) | even quadratic form against its limits, n ≤ 34 |
| [tops_oddquad.py](tops_oddquad.py), [tops_oddquad.txt](tops_oddquad.txt) | independent second-order odd computation in x; quadratic peaks |
| [tops_series.py](tops_series.py), [tops_series.txt](tops_series.txt) | phase-chart coefficients: closed-form check of γ₁, limits, quadratic and degree-D peaks |
| [tops_coefs.py](tops_coefs.py), [coefs_small.json](coefs_small.json), [coefs_large.json](coefs_large.json) | exact coefficients (40 digits) for n = 1–11 and 15–51 |
| [tops_radius.py](tops_radius.py), [tops_radius.txt](tops_radius.txt) | root tests, Padé poles, Δτ along the reflection-fixed line |
| [tops_nk.py](tops_nk.py), [tops_nk.txt](tops_nk.txt) | profile coefficient sizes (needs odd_maximum_norms.py, made by sed; see its docstring) |
| [kerr_vertex.py](kerr_vertex.py), [kerr_vertex.txt](kerr_vertex.txt) | large-n Kerr curve Δτ(t) |
| [kerr_exact.py](kerr_exact.py), [kerr_exact.txt](kerr_exact.txt) | exact resonance curve at n = 4–12: Kerr vertices of the bottom of each upper part |
| [oval.py](oval.py), [oval.txt](oval.txt) | R̄ of the limiting oval |
| [tops_rbar.py](tops_rbar.py), [tops_rbar.txt](tops_rbar.txt) | R̄(K_n) with the radial-phase shooter |
| [tops_aplane.py](tops_aplane.py), [tops_aplane.txt](tops_aplane.txt) | axis-plane sizes and depths of radii, peaks and ellipses |
| [tops_rays.py](tops_rays.py), [tops_rays.txt](tops_rays.txt) | ray test of the second-order ellipse, n = 0, 2, 4, 10 |

**Software.** Python 3.13 with NumPy, SciPy, mpmath, SymPy and python-flint 0.9. Total run time is under 5 minutes on one process.

**Replay.** Copy this folder to SCRATCH/code. Also copy PROJECT/odd_maximum.py, and rp_lib.py and rp_shoot.cpp from ../radial-phase/, into SCRATCH/code.

~~~sh
cd SCRATCH/code
clang++ -O3 -std=c++20 -shared -fPIC rp_shoot.cpp -o SCRATCH/librpshoot.so
export RP_SCRATCH=SCRATCH ODDMAX_DIR=SCRATCH/code
RP=PROJECT/review/new-lines-2026-12-17/radial-phase/rp_centre_f0.50.txt
CSV=PROJECT/odd_maxima.csv
python3 -B tops_seed.py $RP 11 SCRATCH/seed.npy > tops_seed.txt
python3 -B tops_asym.py > tops_asym.txt
python3 -B tops_evenlim.py 0 2 4 6 8 10 14 20 26 34 > tops_evenlim.txt
python3 -B tops_oddquad.py $CSV 1 3 5 7 9 11 > tops_oddquad.txt
python3 -B tops_series.py $CSV 1:60 3:44 5:40 7:36 9:32 11:30 15:28 21:26 31:24 51:22 > tops_series.txt
python3 -B tops_coefs.py coefs_small.json 1:60 3:44 5:40 7:36 9:32 11:30
python3 -B tops_coefs.py coefs_large.json 15:36 21:32 31:28 51:24
python3 -B tops_radius.py coefs_small.json coefs_large.json > tops_radius.txt
sed -e "s/        yield k\[r\] \/ b/        yield k[r] \/ b, mean(F[r] * F[r]), mean(U[r] * U[r]), mean(W[r] * W[r] * A**3) \/ mean(J * J * A**3)/" odd_maximum.py > odd_maximum_norms.py
python3 -B tops_nk.py 1:30 3:26 5:24 7:22 11:20 21:18 51:16 > tops_nk.txt
python3 -B kerr_vertex.py > kerr_vertex.txt; python3 -B kerr_exact.py > kerr_exact.txt; python3 -B oval.py > oval.txt
python3 -B tops_rbar.py 48 0 1 2 3 4 5 6 7 8 9 10 11 15 21 31 > tops_rbar.txt
python3 -B tops_aplane.py SCRATCH/seed.npy tops_rbar.txt $CSV > tops_aplane.txt
for n in 0 2 10; do python3 -B tops_rays.py SCRATCH/seed.npy 24 $n 1e-5 1e-4 1e-3 1e-2 0.1 0.35 1 2 4; done > tops_rays.txt
python3 -B tops_rays.py SCRATCH/seed.npy 24 4 1e-5 1e-4 1e-3 1e-2 0.1 0.35 1 2 4 13.5 >> tops_rays.txt
~~~

The saved tops_rays.txt concatenates the runs n = 0, 2, 4 (to Δτ = 1), 4 (Δτ = 2, 4, 13.5) and 10.
