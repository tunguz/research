# PC-3461 · Depth program, piece 2: convergence to the scaled limit for orders n ≥ n₁

17 December 2026. This folder answers piece 2 of the depth program.

**Target statement.** For every order n ≥ n₁ and every scaled level τ = b⁻² log(K_*/K) in [15/4 + δ₂, T₂(n)], the order-n solutions in the scaled window are one circle per level. That circle is isotopic to the limiting circle of [BOUNDED_DEFICIT.md](../../../BOUNDED_DEFICIT.md) §3, carries its two Kerr vertices, and nothing else lies in the window.

**Notation.** As in that note: l = n + 3, b = 10/(3l(l+1) − 8), ω̂ = (4τ/15)^{1/4}, and the limit is eqs. (17)–(25).
- The limiting circle at level τ is the curve H(d₀, φ) = πω̂ in the chart (d₀, φ) of eq. (22).
- There z = cos φ·Y + sin φ·q′, so t = tan φ.
- H = s₊ + s₋, the sum of the first zeros of z on the two sides of the centre.
- One sign family is the arc φ ∈ [−π/2, π/2]. The Kerr vertices are φ = ±π/2.
- H is even in φ, so 0 ≤ φ ≤ π/2 is a quarter of the circle.

**Labels.**
- **CERTIFIED**: interval arithmetic (python-flint arb) with outward rounding and validated Taylor remainders.
- **WRITTEN ARGUMENT**: a proof with explicit constants.
- **FLOATING POINT**: unenclosed double precision.

## 1. Verdict

**I did not obtain a proof with a moderate explicit n₁.** The statement is proved with explicit constants only from an astronomically large order. That result predates this folder. What this folder adds is below.

| # | statement | label |
|---|---|---|
| V1 | **Imported, the only explicit n₁ that exists.** [effective_top.md](../../../research/detached/general/effective_top.md), "Larger strip with an order cutoff": for every n ≥ 10^{5·10¹⁵} and every K with γ = √(3m−1) ≤ e^{−10¹²}, the completed order-n fiber is one circle below M_n, a point at M_n and empty above. Below K_n it has two affine marks and one open arc of each sign, and no detached point. Since τ ≈ (27/80)(lγ)⁴ ([BOUNDED_CAP.md](../../../BOUNDED_CAP.md) §1: −log(K/K_*) = (15/4)γ⁴(1 + O(10⁻¹⁰))), every τ ≤ 61 has lγ ≤ 3.7, hence γ ≤ e^{−10¹²}, once n ≥ 10^{5·10¹⁵}. So the piece-2 statement holds with **n₁ = 10^{5·10¹⁵}, δ₂ = 0 and every T₂**. | WRITTEN ARGUMENT, explicit, outside Lean (imported; constants stated in the note; I checked only the statement and the τ conversion) |
| V2 | **Limit side, uniform in τ.** For every τ ∈ [4, 50], the limiting quarter circle lies in a certified union of boxes of the (d₀, φ) chart. On these boxes \|∇H\| ≥ m_band > 0 (values in §2), so the limiting level function has no critical point on the circle. For τ ∈ [8, 50], also ∂H/∂d₀ > 0, so the quarter circle is a graph over φ. The slice functional ρ = log(σ_R/σ_L) = p(1) − p(−1) is certified strictly monotone along the circle for φ ≤ φ_ρ(τ), and h² for φ ≥ φ_η(τ). The two ranges overlap only on [10, 12.5]; elsewhere a gap φ_ρ < φ < φ_η remains, in which the box enclosures are too wide to decide (floating point says ρ is monotone up to the vertex). | CERTIFIED (`limit_band.py`), using the WRITTEN ARGUMENT BOUNDED_DEFICIT (24) for the monotonicity of H in φ |
| V3 | **Limit side, on a grid of 19 levels, 3.8 ≤ τ ≤ 64.** d_min and d_max to 10⁻¹⁰. The Kerr-vertex data of eq. (25): ζ, ρ_K, e, and dτ/de > 0, which is the vertex transversality. The symmetric point: h₀ and ∂H/∂d₀. The gradient of τ_∞ in the observable plane (ρ, h) normalized by the half-axes; at 75–190 points per circle its minimum is m(τ) ≈ 2(τ − 15/4) for τ ≤ 5, growing to 147 at τ = 64. | CERTIFIED at the listed levels and points (`limit_cert.py`) |
| V4 | **Explicit framework.** The compactness proof of BOUNDED_DEFICIT §§2, 4 is replaced by Anselone's collectively-compact inverse bound plus Kantorovich (Theorem F, §3.1). This reduces the piece-2 statement at a given order to five explicit estimates (E1)–(E5). A reduced-chart lemma does the topology in the projected plane. | WRITTEN ARGUMENT for the logic; (E1)–(E5) are not proved |
| V5 | **Convergence data, orders 4–16.** Experiment 2's fibers, plus new orders 13–16 computed with its code, compared with the limit in the variables of BOUNDED_DEFICIT (12): the sup distance of p = log j, the Z_l distance of W, μ±, h, ξ, the normalized-plane distance, and the C¹ angle. All distances decay like b^q: q ≈ 0.75–0.9 for the full distance; q ≈ 1 for μ±, h and T; q ≈ 1.1 for the level error and the normalized-plane distance; q ≈ ½ only for ξ = l·a. That is l^{−1} to l^{−2.2}. The angle between fiber and limit circle is at most 3.7° for τ ≤ 20 at every order, and at most 2.7° for n ≥ 8. At orders 14–16 the fiber is within 1.3 % of the circle's normalized radius (dist₂ ≤ 0.013), and W is within 2.4–8 % of ‖W_∞‖ in Z_l. | FLOATING POINT |
| V6 | **Conditional n₁.** If the explicit constants of (E1)–(E5) were no worse than the measured distances, the reduced criteria give the following. Topological tolerance (level error R < ½, angle < 45°; the measured angle never exceeds 14°): **n₁ = 4** on [15/4 + ¼, τ(10⁻², n)]. Working tolerance R ≤ 0.1: **n₁ = 12** (8 with peak-aligned levels). R < 0.05: n₁ ≈ 19 by fit (16 peak-aligned, from the data). These are statements about the limit picture, not about provable constants. A proof in the Z_l framework would have a residual O(l^{−1/2} log l). With residual constant C_Y = 1–10 that gives n₁ from about 10² to 5·10⁴ (§3.3, scenario table). | FLOATING POINT (conditional) |

**In one sentence.** The limit picture is quantitatively right from order 4 on, and its nondegeneracy is now certified uniformly on 4 ≤ τ ≤ 50 (and at grid levels from 3.8 to 64). But no explicit a-priori capture (E1) and no explicit convergence rate (E2), (E4) exist below n ≈ 10^{5·10¹⁵}. These, not the limit, are what stands between the notes and an explicit n₁.

## 2. Interface quantities

| quantity | value | label |
|---|---|---|
| n₁, proved | 10^{5·10¹⁵} (V1) | WRITTEN ARGUMENT (imported) |
| n₁, conditional on (E1)–(E5) with realistic constants | 4 (R < ½, angle < 45°); 6 (R < ¼); 12 (R ≤ 0.1); 8 (R ≤ 0.1, peak-aligned levels); ≈ 19 by fit (R ≤ 0.05) | FLOATING POINT |
| n₁ that a Z_l-norm proof can plausibly reach | ~10² if the residual constant is 1; ~5·10⁴ if it is 10. This is because of the O(l^{−1/2} log l) residual (§3.3) | estimate |
| δ₂ | **¼ recommended.** Below 15/4 + ¼ the finite circles sit O(b) above the limit ones: the peak is at τ_peak ≈ 15/4 − 0.6 b_n, and R reaches 1.9–9 at τ = 3.76 (n = 14 down to n = 4). On the level grid, R < ½ at all levels above needs τ − 15/4 ≥ 0.25 (n = 4, 5), 0.15 (n = 6–11), or 0.05 (n = 12–16). With peak-aligned levels τ − τ_n + 15/4, where τ_n = b⁻² log(K_*/K_n) is explicit, R ≤ 0.29 holds down to the peak, so δ₂ = 0 is possible in that form. Explicit results near the peak exist only for τ ≤ τ_n + 10⁻⁵ ([THRESHOLD_OVERLAP.md](../../../THRESHOLD_OVERLAP.md), [FINITE_WIDE.md](../../../FINITE_WIDE.md)). | FLOATING POINT; near-peak chart is piece 3 |
| T₂(n) | the hand-over level τ(10⁻², n): 60.7 (n = 4), 52.5, 47.0, 42.9, 39.9, 37.4, 35.4, 33.8, 32.4 (n = 12), 31.3, 30.3, 29.4, 28.6 (n = 16) → 17.3. **Reached**: the uniform band certificate covers τ ≤ 50, which contains T₂(n) for n ≥ 6; the grid constants go to τ = 64; and the floating-point criteria hold up to τ(10⁻², n) at every computed order. | CERTIFIED (limit side) / FLOATING POINT (finite side) |
| uniform limit margins on bands | Certified without failure on all 15 bands covering **[4, 50]**; the band [4, 4.25] needed a repair pass of 6887 sub-boxes. Per band, min \|∇_{(d₀,φ)}H\| is: 5·10⁻⁵ [4, 4.25]; 0.0034 [4.25, 4.5]; 0.0014 [4.5, 5]; 0.0077 [5, 6]; 0.055 [6, 8]; 0.68 [8, 10]; 1.08 [10, 12.5]; 1.46 [12.5, 15]; 1.76 [15, 17.5]; 2.02 [17.5, 20]; 2.24 [20, 25]; 2.63 [25, 30]; 2.95 [30, 35]; 3.21 [35, 40]; 3.32 [40, 50]. Equivalently \|∇τ_∞\| ≥ 2·10⁻⁴ … 93. The small values for τ < 8 come from the polar degeneration of the (d₀, φ) chart at the seed, not from a small margin; the normalized margin there is 0.5–4.6. **[3.8, 4]** is incomplete: 1791 boxes in the corner d₀ ≈ −0.99, φ ≈ π/2 are not certified, and the repair pass ran out of time. **[50, 64]** is incomplete: about 4600–4800 boxes near d₀ ≈ 0.59–0.94, φ ≈ 1.13–1.52 are not certified at depth 4, because the first zero s₊ moves fast there. These levels matter only for n ≤ 5 (T₂ ≥ 52.5), which piece 3 covers. For piece 2 (n ≥ 12, T₂ ≤ 32.4) the certified range contains the whole window [15/4 + ¼, T₂(n)]. Full table: `limit_band_table.txt`. | CERTIFIED |
| grid constants | see `limit_cert_table.txt`: for example ρ_K(10) = −1.30631785992 ± 5·10⁻¹², h₀(10) = 0.60964131 ± 5·10⁻⁹, dτ/de(10) = 18.9 ± 0.04, normalized margin m(10) ≥ 12.99 at 174 points | CERTIFIED |

*(Reviewer correction, after [the Lamé study](../../new-lines-2026-12-17/lame/README.md), §6 item 2: the h₀ column of `limit_cert_table.txt` is not h(d_min, 0). `limit_cert.py` evaluates the symmetric-point data at d₀ = d_min + 10⁻¹⁰ (it uses `res[1]`, the right bracket point, although its comment says "left"). The offset is 1–1.5·10⁻¹⁰, outside the printed radius. The certified closed-form h₀ of `lame_arb.py` is disjoint from the table's ball at τ = 8, 17.5, 20, 30 and 40. The dH/dd₀ column has the same offset but stays within its radius. No conclusion changes. The Lamé study's closed forms reproduce d_min, d_max, ρ_K and dτ/de of this table in arb, without ODE integration, enclosing dτ/de to within 5·10⁻⁷ against the table's ±0.03–0.7.)*

The normalized margin m(τ) is the gradient of τ_∞ in the (ρ, h) plane scaled by the half-axes (ρ_K, h₀). It is the denominator of every reduced criterion. Its values are 0.100 (τ = 3.8), 0.501 (4), 1.00 (4.25), 1.51 (4.5), 2.52 (5), 4.56 (6), 8.72 (8), 13.0 (10), 18.4 (12.5), 24.0 (15), 29.7 (17.5), 35.4 (20), 47.2 (25), 59.3 (30), 71.7 (35), 84.3 (40), 110 (50), 136 (60) and 147 (64). These agree with the floating-point estimates of the depth-experiments README (0.51, 2.5, 13, 35, 136 at τ = 4, 5, 10, 20, 60).

## 3. Method and reliability

### 3.1 The explicit framework (WRITTEN ARGUMENT for the logic; the five estimates are hypotheses)

BOUNDED_DEFICIT §§2 and 4 prove the statement by compactness and contradiction. That argument has no constants. The framework below replaces each compactness step by a standard quantitative lemma. It isolates exactly five estimates that a proof with explicit n₁ must supply.

**Setting.** Fix a band of levels. Use the unknowns x = (p, W, μ₋, μ₊, h, ξ) of BOUNDED_DEFICIT (12), with the norm

  ‖x‖_l = ‖p‖_∞ + ‖W‖_{Z_l} + |μ₋| + |μ₊| + |h| + |ξ|.

F_l is the map (26): (p − p_*, W − W_*, 𝓛, 𝒯_l − τ, ρ_mode, ℓ − ℓ₀). Near a Kerr vertex it is replaced by (27), the factored mode equation and the level equation.

The slice functionals are:
- **Away from the vertices:** ℓ = p(1) − p(−1). This equals ρ = log(σ_R/σ_L): B = A j² gives B_x(−1) = 2j(−1) and −B_x(1) = 2j(1), so σ_± = 2e^{p(±1)}. It is bounded on C⁰ and is a global coordinate on the part of every quarter circle certified in §3.2.
- **Near a vertex:** ℓ = h² (equivalently z = h − h_A of the vertex chart).

C_∞(τ) is the limiting circle, inserted with ξ = 0 and W = (2/5)√j U.

**Theorem F (conditional; the logic is a WRITTEN ARGUMENT).** Suppose that at order n, for every level τ in the band and every x̄ ∈ C_∞(τ):

- **(E1) capture.** Every order-n solution at level τ satisfies dist_l(x, C_∞(τ)) ≤ r_cap.
- **(E2) residual.** ‖F_l(x̄)‖ ≤ ε.
- **(E3) limit inverse.** DF_∞(x̄) = I − K_∞ is invertible with ‖(I − K_∞)⁻¹‖ ≤ β.
- **(E4) collective compactness.** DF_l(x̄) = I − K_l with ‖K_l‖ ≤ κ and ‖(K_l − K_∞)K_l‖ ≤ δ < 1/β.
- **(E5) Lipschitz.** ‖DF_l(x) − DF_l(x̄)‖ ≤ L‖x − x̄‖ for ‖x − x̄‖ ≤ r₀.

Put β_l = (1 + βκ)/(1 − βδ) and require 2β_l²Lε ≤ 1. Put r_± = (1 ± √(1 − 2β_l²Lε))/(β_l L). Let Λ = ‖ℓ‖·sup |ds/dℓ| along C_∞(τ), where s is ‖·‖_l-arclength. Λ is finite where ℓ is strictly monotone along the circle; that monotonicity is certified in §3.2.

If (1 + Λ) r_cap < min(r₊, r₀), then the order-n fiber at level τ is one circle with two Kerr vertices and nothing else. It is isotopic to C_∞(τ).

**Proof.**
1. **Invertibility.** (E3)–(E4) give ‖DF_l(x̄)⁻¹‖ ≤ β_l by Anselone's identity
   (I − K_l)⁻¹ = [I − (I − K_∞)⁻¹(K_l − K_∞)K_l]⁻¹ (I + (I − K_∞)⁻¹K_l)
   (Anselone, *Collectively compact operator approximation theory*, 1971, Thm 1.6). This replaces the "Fredholm alternative plus contradiction" step of BOUNDED_DEFICIT §4.
2. **One solution per chart.** Kantorovich's theorem with (E2) and (E5) gives exactly one zero of F_l in B(x̄, r₋) and no other in B(x̄, r₊) ∩ B(x̄, r₀).
3. **Every solution is a chart solution.** By (E1), every solution x lies within r_cap of some x̄. Let x̄′ ∈ C_∞(τ) be the point with ℓ(x̄′) = ℓ(x). It exists and is unique by monotonicity, and ‖x̄′ − x̄‖ ≤ Λ r_cap. So ‖x − x̄′‖ ≤ (1 + Λ) r_cap < r₊. Since x solves F_l = 0 with ℓ₀ = ℓ(x̄′), it is the unique zero of the chart at x̄′.
4. **Topology.** As in BOUNDED_DEFICIT §4, the chart solutions form one arc per chart. The arcs are glued through the vertex charts, and the order is locally constant.

The vertex charts need the same five estimates for the system (27) and the scalar factored equation ρ/z = bλξ + O(l^{−1/2}). Their division step needs an explicit Cauchy radius (item R6 in §4).

**Reduced-chart lemma (WRITTEN ARGUMENT, elementary).** The last step can also be read in a two-dimensional projection, such as the normalized (ρ, h) plane used by Experiment 2 and in §3.3.

*Hypotheses.*
- τ_∞ has no critical point on the closed annulus 𝒜 = {τ − Δτ ≤ τ_∞ ≤ τ + Δτ}, and its level sets there are circles.
- The projection Γ of a connected order-n fiber lies in the interior of 𝒜.
- Γ is transverse to the gradient lines of τ_∞.

*Conclusion.* Γ is one closed curve meeting every gradient line exactly once. It is therefore isotopic to the limiting circle.

*Proof.* The flow of ∇τ_∞/|∇τ_∞|² identifies 𝒜 with S¹ × [τ − Δτ, τ + Δτ]. A compact connected embedded curve transverse to the interval fibres is a covering of S¹. An embedded essential curve in an annulus has degree ±1.

*Use in this folder.* The C⁰ part of the hypotheses is Experiment 2's R < ½, or dist₂ < ¼ in the normalized plane. The C¹ part is an angle below 90° between Γ and the limit circle. What the lemma cannot give is the connectedness and capture of the whole fiber, which is (E1).

### Where the existing explicit route loses its constants

The only explicit proof in the notes is effective_top.md ([research/detached/general/effective_top.md](../../../research/detached/general/effective_top.md), "Larger strip with an order cutoff"). It is a shooting argument: the two axis maps are compared in scaled time γs with the same limit oscillator (its eq. (2)), and a rank-four matching argument excludes the kernel.

Its cutoff n ≥ 10^{5·10^{15}} comes from three losses:
1. **Long scaled time.** The scaled time A = 3·10¹¹ is forced by the hand-over to the long case (nγ = M = 8·10¹⁰). Every propagator costs e^{cA}, and the tolerance is ε = e^{−1500A}.
2. **Weak axis estimate.** The axis input is EFFECTIVE_AXIS (1): |C₀²ν⁴ − V(μ_i) + V(μ_c)| ≤ 10⁶⁰γ^{1/4}, valid only for γ ≤ 10⁻³²⁰. Its general bounds 0 ≤ μ ≤ 10⁸ and |ν| ≤ 10¹⁰ need γ ≤ 10⁻¹⁶.
3. **Cauchy and division losses.** Cauchy radii e^{−50A} and a division costing e^{160A}.

Restricting that argument to the window of piece 2 (τ ≤ 61, so lγ ≤ 3.7 and scaled length below 2π) would allow A = O(10). Loss 1 would then disappear.

Loss 2 would remain. The window needs γ ≈ 3.7/l, so any proof that imports EFFECTIVE_AXIS needs l ≳ 4·10¹⁶. With the oval estimate (1) it needs l ≳ 10³²⁰. So **re-running the existing explicit route cannot give a moderate n₁**. The axis estimates would have to be redone with realistic constants. §3.3 measures what those constants actually are.

The compactness route of BOUNDED_DEFICIT has no constants at all. Its estimates have natural rates when made explicit:
- (10) and (15): O(l^{−1/2} log l) in the Z_l norm, dominated by the term l^{−1/2}‖·‖_∞ and the middle Legendre degrees;
- (3): |ξ| = O(l^{−1} log l);
- (16): O(l^{−1}) against smooth test functions.

The measured distances (§3.3) decay like l^{−1.5} to l^{−2}, much faster than l^{−1/2}. A proof that keeps the Z_l norm therefore carries a slow rate. With residual bound C_Y l^{−1/2} log l and tolerance 0.5, it needs n₁ ≈ 70 for C_Y = 1, 2·10³ for C_Y = 3, and 5·10⁴ for C_Y = 10 (scenario table in §3.3). A moderate n₁ requires sharper norms, or the averaged shooting route with realistic axis constants.

### 3.2 The certified limit-side computation

**Integrator (`arb_flow.py`).** The limit oscillator (21) is integrated together with its d₀-derivatives up to fourth order (Y, Z = ∂Y/∂d₀, Z₂, Z₃) and the quadratures ∫Y, ∫Z, ∫Z₂, ∫Z₃. That is 14 polynomial ODEs, solved in arb balls at 128 bits. Each step works as follows:
- A Picard a-priori enclosure E is certified, with X₀ + [0, h]·f(E) ⊆ E.
- The solution is the degree-23 Taylor polynomial from the ball X₀, plus the Lagrange remainder c₂₄(E)·s²⁴. Here c₂₄(E) is the 24th Taylor coefficient computed by the same recursion from the box E.
- Values on time intervals are taken step by step with exact interval bookkeeping.

**Boxes of initial data.** A box of d₀ = m ± w is handled by the second-order mean-value form X(m) + X_d(m)(d − m) + ½X_dd(box)(d − m)². The point flow supplies X and X_d. The box flow supplies X_dd. This mean-value form keeps the wrapping effect at second order.

**Zeros (`limit_cert.py`, `cert_first_zero`).** The first zero of z = cos φ·Y ± sin φ·q′ is certified over a whole (d₀, φ) box in three steps:
1. z′ < 0 on an interval I.
2. z changes sign across I.
3. z > 0 on (0, inf I), checked by a cover with sign and monotonicity tests.

Derivatives of the zeros, of H, of ρ (through z′ at the zeros, using z″ = qz = 0 there) and of h² (through the area integral) then follow from explicit formulas, evaluated in interval arithmetic.

**Bands (`limit_band.py`).** For each band [τ_a, τ_b], the range [d_min(τ_a) − 0.002, d_max(τ_b) + 0.002] is cut into strips of width 0.01 in d₀. In each strip:
- Two certified edge evaluations, H(strip, φ_lo) > πω̂(τ_b) and H(strip, φ_hi) < πω̂(τ_a), show that every level point of the band over the strip has φ_lo < φ < φ_hi. This uses that H decreases in φ, which is BOUNDED_DEFICIT (24).
- The rectangle is covered by φ-boxes of width ≤ 0.06. A box whose enclosure of H misses [πω̂(τ_a), πω̂(τ_b)] is discarded. Otherwise it is certified when its enclosure of ∇H excludes 0, and split up to four times if not. A repair pass re-covers any remaining failed box with up to eight splittings.
- Each certified box carries bounds on ∂H/∂d₀, ∂H/∂φ, and the signs of J_ρ and J_η.
- The hardest region is τ ≥ 40 near d₀ ≈ 0.6, φ ≈ 1.2. There the first zero s₊ of z moves fast with φ (∂s₊/∂φ ≈ −17), because z′ is small at the zero. ∇H is large there (|∇H| ≈ 15), but the enclosures need small boxes.

The theorem of the uniform statement V2 is: for every τ in the band, the quarter circle lies in the union of the boxes, and every box has |∇H| ≥ m_band. This holds provided there is no failed box and every edge evaluation succeeded (column "no failures").

**Reliability.**
- Everything in V2 and V3 is enclosed, including the Taylor remainders.
- The floating-point solver only places the trial intervals.
- Cross-checks:
  - the vertex ρ_K from the closed form (25) (elliptic K through the arithmetic–geometric mean) and from the oscillator at φ = π/2 agree to 10⁻¹⁰;
  - the margins agree with Experiment 2's floating-point margins;
  - an energy identity of the oscillator holds to 4·10⁻³².
- The normalized margin m(τ) of V3 is certified only at the listed points, not between them. The uniform statement is the (d₀, φ) bound of V2. The two norms differ by the Jacobian of (d₀, φ) ↦ (ρ, h), which is not enclosed on boxes. Its determinant is certified nonzero only at the points.
- What is imported: BOUNDED_DEFICIT (24). This is a written argument, without constants, that H decreases in φ and that each level set is one arc. The certificate uses it to localize the level sets, and it makes the arc's nondegeneracy quantitative.

### 3.3 Floating-point convergence measurements (`limit_fp.py`, `limit_analysis.py`)

**Data.**
- The fibers of Experiment 2 for orders 4–12 (24 levels, both signs, double precision, validated against the census to 5·10⁻¹³).
- New fibers for orders 13–16 (24 levels each), computed with the same code (`exp2_upper.py`) from a scratch copy. All traces close, with K_R/K_L − 1 ≤ 3·10⁻¹⁵ inside the upper parts. Order 16 shows 3 instead of 2 sign changes of e_L at three levels (τ = 5, 17.5, 25), probably at the closure overlap of the trace; I did not investigate further. Orders 17–20 were not run, to stay within the CPU budget.
  *(Reviewer correction, after [the counterexample search](../../new-lines-2026-12-17/counterexample/README.md), §6: this is an artifact of the trace closing on itself. Each trace starts exactly on a Kerr vertex, where e_L = 0. When the last step passes that starting vertex, the last point has the sign of the first points, and a count over the stored trace finds a third change. The same thing happens in 13 more traces, at orders 5, 6, 8 and 10–14, including Experiment 2's own fibers. The reviewer recounted all traces of orders 4–16 independently: 16 traces give 3 by the naive count, and every trace gives exactly 2 Kerr crossings when counted around the closed loop. The order is 16 at every point of the order-16 traces, and no conclusion here changes.)*

**Matching.** For 12 points per fiber at τ ∈ {4.5, 6, 10, 20, 30, 40, 60} (where inside the upper part), the profile is re-integrated from both axes. The comparison point is the point of the limiting circle at the same τ nearest in the normalized (ρ/ρ_K, h/h₀) plane. The limit table is clustered as φ = (π/2)(1 − u²) so that it is linear in h near the vertex.

**Measured quantities.**
- **Distance in the variables of BOUNDED_DEFICIT (12):** sup |p_n − p_∞|; the Z_l norm of W_n − W_∞, with W_n = √j F − hη and W_∞ = (2/5)√j U; |μ± − μ±_∞|; ||h| − h_∞|; and ξ = l((π/T)² − 1).
- **Reduced picture:** the normalized-plane distance dist₂; the angle between the fiber and the limit circle at the matched point (C¹ closeness); and Experiment 2's level error R, recomputed for the new orders.

**τ = 10**

| n | R | dist₂ | angle (°) | sup\|p_n − p_∞\| | ‖W_n − W_∞‖_{Z_l} / ‖W_∞‖_{Z_l} | max\|μ − μ_∞\| | \|h\| − h_∞ | ξ = l·a |
|---|---|---|---|---|---|---|---|---|
| 4 | 0.060 | 0.0281 | 2.43 | 0.0388 | 0.350 / 2.52 | 0.431 | 0.0108 | 0.080 |
| 5 | 0.053 | 0.0247 | 2.55 | 0.0270 | 0.263 / 2.42 | 0.331 | 0.0083 | 0.126 |
| 6 | 0.032 | 0.0150 | 1.37 | 0.0256 | 0.239 / 2.33 | 0.262 | 0.0063 | 0.063 |
| 7 | 0.032 | 0.0143 | 1.46 | 0.0192 | 0.185 / 2.26 | 0.213 | 0.0055 | 0.099 |
| 8 | 0.027 | 0.0093 | 1.14 | 0.0185 | 0.183 / 2.20 | 0.176 | 0.0040 | 0.051 |
| 9 | 0.028 | 0.0098 | 1.03 | 0.0145 | 0.136 / 2.15 | 0.149 | 0.0033 | 0.070 |
| 10 | 0.026 | 0.0063 | 0.64 | 0.0142 | 0.145 / 2.11 | 0.127 | 0.0028 | 0.042 |
| 11 | 0.026 | 0.0067 | 0.65 | 0.0114 | 0.118 / 2.07 | 0.110 | 0.0026 | 0.067 |
| 12 | 0.025 | 0.0047 | 0.49 | 0.0113 | 0.121 / 2.03 | 0.096 | 0.0021 | 0.038 |
| 13 | 0.026 | 0.0052 | 0.56 | 0.0093 | 0.099 / 2.00 | 0.084 | 0.0019 | 0.058 |
| 14 | 0.025 | 0.0036 | 0.36 | 0.0093 | 0.102 / 1.97 | 0.075 | 0.0016 | 0.033 |
| 15 | 0.025 | 0.0037 | 0.43 | 0.0082 | 0.087 / 1.95 | 0.067 | 0.0015 | 0.049 |
| 16 | 0.025 | 0.0027 | 0.56 | 0.0079 | 0.090 / 1.92 | 0.060 | 0.0012 | 0.030 |

**τ = 20**

| n | R | dist₂ | angle (°) | sup\|p_n − p_∞\| | ‖W_n − W_∞‖_{Z_l} / ‖W_∞‖_{Z_l} | max\|μ − μ_∞\| | \|h\| − h_∞ | ξ = l·a |
|---|---|---|---|---|---|---|---|---|
| 4 | 0.120 | 0.0532 | 3.73 | 0.0914 | 0.807 / 4.48 | 0.972 | 0.0359 | 0.197 |
| 5 | 0.095 | 0.0376 | 3.52 | 0.0690 | 0.605 / 4.29 | 0.740 | 0.0294 | 0.220 |
| 6 | 0.071 | 0.0271 | 2.37 | 0.0535 | 0.510 / 4.13 | 0.584 | 0.0223 | 0.150 |
| 7 | 0.067 | 0.0218 | 2.17 | 0.0451 | 0.434 / 3.99 | 0.473 | 0.0176 | 0.198 |
| 8 | 0.049 | 0.0197 | 1.72 | 0.0412 | 0.416 / 3.88 | 0.391 | 0.0146 | 0.127 |
| 9 | 0.054 | 0.0151 | 1.51 | 0.0332 | 0.338 / 3.78 | 0.329 | 0.0101 | 0.164 |
| 10 | 0.044 | 0.0139 | 1.15 | 0.0309 | 0.337 / 3.70 | 0.281 | 0.0103 | 0.103 |
| 11 | 0.047 | 0.0105 | 1.09 | 0.0254 | 0.273 / 3.62 | 0.242 | 0.0074 | 0.138 |
| 12 | 0.040 | 0.0096 | 1.01 | 0.0217 | 0.274 / 3.56 | 0.212 | 0.0075 | 0.092 |
| 13 | 0.043 | 0.0083 | 0.83 | 0.0206 | 0.234 / 3.50 | 0.186 | 0.0053 | 0.117 |
| 14 | 0.038 | 0.0073 | 0.63 | 0.0193 | 0.230 / 3.44 | 0.165 | 0.0057 | 0.083 |
| 15 | 0.040 | 0.0066 | 0.65 | 0.0167 | 0.200 / 3.40 | 0.148 | 0.0044 | 0.105 |
| 16 | 0.037 | 0.0061 | 0.58 | 0.0157 | 0.209 / 3.35 | 0.133 | 0.0045 | 0.074 |

R is Experiment 2's level error. Its floor of about 0.025 at τ = 10 is explained in finding 2 of §5.

Direct level error R_dir = m(τ)·dist₂/(τ − 15/4), with m(τ) the certified margin of §2. This avoids the interpolation floor of Experiment 2's R:

~~~
n  tau=4.5     tau=6       tau=10      tau=20      tau=30      tau=40      tau=60    
4  0.11       0.0278     0.0584     0.116      0.162      0.197      0.231     
5  0.124      0.0319     0.0513     0.0819     0.127      0.139      -         
6  0.0734     0.0199     0.0311     0.0591     0.0955     0.118      -         
7  0.0824     0.0233     0.0297     0.0476     0.0723     0.0904     -         
8  0.0519     0.0144     0.0194     0.043      0.0616     -          -         
9  0.0583     0.0169     0.0205     0.033      0.0461     -          -         
10 0.0387     0.0107     0.013      0.0303     0.0428     -          -         
11 0.0434     0.0121     0.0139     0.023      0.0325     -          -         
12 0.0296     0.00834    0.00971    0.021      0.0316     -          -         
13 0.0326     0.00939    0.0108     0.0181     0.0248     -          -         
14 0.0234     0.00666    0.00746    0.0158     0.0241     -          -         
15 0.0257     0.00771    0.00763    0.0144     -          -          -         
16 0.019      0.00512    0.00567    0.0134     -          -          -         
  fits R_dir ~ C b^q (orders >= 8): tau=4.5: 2.01 b^0.96;  tau=6: 0.543 b^0.95;  tau=10: 1.45 b^1.15;  tau=20: 2.26 b^1.09;  tau=30: 3.33 b^1.10
~~~

Fitted exponents, value ≈ C·b^q over orders 8–16 (q = 1 is O(l⁻²), q = ½ is O(l⁻¹)):

~~~
  dist2  tau=4.5: 1 b^0.96;  tau=6: 0.268 b^0.95;  tau=10: 0.699 b^1.15;  tau=20: 1.04 b^1.09;  tau=30: 1.47 b^1.10
  angle  tau=4.5: 4.45 b^0.36;  tau=6: 3.72 b^0.40;  tau=10: 24.7 b^0.87;  tau=20: 79.8 b^1.05;  tau=30: 385 b^1.36
  dp     tau=4.5: 0.123 b^0.76;  tau=6: 0.14 b^0.72;  tau=10: 0.305 b^0.78;  tau=20: 1.03 b^0.89;  tau=30: 1.22 b^0.83
  dmu    tau=4.5: 2.86 b^0.98;  tau=6: 3.63 b^0.99;  tau=10: 6.93 b^1.00;  tau=20: 15.7 b^1.01;  tau=30: 27.9 b^1.04
  dh     tau=4.5: 0.228 b^0.98;  tau=6: 0.103 b^0.96;  tau=10: 0.191 b^1.06;  tau=20: 0.745 b^1.10;  tau=30: 1.87 b^1.20
  xi     tau=4.5: 0.076 b^0.54;  tau=6: 0.194 b^0.54;  tau=10: 0.336 b^0.47;  tau=20: 0.943 b^0.51;  tau=30: 1.3 b^0.50
  dWZ    tau=4.5: 1.07 b^0.91;  tau=6: 0.932 b^0.70;  tau=10: 1.74 b^0.64;  tau=20: 4.46 b^0.66;  tau=30: 6.63 b^0.66
  dX     tau=4.5: 4.01 b^0.91;  tau=6: 3.99 b^0.81;  tau=10: 6.69 b^0.75;  tau=20: 16.7 b^0.77;  tau=30: 27.2 b^0.79
~~~

Scenario for a proof whose residual bound has the natural Z_l rate (from `limit_summary.txt`):

~~~
n_1 reachable by a proof whose residual bound is C_Y l^(-1/2) log l (Z_l route)
smallest l with C_Y l^(-1/2) log l <= y*, for tolerances y* (in ||.||_l):
C_Y    y*=0.5      y*=0.1
1      n ~ 72      n ~ 8.2e+03
3      n ~ 2.1e+03  n ~ 1.2e+05
10     n ~ 4.6e+04  n ~ 2.1e+06
30     n ~ 6.5e+05  n ~ 2.6e+07
For comparison, the measured max dX over the sampled levels of each order: n=4: 6.9, n=5: 3.7, n=6: 3, n=7: 2.4, n=8: 1.5, n=9: 1.4, n=10: 1.2, n=11: 1, n=12: 0.93, n=13: 0.84, n=14: 0.77, n=15: 0.47, n=16: 0.44
~~~

**Reliability.**
- The finite solutions are reliable to about 10⁻¹³.
- The limit is computed to about 10⁻¹².
- The measured distances are maxima over 12 sample points per fiber, so they are lower bounds for the true sup over the fiber.
- The h used for W_n is Experiment 2's quadrature of ⟨ηv⟩. A different but equivalent normalization of the fast mode could change the h-dependent measures (dist₂, R, W) at relative order 1/l, as that README notes. It would not change the slow variables p, U, μ.
- The fits use orders ≥ 8 and are effective exponents only.

## 4. What remains

Each item is one of the hypotheses (E1)–(E5) of Theorem F, or a step around them. The costs are rough estimates for one careful person-agent with the tools in this folder.

| # | item | current status | what is needed | estimated cost |
|---|---|---|---|---|
| R1 | **(E1) explicit capture**: every order-n solution at levels τ ≤ T₂ lies within r_cap of C_∞(τ) | Qualitative only. BOUNDED_DEFICIT (2) rests on [COMPACTNESS.md](../../../COMPACTNESS.md) and the rigidity at the sharp constant in [BRANCH_TOPOLOGY.md](../../../BRANCH_TOPOLOGY.md). Explicit a-priori bounds exist only for γ ≤ 10⁻¹⁶ ([EFFECTIVE_AXIS.md](../../../EFFECTIVE_AXIS.md), "Bounds") or with e^{±O(A)} constants (effective_top §2). | Explicit forms of BOUNDED_DEFICIT (2) (cA ≤ B ≤ CA, ‖B_xx‖ ≤ C, ‖G − m‖ ≤ Cb), (3) (\|a\| ≤ C l⁻² log l), (7), and then a quantitative version of the "missing points" argument of §4. The strictly concave log inequality HIGH_ORDERS (4) is the natural starting point; its constant c is explicit once G, L, J are confined to explicit intervals. | Hardest item. Weeks. New analysis, not bookkeeping. |
| R2 | **(E2) explicit residual** of the inserted limit circle | Rates only implicit: (10) and (15) are o(1), (16) is a weak limit. | Legendre-multiplier bounds of (10) with constants; an explicit rate for the weak limit (16), from Legendre asymptotics with explicit error terms; explicit remainders of the level equation (14). | 1–2 weeks of written estimates, with certified sums. |
| R3 | **(E3) the limit inverse** in ‖·‖_l | The finite-dimensional core is certified here (§3.2): \|∇H\| ≥ m on bands; H_d > 0 (φ is a global coordinate on each quarter circle); the slice ρ is monotone; the vertex derivatives dτ/de > 0. | Explicit operator norms of the reconstruction maps (d₀, φ, z₀) ↦ (p, W, μ±, h) and of the Green kernels for U and j, in the norms of (12). | Days. Certified ODE and Green-kernel bounds with the tools of §3.2. |
| R4 | **(E4) collective compactness with a rate**: ‖(K_l − K_∞)K_l‖ ≤ δ_l | Not quantified anywhere. | The ingredients of R2, applied to the smooth image of K_l. | 1–2 weeks, shared with R2. |
| R5 | **(E5) second derivatives** | "uniformly bounded and holomorphic on complex neighborhoods of fixed radius", with no radius given | An explicit radius on which j_* stays away from 0 and the U-iteration contracts, then Cauchy estimates. | Days to a week. |
| R6 | **Vertex charts** | Qualitative (Cauchy division of the mode equation, analytic affine family) | Explicit bound for h_{A,l}; the remainder in ρ/z = bλξ + O(l^{−1/2}) with constants; an explicit Cauchy radius for the division. | About a week. |
| R7 | **Near the peak** (τ − 15/4 < δ₂) | Explicit only on τ ≤ τ_n + 10⁻⁵, at every order ([THRESHOLD_OVERLAP.md](../../../THRESHOLD_OVERLAP.md), [FINITE_WIDE.md](../../../FINITE_WIDE.md)). PHASE_COORDINATES covers τ ≤ τ_n + 0.09c_* with c_* not explicit. | Piece 3's quadratic chart down to δ₂. Alternatively, compare at peak-aligned levels τ − τ_n + 15/4 (τ_n = b⁻² log(K_*/K_n) is explicit), which removes the O(b) shift (§3.3). | Piece 3. |
| R8 | **The rate problem** | With the Z_l norm the natural explicit residual is O(l^{−1/2} log l). At tolerance 0.5 this gives n₁ ≈ 70 with residual constant 1, and n₁ ≈ 5·10⁴ with constant 10. | A formulation whose residual has the measured rate (§3.3). Two options: weighted norms without the l^{−1/2}‖·‖_∞ term; or the averaged shooting route of effective_top, with realistic axis constants in place of EFFECTIVE_AXIS (1). | Decides whether a moderate n₁ (≈ 10–20) is reachable at all. A design question first, then weeks. |

**Bottom line.** With R1–R6 done in the Z_l framework, n₁ would plausibly be between about 10² (residual constant 1) and 10⁴–10⁵ (constant 10). That leaves an infinite-looking gap to piece 3's certified orders 4–11. Closing it needs R8, a sharper formulation, together with the same items. The floating-point evidence (§3.3) says the limit picture itself is not the obstruction: it is already accurate at order 4.

## 5. Findings about the notes and the depth-experiments README

1. **The angle column of Experiment 2 measures its interpolation chart, not the fibers** (depth-experiments README, Experiment 2, "max angle" and the "angle < 45°" criterion). Experiment 2 reports a largest angle of 19–23° between fiber and limit level curves, with no decrease in n. A direct C¹ comparison gives much smaller angles that do decrease with n:
   - at most 3.7° at every order for τ ≤ 20;
   - at most 2.7° at every level for n ≥ 8;
   - at most 1.3° at n = 14–16;
   - the largest value is 13.7°, at n = 4, τ = 60.

   The comparison is the angle, in the normalized plane, between the fiber tangent and the tangent of the limit circle at the matched point. Experiment 2 took gradients of a polar-interpolated level chart by finite differences, and that is where its angle comes from. Its conclusion is unaffected and becomes stronger: the angle part of the topological criterion holds with a wide margin.
2. **Experiment 2's level error R has an interpolation floor, and the level error converges like O(1/l²), not O(1/l).**
   - Experiment 2's R at τ = 10 stops decreasing at about 0.025 from n = 8 on: 0.027, 0.028, 0.026, 0.026, 0.025, 0.026, 0.025, 0.025, 0.025 for n = 8–16.
   - The direct level error R_dir = m(τ)·dist₂/(τ − 15/4) keeps falling over n = 8–16, from 0.019 to about 0.006, like b^{1.15}.
   - Where R is large the two agree. At τ = 4.5 the values are 0.111 against 0.110 (n = 4), and at τ = 10 they are 0.060 against 0.058.

   Experiment 2's "the level error at fixed τ converges only like about 1/l", and the brief's suggestion q = ½ for the level error, are therefore artifacts of the chart. The data give q ≈ 1, as for the single observables. The one component of (12) that really converges like 1/l is ξ = l·a (q ≈ ½, consistent with BOUNDED_DEFICIT (3)). The conditional n₁ values of §2 use Experiment 2's R; since R is reliable where it is large, they are unchanged. The binding part of the window is the near-peak end τ − 15/4 ≲ ½. With R_dir, R ≤ 0.1 holds on τ ≥ 4.5 from n = 7 on.
3. **No explicit n₁ below 10^{5·10¹⁵} exists anywhere in the notes.**
   - The high-order notes (BOUNDED_DEFICIT, PHASE_COORDINATES, NEAR_EXTREMAL, HIGH_ORDERS) are existential.
   - The explicit route (effective_top, EFFECTIVE_AXIS, AXIS_TRANSFER, BOUNDED_CAP) is a written estimate with an astronomical cutoff.
   - Restricting it to the piece-2 window would remove the long-time Gronwall loss. But it still needs γ ≤ 10⁻¹⁶ (EFFECTIVE_AXIS "Bounds"), or γ ≤ 10⁻³²⁰ (its oval (1)), i.e. n ≳ 10¹⁶ or n ≳ 10³²⁰.
   - The axis estimate is the binding constant. The measured distance of the axis values μ± of (12) from the limit is 0.2–1.5 at n = 4 (growing with τ) and decays like b^{1.0} (dmu column). The written bound is 10⁶⁰γ^{1/4}.
4. **BOUNDED_DEFICIT §3 is confirmed and sharpened (CERTIFIED: nondegeneracy for 4 ≤ τ ≤ 50, the graph property for 8 ≤ τ ≤ 50, vertex data at grid levels 3.8–64).**
   - The level set (23) is one arc (this was proved). For 8 ≤ τ ≤ 50 it is also a graph over φ, with ∂H/∂d₀ > 0 on it; the note does not state this.
   - The slow observable ρ is certified monotone along it up to φ_ρ(τ) (0.54–1.31 for 8 ≤ τ ≤ 50), and h² from φ_η(τ) on, wherever the box enclosures are sharp enough (§2).
   - The vertex derivative dτ/de of (25) is positive with explicit values (1.68 at τ = 3.8, rising to 60 at τ = 64).
   - The normalized margin is 2(τ − 15/4) to three digits near the seed, confirming Experiment 2's "roughly 2(τ − 15/4)" there. It grows faster at larger τ: 13.0 at τ = 10 against 12.5, and 136 at τ = 60 against 112.5.
5. **BOUNDED_DEFICIT (3), |a| ≲ l⁻² log l, is consistent with the data.** ξ = l·a decays like b^{0.5}, i.e. like 1/l, with no visible log. The distances in p, U, μ and W fall like b^{0.65–1}.
6. **The brief's numbers check out.** The depth-10⁻² levels (60.7 … 32.4, limit 17.3), K_* = 32/729, ε_∞ = exp(−πω̂), and τ ≈ (27/80)(lγ)⁴ against the notes' (15/4)γ⁴ for log(K_*/K) are all consistent.
7. **No error found in the formulas of BOUNDED_DEFICIT §3 that I used.** These are (21)–(25), κ = ω⁴z₀(1 − d₀²), T_ζ = (2/√(1+ζ))K(2ζ/(1+ζ)), and e = E₁. Two of them were cross-checked against independent closed forms: ρ_K, and μ₊ − μ₋ = 15E₁.

## 6. Files and reproduce commands

| file | content |
|---|---|
| `README.md` | this note |
| `arb_flow.py` | validated Taylor integrator in arb for the limit oscillator, its d₀-derivatives to fourth order and the area quadratures (CERTIFIED building block) |
| `limit_cert.py` | certified point constants on the τ grid: d_min, d_max, vertex data (25), symmetric point, normalized margins at points |
| `limit_cert_table.txt` | its output (19 levels, 3.8 ≤ τ ≤ 64) |
| `limit_band.py` | certified uniform nondegeneracy on 18 bands from τ = 3.8 to 64 (complete on [4, 50]), the slice monotonicity of ρ and h², and the repair pass |
| `limit_band_table.txt` | its output |
| `limit_fp.py` | floating-point distances between finite-order fibers and the limit in the variables of BOUNDED_DEFICIT (12), and the C¹ angle |
| `limit_fp_distances.csv` | its output: maxima per order and level |
| `limit_analysis.py` | aggregation: level-error tables for orders 4–16, window edges δ₂(n), fits, conditional n₁ |
| `limit_R_table.csv`, `limit_summary.txt` | its outputs |

**Reproduce.**
- Run from this folder.
- SCRATCH is any folder outside the repository.
- EXP2 is a scratch copy of `../../depth-experiments-2026-12-17` (copy that folder only; its scripts write into their own folder).
- Python 3.13 with numpy, scipy and python-flint 0.9 (arb). The fiber runs also need clang++.
- Timings are for a loaded 36-core machine.

~~~sh
# certified limit side
python -B limit_cert.py SCRATCH --jobs 2 --nphi 48     # grid constants, writes limit_cert_table.txt (15 min)
python -B limit_band.py SCRATCH --jobs 3               # 18 bands, writes limit_band_table.txt (1 h; bands
                                                       # [50,60] and [60,64] take 45 min each)
python -B limit_band.py SCRATCH --repair SCRATCH/limit_band_boxes.json --only 0,1 --depth 8 --jobs 2
                                                       # deeper pass on the failed boxes of [3.8,4] and [4,4.25]

# new fibers for orders 13-16 (Experiment 2 code, run in the scratch copy; 5-10 min per order and process)
cd EXP2 && EXP2_SCRATCH=SCRATCH/fib python -B exp2_upper.py --jobs 2 --orders 13-16 --scratch SCRATCH/fib
# put the Experiment 2 fibers of orders 4-12 (or a rerun of exp2_upper.py --orders 4-12) in SCRATCH/fib too

# Experiment 2 measures for all orders (writes into EXP2, about 5 min; its final figure step fails
# for orders above 12 because of its colour table, after the CSV files are written)
cd EXP2 && python -B exp2_analysis.py --scratch SCRATCH/fib

# distances in the variables of (12) (about 20 min on 1 process)
EXP2_DIR=EXP2 EXP2_SCRATCH=SCRATCH/fib LIMIT_FP_TAUS=4.5,6,10,20,30,40,60 LIMIT_FP_POINTS=12 \
  python -B limit_fp.py SCRATCH SCRATCH/fib                 # writes limit_fp_distances.csv

python -B limit_analysis.py EXP2                            # writes limit_R_table.csv, limit_summary.txt
~~~
