# PC-3461 · Depth program, piece 3: the upper parts of orders 4–12 and the near-peak chart

17 December 2026. This is one of four parallel pieces. It covers the upper parts (depth ε_n(K) ≥ 10⁻², from the peak down) of the finite orders and the near-peak window. It uses the notation of [ODD_PEAKS.md](../../../ODD_PEAKS.md) §1 and of the [depth experiments](../../depth-experiments-2026-12-17/README.md), Experiment 2. Every result carries one of three labels: CERTIFIED (interval arithmetic with outward rounding, including the Taylor remainders), WRITTEN ARGUMENT or FLOATING POINT.

## 1. Verdict and exact statements

**Verdict.** Task (a), "the order-n solutions in the upper part are exactly one circle per level and nothing else", is **not proved for any order**. That includes order four.

Two ingredients are missing:

- **A cover of the surface by certified tiles.** With the method built here, a full cover of one upper part would take about 6·10⁹ tiles, roughly 3·10⁴ core-hours (§4).
- **The a priori exclusion.** For order four, 21,812 boxes of the existing candidate cover meet the upper part (§1.3). No a priori region exists at all for orders 5 to 11.

What was obtained is a validated certified tool, a certified sample of every upper part, a floating-point answer to the near-peak question, and measured costs.

### 1.1 Certified sample of the upper parts (CERTIFIED)

The sample was taken on the fibers of Experiment 2. For every order n = 4, …, 12, every Experiment 2 level τ inside the upper part, and 16 points evenly spaced in index along each traced fiber, the following was tested.

For a two-coordinate chart (j₁, j₂) of the unknowns X = (g_L, u_L, a_L, e_L, g_R, u_R, a_R, c), take the tile T where X_{j₁} and X_{j₂} range over [x − 10⁻⁶|x|, x + 10⁻⁶|x|] around the sampled point. Then:

1. For every value of (X_{j₁}, X_{j₂}) in T, the gluing equations of ODD_PEAKS.md §1 have exactly one solution in an explicit box Y of the multiple-shooting unknowns (X and the states at the mesh nodes).
2. That solution is a regular two-axis profile:
   - Q > 0 and G > 0 on every Taylor step;
   - g, a, P₀ and K are positive.
3. Its order is exactly n. This was certified by counting the zeros of Y = G''/e over the whole box (see §3).
4. Its angular constant K lies in an explicit interval.

The table below gives the outcome per order ([up_sample_summary.txt](up_sample_summary.txt); per-point certificates in [certificates/](certificates/)).

| n | levels in the upper part | points | certified | order n certified | mesh-planner failures | K range of the certified enclosures |
|---|---|---|---|---|---|---|
| 4 | 24 | 384 | 351 | 349 | 23 | 0.0346208 – 0.0432592 |
| 5 | 23 | 368 | 332 | 329 | 22 | 0.0388770 – 0.0435180 |
| 6 | 21 | 336 | 299 | 299 | 17 | 0.0414093 – 0.0436573 |
| 7 | 21 | 336 | 287 | 287 | 28 | 0.0422332 – 0.0437377 |
| 8 | 21 | 336 | 269 | 269 | 47 | 0.0427479 – 0.0437869 |
| 9 | 21 | 336 | 251 | 251 | 65 | 0.0431256 – 0.0438182 |
| 10 | 21 | 336 | 230 | 230 | 85 | 0.0433613 – 0.0438391 |
| 11 | 19 | 304 | 209 | 209 | 76 | 0.0435561 – 0.0438533 |
| 12 | 19 | 304 | 182 | 181 | 102 | 0.0436364 – 0.0438634 |

- **Coverage.** Every level of every upper part has certified points, down to depth 10⁻². At n = 4 certified solutions exist at K = 0.03462, the bottom of the upper part.
- **Failures.** These are failures of the method, not statements about solutions.
  - All Krawczyk inclusion failures but one occur at the sampled exact Kerr vertex (e_L = 0), where the chart (u_L, c) is used.
  - The mesh planner fails on the deepest, most asymmetric profiles. There a_L is about 0.015, and Q becomes very small inside the half-profile.
  - Six certified tiles left the zero count undecided: a zero of Y could not be separated from a step end.

**What this does and does not prove.**

- *Proved:*
  - true order-n solutions exist within about 10⁻⁶ (relative) of about 2,400 of the floating-point fiber points of Experiment 2, throughout the K range of each upper part;
  - each is locally unique in its box.
- *Not proved:*
  - the arcs between the sampled points;
  - the closure of the fibers;
  - the number of Kerr crossings;
  - the absence of other components.

### 1.2 The near-peak chart (FLOATING POINT)

The chart used is (ρ/b, h): ρ = log(a_R/a_L) is a tilt coordinate, and h = ⟨ηv⟩ is the fast amplitude of BOUNDED_DEFICIT.md, already scaled by b. Write Δτ = τ − τ_peak. On all 216 fibers of Experiment 2 (orders 4 to 12) I find the following ([up_cstar.txt](up_cstar.txt)).

- **Convexity.** Every fiber is a convex closed curve in this chart (resampled turning test, 0 failures in 216). τ is convex along both half-axes.
- **The fast direction.** The half-axes follow the quadratic (Morse) law of PHASE_COORDINATES.md. In the fast direction h_sym = A_h √Δτ with A_h = 0.2465–0.2483 for n = 4–12. The limit Hessian −320/π² of PHASE_COORDINATES.md §2 predicts **A_h = π/√160 = 0.24837**. This is an independent check of that constant.
- **The tilt direction.** In the tilt direction ρ_K = (0.518–0.530)·√Δτ, nearly independent of n.
- **Accuracy of the quadratic law.** The relative deviation is:
  - ≤ 0.4 % at Δτ ≤ 0.35 for every order;
  - ≤ 1 % up to Δτ ≈ 2.3–3.3;
  - ≤ 5 % up to Δτ ≈ 11–16;
  - 23 % at the deep end of order 4 (Δτ = 57).

Define the floating-point proxy

  c_*(n; tol) = b²l⁴ Δτ_q(tol),

where Δτ_q(tol) is the largest tabulated Δτ up to which the fibers are convex and both half-axes follow the quadratic law to within tol. This uses −k l⁴ = b²l⁴(τ − τ_n) and b²l⁴ → 100/9. The covered window above 15/4 is then δ₃(n) = τ_peak(n) + Δτ_q − 15/4.

| n | 15/4 − τ_peak | Δτ_q (1 %) | c_* (1 %) | δ₃ (1 %) | Δτ_q (5 %) | c_* (5 %) | δ₃ (5 %) |
|---|---|---|---|---|---|---|---|
| 4 | 0.092 | 1.84 | 17 | 1.75 | 11.3 | 106 | 11.3 |
| 5 | 0.074 | 3.32 | 31 | 3.25 | 13.8 | 131 | 13.8 |
| 6 | 0.060 | 2.31 | 22 | 2.25 | 13.8 | 132 | 13.8 |
| 7 | 0.050 | 2.30 | 22 | 2.25 | 13.8 | 133 | 13.8 |
| 8 | 0.042 | 2.29 | 22 | 2.25 | 13.8 | 134 | 13.8 |
| 9 | 0.036 | 3.29 | 32 | 3.25 | 13.8 | 135 | 13.8 |
| 10 | 0.031 | 2.28 | 23 | 2.25 | 13.8 | 136 | 13.8 |
| 11 | 0.027 | 3.28 | 33 | 3.25 | 16.3 | 162 | 16.3 |
| 12 | 0.024 | 2.27 | 23 | 2.25 | 13.8 | 138 | 13.8 |

(Δτ_q is limited by the spacing of the tabulated levels. The jump between 2.3 and 3.3 is that spacing, not a property of n.)

**Answer to (b), FLOATING POINT.** For every n from 4 to 12, the concave quadratic description covers the near-peak window τ − 15/4 ≲ 0.25 with a margin factor of at least 7, since δ₃(n) ≥ 1.75 at 1 % tolerance. It therefore joins piece 2's window [15/4 + δ₂, …] for any δ₂ ≤ 1.75.

The breakdown of Experiment 2's comparison with the limit near the peak is the offset τ_peak(n) − 15/4 ≈ −0.6 b_n. It is not a failure of the quadratic chart. Experiment 2 already notes that peak alignment removes it.

**Caveat.** This is not the constant c_* of the theorem. That constant comes from the radius of a contraction and from a capture argument, and neither was computed. The numbers above say only where the geometric conclusions of that theorem hold, and with what accuracy the quadratic model describes the fibers. A certified c_* would need the analytic chart radius, which is still open. *(Reviewer correction, after [the tops study](../../new-lines-2026-12-17/tops/README.md), §2 and §6 item 1: partly stale. The notes already have explicit certified chart radii: PHASE_CHART.md, R₀ = 1/200 for odd n ≥ 197; ODD_EXTEND.md, R = 0.019 for 13 ≤ n ≤ 196. They also have a complete-fibre window K ≥ K_n e^{−10⁻⁵b²} at every order (FINITE_PROGRESS.md, FINITE_WIDE.md, THRESHOLD_OVERLAP.md). That is an explicit c_* ≥ 10⁻⁵b²l⁴ ≈ 1.1·10⁻⁴ at every order. What is missing is a window about 3·10⁴ times longer, to reach the c_* proxy of 17–33 above. The limiting part is capture, not the chart radius alone.)*

### 1.3 The a priori region for order four (FLOATING-POINT bookkeeping)

The order-four candidate cover of [four_exhaust.md](../../../research/detached/general/four_exhaust.md) has 87,645 boxes. It contains the flux-selected end of every order-four solution below the four_capture strip.

- Of these boxes, **21,812** can reach K ≥ 0.0346 by a naive interval bound on K = 2gq(1−q)w².
- Only **1,854** of them contain an end of a traced fiber point of Experiment 2 ([up_apriori.txt](up_apriori.txt)).

A certified exclusion of other order-four components in the upper part would have to do two things:

- show that the roughly 20,000 others contain no order-four solution with K ≥ 0.0346;
- place the solutions in the 1,854 on the certified family.

Astra's flow tests could not exclude any of them.

## 2. Interface quantities

| quantity | value | label |
|---|---|---|
| orders and K ranges with the full statement (a) certified | none | – |
| orders sampled with certified solutions | 4–12, at every Experiment 2 level of each upper part | CERTIFIED (samples only) |
| depth reached at the low end | ε_n = 10⁻² for every n = 4–12 (n = 4: K = 0.0346208) | CERTIFIED (samples only) |
| near-peak chart validity | Δτ ≤ 1.8–3.3 at 1 % accuracy; Δτ ≤ 11–16 at 5 % | FLOATING POINT |
| c_* proxy | 17–33 (1 %), 106–162 (5 %), see the table in §1.2 | FLOATING POINT |
| δ₃(n) | ≥ 1.75 for all n = 4–12 (1 %), so the window τ − 15/4 ≤ 0.25 is covered | FLOATING POINT |
| A_h (fast half-axis / √Δτ) | 0.2465–0.2483, against π/√160 = 0.24837 | FLOATING POINT |
| largest certifiable tile, relative half-width | median 0.6–1.3·10⁻⁴ (10⁻⁶ to 10⁻³ range) | measured on the certified sample |

## 3. Method and reliability

**Formulation.** This is the fixed-interval system of ODD_PEAKS.md §1:

- Q'' = 6G − 2, G'' = eY, Y' = Gw, Qw' + 3Q'w = −10Y;
- each half is shot from its own axis to x = 0;
- the unknowns are X = (g_L, u_L, a_L, e_L, g_R, u_R, a_R, c), with e_R = c·e_L as in Experiment 2;
- the six gluing equations are Q, G and eY equal, and Q', G' and eW opposite.

**Arithmetic** ([up_shoot.cpp](up_shoot.cpp)).

- Intervals are binary64. Every operation is rounded to nearest and then widened by one ulp in each direction with nextafter. Compilation uses `-ffp-contract=off`, without fast-math.
- Each Taylor coefficient is a first-order jet of intervals.
- The coefficient recursion and the tail test are ports of ODD_PEAKS.md §3 (the functions chart() and tails() of verify_odd_peaks.py). The only change is the first-jet norm |v| + σΣ|dᵢ| with σ = 2⁻¹⁶, which is submultiplicative. The tail test proves strict bounds on the omitted coefficient sums by induction, without assuming convergence.
- The axis step uses degree 60, the regular steps degree 30.
- On every step, Q and G are enclosed on 16 sub-intervals and must be positive (Q/ξ on the axis step).
- Zeros of Y are counted exactly as in verify_odd_peaks.py zeros(): a sub-interval with one sign of Y contributes 0; one where Y' = Gw has one sign and Y has strict opposite signs at the ends contributes 1; anything else is bisected, and failure at depth 22 is reported.

**Order from the zero count (WRITTEN ARGUMENT).** On a regular profile:

- Zeros of Y are simple. Indeed Y = Y' = 0 forces w = 0, then (Q³w)' = −10Q²Y = 0 forces w' = 0, so (Y, w) ≡ 0. That contradicts w = 1 at the axis.
- Between two zeros of Y there is a zero of w (Rolle with Y' = Gw, G > 0).
- Q³w vanishes at both axes, and (Q³w)' = −10Q²Y. So between consecutive zeros of Q³w there is a zero of Y.

Together these give #zeros(Y) = n + 1, where n is the number of sign changes of W. Simplicity also makes the count locally constant along any continuous family of regular divided solutions, including through e = 0.

**Krawczyk test** (up_shoot.cpp ms_eval and ms_krawczyk2, [up_core.py](up_core.py) certify_chart).

- *Unknowns.* Multiple shooting: the node states at the ends of all steps except the last are unknowns. Two coordinates of X are chart parameters. The K equation is dropped.
- *Interval data.* F is enclosed at the centre (a point) and the Jacobian over the whole box (parameter tile × unknown box). The preconditioner C is the inverse of the midpoint Jacobian.
- *Parameter terms.* The image is yc − C F(yc) − Σᵢ (C D_{jᵢ})(pᵢ − pᵢc) + (I − C D_y)(Y − yc). The product C D_j is formed before multiplying by the symmetric parameter deviation; this preserves the cancellation.
- *Conclusion.* Inclusion in the interior of Y gives, for every parameter value in the tile, exactly one zero in Y (standard parametric Krawczyk).

**Validation.**

- On 22 random tiles of order 5 at four levels, the floating-point solution of Experiment 2 lies inside the certified enclosure for three different degrees and meshes (24, 30, 36). The K value lies in the certified K interval. The three enclosures overlap pairwise.
- The order-4 sample was replayed with the final source; see the reproduce section.

**Three things that did not work, and why (measured).**

1. **Single shooting in double-precision intervals.** Through 11–20 Taylor steps the wrapping effect inflated point enclosures from 10⁻¹⁶ to 10⁻⁷. The box Jacobians were useless. Astra's verifiers avoid this with 448-bit arithmetic. Multiple shooting avoids it here.
2. **Near-axis nodes.** A regular step that starts at distance t₀ from the axis must have length ≲ 0.2 t₀ for the jets with respect to the node state. The perturbed solutions contain the singular mode Q⁻³, whose series has radius t₀. The mesh planner therefore uses identity jets, and the axis step is long.
3. **K as a parameter (fibers at fixed K, "K-slabs").** The term dy/dK reaches 10³–10⁵ near the peak. That limited the tiles to a relative size of 10⁻⁶. Two-coordinate charts of the surface, with K computed, do about 100 times better.

**The limiting factor.** In the two-coordinate charts, the contraction defect grows linearly with the tile size: q ≈ |C|·|D²F|·h, with |C|·|D²F| ≈ 10³–10⁴. So first-order interval Krawczyk tiles cannot exceed about 10⁻⁴ relative. A cover therefore needs a higher-order method: Taylor-model or bidisk polynomial predictors over the tile, as in four_patch.cpp. With such a method the contraction is checked on a thin tube around a polynomial, not on a box that contains the whole variation over the tile.

## 4. What remains, with costs per order

1. **Certified cover of each upper part (existence, one circle per level, two Kerr vertices).**

   The cost estimate is in [up_cost.txt](up_cost.txt). The tile count uses the measured largest tile and the fiber geometry of Experiment 2. The time per tile is measured.

   | n | tiles at the measured tile size | core-hours | tiles if 10× wider | 100× | 1000× |
   |---|---|---|---|---|---|
   | 4 | 5.6·10⁹ | 3.0·10⁴ | 5.6·10⁷ | 5.6·10⁵ | 5.9·10³ |
   | 5 | 6.2·10⁹ | 4.2·10⁴ | 6.2·10⁷ | 6.2·10⁵ | 6.3·10³ |
   | 6 | 6.1·10⁹ | 4.4·10⁴ | 6.1·10⁷ | 6.1·10⁵ | 6.2·10³ |
   | 7 | 2.6·10¹⁰ | 2.1·10⁵ | 2.6·10⁸ | 2.6·10⁶ | 2.6·10⁴ |
   | 8–12 | 0.6–2.5·10¹⁰ | 0.5–2.8·10⁵ | 0.6–2.5·10⁸ | 0.6–2.5·10⁶ | 0.6–2.5·10⁴ |

   (Orders 7, 9 and 12 have a smaller median tile in the sample; the difference is within the scatter of the measurement.)

   - **This method.** It is not viable: about 4 core-years per order.
   - **With a degree-6 polynomial predictor.** Tiles 100–1000 times wider would mean 10⁴–10⁶ tiles per order. At an assumed 0.1–1 s per tile that is roughly 1–300 core-hours per order. This is the realistic route. It requires porting the bidisk arithmetic of four_patch.cpp / ends_vertex.hpp to this system, about one to two weeks of work.
   - **Additions to each tile.**
     - A certified sign of the K-gradient along the surface, which gives the level-set topology. The same Jacobian gives the gradient: ∇K = K_z·dz/dp.
     - Junction checks between neighbouring tiles.
     - One zero count per connected cover. The order is constant by the argument in §3.
   - **At the top.** The cover joins the four_capture strip at order 4 (K ≥ K₄(1 − 1/16384)). For the other orders it joins the FINITE_WIDE / EVEN_BANDS windows (Δk = 10⁻⁵b²).
2. **The mesh planner at the deep end.** Profiles with a_L ≈ 0.015 at τ ≥ 50 (n = 4) or τ ≥ 15 (n = 9–12) need steps below 2⁻¹⁴, or a different gauge near the steep axis. This is a small fix, but untested.
3. **A priori exclusion.**
   - *Order 4.* 21,812 candidate boxes need a sharper exclusion test, for example certified two-end shooting with K, or the two-end enclosure of four_localize. About 20,000 of them contain no traced solution. Astra's order-four campaign took about 1.2·10⁸ flow samples, so a few days of CPU is a plausible estimate.
   - *Orders 5–11.* No a priori cover exists in the upper part. Only the length bounds of four_length.md (all n ≥ 4) and ORDER_LENGTH.md (K ≥ K₂ ≈ 0.0416) are available. Building one, as four_exhaust did for order 4, is the largest missing ingredient. I would estimate it at the cost of the order-four campaign for each order.
4. **A certified near-peak chart.** For the finite orders the near-peak window is covered by item 1 once item 1 exists. An explicit certified c_* (contraction radius and capture constant of PHASE_COORDINATES.md) is not attempted here.

## 5. Files and reproduce commands

| file | content |
|---|---|
| `up_shoot.cpp` | interval arithmetic, validated Taylor steps (ODD_PEAKS §3 port), multiple-shooting system and the Krawczyk tests. Some functions are diagnostics or the abandoned single-shooting and K-slab versions; they are marked. |
| `up_core.py` | ctypes wrapper, mesh planner, `certify_chart` (the certificate) |
| `up_sample.py` | certified sample of the Experiment 2 fibers and the largest tile per point |
| `up_summary.py`, `up_sample_summary.txt` | per-order summary of the certified sample |
| `certificates/sample_nXX.csv.gz` | per-point results: chart, K enclosure, e_L enclosure, zero counts, largest tile |
| `up_cstar.py`, `up_cstar.txt` | near-peak chart (floating point) |
| `up_cost.py`, `up_cost.txt` | tile-count and cost estimate |
| `up_apriori.py`, `up_apriori.txt` | order-four candidate boxes that meet the upper part |
| `up_sample_log.txt` | log of the sample run |

You need Python 3.13 with NumPy and clang++ (C++17). Run from this folder.

- SCRATCH is any folder outside the repository. The shared library and the per-point CSV files go there.
- EXP2DATA is the folder holding `exp2_fibers_n04.npz … n12.npz`, the bulk output of `../../depth-experiments-2026-12-17/exp2_upper.py`.

~~~sh
export UP_SCRATCH=SCRATCH EXP2_DATA=EXP2DATA
python3 -B up_sample.py --orders 4 5 6 7 8 9 10 11 12 --npts 16 --jobs 2   # about 9 min on 2 processes
python3 -B up_summary.py > up_sample_summary.txt
python3 -B up_cost.py    > up_cost.txt
python3 -B up_cstar.py   > up_cstar.txt
python3 -B up_apriori.py > up_apriori.txt
~~~

## 6. Remarks on the notes and on the depth-experiments README

- **Depth-experiments README, Experiment 2.** It says the near-peak window τ − 15/4 ≲ 0.25 "must in addition be handed to the quadratic chart … whose constant c_* is not known numerically". In floating point the quadratic description holds to 0.4 % on that whole window and to 1 % up to Δτ ≈ 2. The non-uniformity there comes from comparing at equal τ instead of equal Δτ, as Experiment 2 itself notes. The missing piece is the rigorous chart radius, not the geometry.
- **Depth-experiments README, Experiment 2 (bulk data).** The data for orders 5–12 extend to τ = 60, below the upper parts, which end at τ = 52.5 … 32.4. Statements about "the upper part" should use only τ ≤ τ(ε_n = 10⁻²).
- **Stale summaries** (seen in a read-only survey):
  - FINITE_PROGRESS.md §2 and README.md still give the order-four top window as b²/1000. four_band.md and four_capture.md widen it to b²/64, that is K ≥ K₄(1 − 1/16384).
  - research/detached/README.md calls that strip "the top 1/16384 of the angular range". four_capture.md means 1/16384 of (0, K₄].
  - These summaries are conservative, not wrong.
- **four_exhaust.md** states its conclusion for F₁ maxima ("every order-four interior maximum … has a representative"). The tests it applies (the initial inequalities, four_length §6, the quadrant sequence) hold for every order-four solution at its flux-selected end. So the cover also contains every order-four solution below the top strip, as the 2026-12-17 order-four review says. A sentence in four_exhaust.md saying so would remove the ambiguity.
