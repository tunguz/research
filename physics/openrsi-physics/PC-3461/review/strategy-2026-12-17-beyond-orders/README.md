# PC-3461 · A strategy beyond the order-by-order campaign, 17 December 2026

This note freezes the present results, explains why certifying one order at a time cannot finish the negative-Λ classification, and ranks the ideas that could. It proposes work and runs four numerical probes; it executes none of the proposals.

**Recommendation.** Stop measuring progress by order. The notes already prove that at high order every solution lies on a level set of one fixed function near one fixed surface, with a fixed geometric ratio between consecutive orders. The census shows this law already holds at orders two to five to two or three digits. The astronomically large thresholds come from hand estimates in the proof of that law. Replace them with validated numerics, and cover what is left by one certified computation over a compact region of initial data that treats all remaining orders together. The upper part of every order, near its Kerr resonance, is not reached by this and is the real open difficulty.

## 1. The frozen baseline

Frozen as local commits on 17 December: the research agent's working tree in `6f384d32` on `claude/pc-3461-connectivity-snapshot`, and the reviews with this note on `claude/pc-3461-exterior-review`. Neither is pushed.

| Result | Status |
|---|---|
| Λ > 0: every solution is Kerr–de Sitter, with the lens quotients and isometry classes | Proved, mostly in Lean |
| Λ < 0: non-Kerr regular solutions exist | Proved in Lean |
| The registered Lean statement | False for Λ < 0. The corrected statement is proved in Lean and not submitted. |
| Λ < 0, orders 0 to 3: no family detached from Kerr | Proved, computer-assisted, outside Lean |
| Λ < 0, all orders n ≥ N: one disk per order, each sign attached to Kerr | Proved for an N that is not known ([FULL_PROJECTION.md](../../FULL_PROJECTION.md)) |
| Λ < 0, orders 4 to N − 1 | Open |
| Extremal equal-spin Kerr–AdS₅ has a growing mode | Proved in Lean |
| Outside review, submission | None |

## 2. Why one order at a time cannot finish

- The only explicit thresholds are of the size 10^(5·10¹⁵), and only on part of the angular range ([effective_band.md](../../research/detached/general/effective_band.md)).
- Each order has needed its own proof. Orders one to three together took about a hundred notes. Order four is at the stage of necessary conditions ([sixth review](../independent-2026-12-17-order-four/README.md)).
- Every order-uniform sign rule tried so far concerns one derivative at the solutions themselves, and each is either false somewhere or proved only above the unknown threshold. The clearest failure is the certified order-eight example in [reversal.md](../../research/detached/general/reversal.md).

The large numbers are not intrinsic in the middle of the angular range. They come from two estimates in [effective_shadow.md](../../research/detached/general/effective_shadow.md) and the notes it rests on: a Chebyshev bound that discards a length of order 10¹³ at each end, and a Gronwall factor e^(15000·H) for a flow whose true expansion rate is γ < 1.

## 3. What the notes already contain that does not depend on the order

1. **One phase function.** [UNIFORM_SHOT.md](../../UNIFORM_SHOT.md) defines a real-analytic phase I on an open set of initial data (g, p, K). The solutions of order n are exactly the points with I = n + 1 away from the affine locus. *(Correction after [the counterexample search](../new-lines-2026-12-17/counterexample/README.md), §2 and §8, finding 1: in computation this phase is a staircase between the integers and badly conditioned even at them, because at its cut the singular right mode dominates by about 10⁹. Shot from double-precision census data it misses n + 1 by up to 0.50 at orders 4–5. I confirmed this on 600 shots of the census, where the mid-section phase It of that study gives n + 1 to 9·10⁻⁸. The theorem is unaffected. For computation, compare the two directions at a mid-section instead: It there, or Θ of [the radial-phase study](../new-lines-2026-12-17/radial-phase/README.md).)*
2. **A topological count.** [NODAL_DOMAINS.md](../../NODAL_DOMAINS.md) shows that the number of detached families, summed over all orders, is the rank of one relative homology group of the open set of shots that return to a singular cap. It gives a finite certificate that would prove a detached family exists. Nothing in the notes proves the group vanishes.
3. **The high-order law.** [TAIL_STABILIZATION.md](../../TAIL_STABILIZATION.md), equations (8) and (11): at fixed K and extreme slope ratio the order-n solutions are the zeros of Φ + εₙcₙ, where Φ measures the offset of a shot from the surface of shots that converge to the homogeneous solution, εₙ = exp(−(n + 1)πγ/ω), and cₙ converges in C¹. The set is diffeomorphic to the level Φ = −ε for every small real ε. Here γ = √(3m − 1) and ω = ½√(25 − 35m) at the upper homogeneous root m.
4. **Structure.** A first law with an action density ([ADS_VARIATION.md](../../ADS_VARIATION.md)), a Lagrangian immersion of the solution set ([ADS_LAGRANGIAN.md](../../ADS_LAGRANGIAN.md)), a matrix pencil with monotone eigenvalues ([ADS_PENCIL.md](../../ADS_PENCIL.md)), and a comparison theorem at prescribed slopes ([SPECTRAL_COMPARISON.md](../../SPECTRAL_COMPARISON.md)).

So the order already appears in the notes as a real number, the depth ε, in the regime where everything is proved. What is missing is a version with usable constants, and a method for the region that regime does not reach.

## 4. Four probes on the census

[order_free_probes.py](order_free_probes.py) runs on the 33,912 census solutions of orders 0 to 5. All profiles were joined with my own integrator. [Output](order_free_probes_replay.txt).

1. **The geometric law holds from order two or three.** On lines of fixed (K, g, sign), the ratio of successive gaps in P(0) was compared with the predicted exp(−πγ/ω). For orders 3, 4, 5 the median agrees to two or three digits at every level from K = 10⁻⁴ to 0.036, for example 0.288 against 0.283 at K = 0.02 and 0.202 against 0.201 at K = 0.001. For orders 2, 3, 4 the medians already agree. The agreement fails on a minority of lines at K ≥ 0.02, which are the ones near the top of an order.
2. **Each order from three up looks like a single-valued surface over (slope ratio, length).** The level curves K = const are nested arches ([figure](sheets_length_ratio.png)). No crossing was found between consecutive levels at orders 4 and 5 or in the '−' family of order 3, in about 16,600 point tests. The one flagged pair in the '+' family of order 3 lies between its resonance and its peak, where K is not monotone in the length. This fails at orders 0 and 1, and at order 2 for K ≤ 0.001. The notes contain no statement or test of this. *(Correction after [the Maslov study](../new-lines-2026-12-17/maslov/README.md), §6: this is wrong. Followed along each fixed-K circle, the (slope ratio, length) chart has a fold on every sampled circle of orders 0–10, at the turning points of the slope ratio; the one exception is order 1 at K = 0.038. The κ > 1 curves of consecutive census levels cross in (log κ, log ℓ) at 31 of 31 level pairs at order 0, 43 of 43 at order 1 and 45 of 49 at order 2. The no-crossing result above came from too coarse a test.)*
3. **Length is not a clock for the order.** At K = 0.02 and equal slopes the lengths are 2.72, 2.90, 3.02, 2.92, 2.81 for orders 2, 3+, 3−, 4, 5. They converge as the order grows, as the law in point 1 predicts, and they interleave.
4. **Two solutions of one order with the same (K, slope ratio, length).** None comes close at K ≥ 0.002. At K ≤ 0.001 and extreme slope ratio the level curves nearly stop in the (slope ratio, length) plane while the endpoint values still change, at every order from 1 to 5. *(Correction after [the counterexample search](../new-lines-2026-12-17/counterexample/README.md), §5.3 and §8, finding 3: the near-standstill is not limited to small K. Following each fixed-K curve of orders 4–7 densely, that study finds the speed of (slope ratio, length) relative to the speed of the axis data falling to 10⁻³–10⁻² of its median near the turning point of the slope ratio. This happens at every K tested: 10⁻⁵, 10⁻⁴, 10⁻³, 0.004 and 0.02. The census probe compared distinct census profiles, which are sparse near that point, so it did not see the standstill at K ≥ 0.002. This is a near-standstill of the chart, not a pair of distinct profiles with equal values: no coincidence was found, and none was searched for.)* *(Second correction, after [the Maslov study](../new-lines-2026-12-17/maslov/README.md), §6–§7: the standstill is a genuine fold, and exact coincidences exist. Distinct order-n profiles with equal (K, slope ratio, length) were solved by Newton's method at orders 1–6, for example order 1 at K = 10⁻⁴ with log κ = 4.2397, ℓ = 139.355, and order 4 at K = 0.02 with log κ = 4.7453, ℓ = 317.30. I re-shot three of these pairs with the counterexample shooter: both members are solutions of the stated order (phase within 10⁻¹⁰ of n + 1) with equal slope ratio and length but very different axis data.)*

## 5. The ideas, ranked

### A. Depth instead of order (recommended)

**Target theorem.** For every order n ≥ 4 and each sign, the part of the solution set at depth ε ≤ ε₀ has the structure the notes prove for large n: one solution for each slope ratio in the interior range ([FIXED_K_TAIL.md](../../FIXED_K_TAIL.md)), and at the two extremes a graph over the zero set of Φ. It is then connected and explicitly parametrized. This is a classification statement, stronger than connectivity.

**Why it could work now.** At depth ε the solutions are zeros of Φ + ε c. They form a graph over the zero set of Φ as long as |∇Φ| on that zero set exceeds ε times a bound on the derivative of c. Both numbers are properties of functions on one two-dimensional region at each K. This is criterion (7) of [TAIL_BANDS.md](../../TAIL_BANDS.md), whose constant B has never been computed. Order four sits at depth 3·10⁻⁴ for small K, 2·10⁻³ at K = 0.02 and 5·10⁻³ at K = 0.03, so a modest ε₀ of 10⁻² would cover orders four and up over most of the angular range.

**What it needs.**
1. A validated enclosure of the stable and unstable manifolds of the homogeneous solution and of the linearizing coordinates near it, with K as a parameter. The parameterization method gives explicit radii of validity. This replaces the Chebyshev and Gronwall estimates.
2. The transversality margin: an interval lower bound for |∇Φ| on the zero set of Φ, over a compact range of K and of the position on the stable surface.
3. Statements for every real ε in (0, ε₀], not for integers. Equation (11) of TAIL_STABILIZATION is already of this form.
4. The same treatment of the interior range: the constants in the uniqueness theorem of FIXED_K_TAIL made explicit.

**The first experiment, in floating point, decides it.** Compute Φ on its domain at ten values of K: its zero set, |∇Φ| along it, and the critical points of Φ with small negative value. The ratio of the smallest gradient to the derivative of c predicts ε₀. If ε₀ comes out near 10⁻², continue. If Φ has a nearly degenerate zero somewhere, that is exactly where a detached family at a middle order would be born, and the place to search for one with the certificate of NODAL_DOMAINS.

**What it does not reach.** Every order has depth between 0.04 and 0.16 at its own resonance, because (n + 1)πγ/ω tends to π there: 0.11 at order four, 0.08 at order eight, 0.044 in the limit. The upper part of each order is therefore outside any thin collar. The explicit neighbourhoods of the resonance in the notes are far thinner than this ([FINITE_PROGRESS.md](../../FINITE_PROGRESS.md)). The gap between them is the hard part, treated in B and C.

### B. One certified atlas for everything outside the collar

Cover the compact region of initial data at depth above ε₀ by boxes, and give each box one of two certificates:

- an exact node count, from the finite stopping rule of NODAL_DOMAINS, which shows the box contains no solution;
- a direction in which the matching function is strictly monotone on the whole box, which shows the solutions in the box form a single graph.

The components of every order present are then counted combinatorially from the box adjacency, all at once. This replaces a bespoke proof per order by one generic computation whose cost depends on the region, not on the order. Calibrate it first on orders two and three, where the answer is known. The box classifier exists (`nodal_shoot.py`); the monotone-direction certificate needs derivative enclosures, which the order-four patch proof already computes.

**Limit.** This region contains the upper parts of infinitely many orders, accumulating at the top of the angular range. The atlas can only take finitely many of them.

### C. The top corner, uniformly in the order

Near the top, γ tends to zero with nγ of order one, and the solutions are governed by the scaled limit of [BOUNDED_DEFICIT.md](../../BOUNDED_DEFICIT.md) and [NEAR_EXTREMAL.md](../../NEAR_EXTREMAL.md). The existing comparison with that limit has an error polynomial in γ multiplied by a Gronwall factor over a long scaled time, which is why [effective_top.md](../../research/detached/general/effective_top.md) needs 3m − 1 ≤ exp(−2·10¹⁶). Two ways to do better:

- Remove the fast oscillation by an averaging normal form of high order with a rigorous remainder, so the error is a high power of γ and the scaled time needed is short.
- Treat γ as one more interval variable in the scaled chart after averaging, and cover γ ∈ [0, γ₀] in one computation.

**First experiment.** Plot the upper parts of orders 4 to 12 in the scaled variables of BOUNDED_DEFICIT and measure how fast they converge to the limit. That gives the order beyond which the limit can take over, and so how many upper parts are left for the atlas. This corner is the largest risk in the whole plan. If the convergence is slow, the all-order statement stays out of reach by these methods, and the honest result is A and B plus an explicit list of what remains.

### D. A chart by slope ratio and length

Probe 2 suggests that in the bulk each order is a graph K = Kₙ(slope ratio, length): a nonlinear eigenvalue problem with K as the eigenvalue. If so, a compact detached family is impossible there, since a closed surface cannot project to the plane without folds. A fold is a regular solution of the linearized problem that fixes both slopes and the length. The notes exclude it near every Kerr solution ([INTERIOR_AFFINE.md](../../INTERIOR_AFFINE.md)) and nowhere else. Use this as the form in which to state the bulk result and as a cheap certificate inside B. It is not a global chart: it fails at orders 0 and 1 and at small K. *(Correction, revised after [the Maslov study](../new-lines-2026-12-17/maslov/README.md), §3–§6: idea D fails. The graph K = Kₙ(slope ratio, length) has folds on every sampled circle (probe 2). For even orders no fixed chart can work at all. Each order's solution surface is an exact Lagrangian immersion (ADS_LAGRANGIAN.md), and every even-order fixed-K circle has Maslov index −2. So the projection onto any Lagrangian plane is singular somewhere on every such circle (WRITTEN ARGUMENT from the reversal symmetry, FLOATING POINT on 319 circles). For odd orders the index is 0, but no transverse plane was found among 171,500 candidates.)*

### E. Uniqueness from three numbers

ADS_LAGRANGIAN proves that a compact detached family contains two distinct profiles with the same (K, slope ratio, length). A theorem that these three numbers determine a profile within one order would end the compact case at every order. The tools would be the order-preserving structure of SPECTRAL_COMPARISON and the exact identity between two profiles in [structural_slope.md](../../research/detached/general/structural_slope.md), equation (5). Probe 4 supports it for K ≥ 0.002 and shows near-failures at small K and extreme ratio, so it can only be a theorem about the bulk. A side bet, worth a bounded effort. *(Correction, revised after [the Maslov study](../new-lines-2026-12-17/maslov/README.md), §7: idea E is refuted on the attached families. Distinct profiles of one order with equal (K, slope ratio, length) exist at orders 1–6 (probe 4, second correction). So these three numbers do not determine a profile within an order, and this side bet should be dropped. The ADS_LAGRANGIAN obstruction still needs pairs with equal U_R as well; whether such pairs exist on a detached family is a different question.)*

### F. The order as an index

The pencil of ADS_PENCIL has eigenvalues that increase along the profile. In Hamiltonian terms that is a positive path, and for positive paths the number of crossings is monotone in parameters (Arnold's form of Sturm theory). An exact formula for the order as a count of such crossings would give comparison theorems without computation. The four_length proof already uses the pencil to bound the rotation of the mode, which is a step in this direction. A long shot with a large payoff.

### Not recommended

- **Morse theory of the action.** It gives lower bounds on the number of solutions, never upper bounds.
- **More sign rules at the solutions.** More than a dozen criteria of this kind have been tried. The useful question is about the level sets of one function at all real levels, not about a derivative at integer levels.
- **Length as an order clock.** Refuted by probe 3.
- **Hidden integrability or an exact map from order n to order n + 1.** No evidence for either. The geometric law is asymptotic.

## 6. Suggested sequence

1. The two floating-point experiments, in A and in C. A few hours each. They fix ε₀ and the number of upper parts left over, and so the size of everything else.
2. The collar theorem of A on a middle band of K, with explicit constants.
3. The atlas of B, calibrated on orders two and three, then run on the region outside the collar.
4. The corner K → 0 for the orders below the collar's reach, then the top corner of C.
5. In parallel and time-boxed: E, then F.

Stop rules. If the first experiment gives ε₀ below 10⁻⁴, the collar does not reach order four and A loses its point. If the second shows slow convergence at the top, state the theorem for the bulk and list the upper parts as open.

Independently of all this, the publishable core has not changed since 16 December, and it has had no outside reader. Submitting the corrected Lean statement and the two drafts does not wait on any of the above.

## 7. What was not checked

- I read TAIL_STABILIZATION (statement and equations 8 and 11), NODAL_DOMAINS, structural_slope, hessian_tilt and the order-four notes myself. The rest of the inventory in sections 2, 3 and 5, including the sources of the large thresholds and the list of sign rules tried, comes from a survey of about fifty notes that I did not verify line by line.
- The assessment that validated numerics would bring the thresholds down to small numbers is a judgement. Nothing here computes them.
- The probes use the census, which stops at order 5 and at K = 10⁻⁴, in double precision.

## Reproduce

Python 3.13 with NumPy 2.5.5, SciPy 1.18.1 and Matplotlib.

~~~sh
python3 -B order_free_probes.py 6 --plot
~~~

Run it from this folder. It takes about four minutes on six processes and imports the integrator of the second review pass through the script of the sixth.
