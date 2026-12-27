# Stage 4 audit of the nonlinear argument

17 December 2026. Source paths in this note are relative to
[the independent package](../escape-independent/README.md), [paper](../../paper/four_stage_audit)
or [reduced notes](../../output/verification/reduced). I reviewed the route from the
small signed orbit to a trapped sphere, a weak complete cut, and the
conditional bounds on the escaping mass. Global causal identification
and the spacelike extension are separate obligations.

**Verdict for this route.** I found no broken implication in the reduced
nonlinear estimates given the upstream gauge, spectral, trial and
regularity statements and correct interval evaluations. Two auxiliary
values in the paper should be weakened when citing the new implementation.
This audit includes fresh exact aggregation and source review. The
expensive interval enclosures are inputs to that aggregation.

## Reproducible controls and a discrepancy

From the repository root run `python3 review/chain-audit/leaves.py`.
[The checker](leaves.py) uses only the Python standard library. It
does not import the proof software. I ran it successfully on the local
replacement records. It checks the following items.

* Both reset group partitions are contiguous and contain the range
  forced by first exit. All 400 paths have unique bins, correct sign,
  launch budget above the computed reset charge, regularity bounds
  and the required positive restart errors or negative strip and
  complete core bounds. The positive partition matches the trapping
  atlas. All 994 closed leaves tile those same groups.
* I used the actual binary64 endpoints, an odd Taylor lower bound of
  order eleven for exp(−τ/8), its eighth power rounded down at 24
  decimal places, and no stored output roots. The two endpoint speeds
  bound the affine clock on each leaf. At the selected stop S and H
  stay positive, |q| is below 8, and the upper end of J is negative.
  The latest stop is 13737/256000. Writing D for the lower bound on
  E exp(−τ), the test gives D > .01107995 and S D² > .00340118².
  With B = (1−1.12·10⁻¹⁵)/(.0000151·100.154·x_hi) > 1, the minimum
  of [S D²/(2·.02510)²]⁵⁰ B³⁷ exceeds 1 (approximately 1.014668 in
  group 5, bin 15/64). This uses γ ≥ .37 and the first marginal
  radius being at least the later radius on that generator.
* In `global.tex:86–88` the tighter negative face bounds .01058235
  and .793065 do **not** follow by direct aggregation of the new
  paths. Group 0 bin 0 gives a radius floor .01055762036. Group 3
  bin 0 gives a charge about .7931566331 for R_w times the sup norm
  of h_r, using the product of the upper radius ratio with the
  upper U bound divided by exp(−τ). See `flow/sweep.cpp:249–255`
  and `flow/sweep.md` §1 for units. A compatible statement is
  **.01055762 < R_w/R_c < .04865819, R_w ‖h_r‖ < .79316,
  sup |Q| < .1087528**. This difference in available enclosures
  does not establish a violation by the true wave. The stronger
  derivative cap is mentioned in `threshold_proof.md:124–125` as an
  additional vertex check. Regularity already follows from bounded
  transport through the positive-radius face, and the dispersion
  argument uses the complete-cut bound .35. The revised constants
  suffice for that proof. The historical step and retry counts in
  the paper describe the earlier enclosures.

## Checks on the argument

1. **Actual orbit and resets.** `window/close_window.py:105–199`,
   `window/README.md` and `flow/shape.md:67–145` are essential.
   The residual must vanish through first order after correction
   to the actual background and variation, because an absolute
   error divided by t_j² would diverge at zero. The argument splits
   off the linear transient, uses n ≥ 44, then sixteen small returns
   from n−21 to n−5 to reach E < .00734. The angular displacement
   estimate belongs to the physical section, with both endpoint
   integrals in `positive.tex:151–155`. A bound on a fixed label
   alone would miss that displacement. `reset/handoff.py:66–145`
   prices four predecessor passages, the difference between the
   trial and true fourth powers, and the signed cut. The choice
   x = |t_(n−1)|/.0000151 accounts for the extra μ in the mass
   denominator. The positive exterior match is needed through
   n−4, before this final wave. The 288 positive paths each record a “miss”
   on the extra negative strip test. This means the boxes fail to
   certify that condition. Actual trajectories need not violate it.
   The tested paths start at the signed cut on the return from \(n-1\),
   strictly after the positive exterior launch at \(n-4\). There is
   no later use of these strips on the positive branch. All 112
   negative paths have zero misses. The fresh schedule uses 428
   positive retries and zero negative retries. A rejected iteration
   does not advance either input state.
2. **Continuum transport.** From the moments in `flow/sweep.md` §1,
   (R²N)_y = RW and (R(G−b))_y = 2R²LN²G, so d has the regular
   integral form there and reconstructing h fixes its axis constant
   by Dh = 0 at the axis. Backward feet stay in the initial segment.
   Differentiating the moments propagates each finite derivative
   by a linear estimate once the lower orders are bounded.
   In `flow/sweep.cpp:76–173,185–248` the signed linearization is
   taken before the absolute comparison. The closed incidence
   formula includes both neighbors at a knot. Non-strict tube
   inclusion is sufficient by applying the integral inequality to
   the positive part of the excess, with strict slack in the guard.
   Retries in `flow/late.py:43–74` only replace the state on success.
   `flow/collect.py:14–62` binds decompressed reset and terminal
   witnesses to the nodal data. This dependence on polynomial
   inputs is legitimate because defects and jumps are charged.
3. **Crossing.** `trapping/crossing.cpp:100–179,258–361` handles
   motion at fixed physical X by L δy = X δE − δR and uses the
   union of possible labels. The core integral and annular march
   use the same seam. The annular equations avoid division by the
   outgoing expansion. Positive H and J_z = −e < 0 let one move
   from a strictly negative stop to a first zero. There the mass
   is r/2. The signed null fluxes on the regular side give the
   lower bound for escaping cuts (`positive.tex:291–326`).
4. **Negative completion.** In `flow/sweep.cpp:240–247` the knot
   inequalities activate all incident strips. The four corner
   inequalities of `exterior/contact.py` apply with the strip
   bounds simultaneously. The divided differences are needed even
   at the edge. The contact proof on finite truncations preserves
   the prescribed exterior. For the subsequent barrier in
   `global.tex:120–216` and `negative_exterior.md:179–354`, shifting
   the radial variable by a positive ε separates first contact
   from the axis. The profile 4y/√(1+129y²) has square ≤ 8/65
   and endpoint above .35. The tail improvement in the cubic
   integral goes from decay exponent 1 to 7/3 and then 3. It
   uses compact initial h and continuation, beyond the mere
   numerical criterion on the core.
5. **Positive exterior.** Use `window_mass.md` and
   `exterior_transfer.md:108–245,272–405,468–531` with i = n−4,
   C = 3000 and V = 2·10¹⁷. Mixing in the older n−10 scales
   would change the travel and wedge constants. The moving
   boundary has slope below one, allowing a single outgoing
   interval in the projection estimate. The response in
   `exterior/mass.py` uses 2 C_W < 1, then a negative coefficient
   of the remaining square. The resulting refined bound Y < .009279
   closes the guard .011. The projection and averaging argument
   needs an integrable mass density tail, supplied by
   |q| ≤ C_p (1+log x)/x for each fixed p. Uniformity of C_p
   is unnecessary. The resulting conditional upper coefficient
   542124 uses the refined incident allowances.

## Limits of independence

The signed interval product in `trapping/interval.hpp:52–67`
partitions both signs. The order-eight exponential remainder after
division by 128 is bounded by (16/15)·16⁻⁹/9! < 2⁻⁵³. Logarithm
proposals are checked by exponentiation. The two new arithmetic
paths for transport and crossing share these primitives. They still
require the compiler to respect dynamic rounding and subnormals.
The large cutoff on d is harmless by d ≤ 2 sup G sup |N|² as in
`flow/sweep.md` §7. For the auxiliary zero and first passes the
corresponding maxima are printed by `flow/local.py` and absent
from the main receipt. [The arithmetic review](arithmetic.md)
gives an independent bound on this coefficient, and [replay.py](replay.py)
checks both auxiliary maxima in fresh logs and includes them in the
audit receipt. The reviewed route has no need for the old oscillatory
incoming ledger. Rechecking signed endpoints cannot by itself establish
the billions of cell inclusions behind them or validate a compiler.
