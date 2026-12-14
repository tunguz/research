# Order seven at zero angular constant, partial interval tests

**Subsequent resolution.** The [two-sided count](CC_TWELVE_ZEROS.md)
settles the entire order-seven C–C regularity problem and
the diagram for sufficiently small positive angular constants.
The earlier probes below are retained for reproducibility.

The [order-seven experiment](cc_order_seven.cpp) tested
transversality at a minimizing endpoint. It did **not** complete
the order-seven C–C locus or the small positive angular diagram.
The subsequent [energy proof](CC_ENERGY.md) covers all orders
through \(255/256\), including every inconclusive sector of this
experiment below the cutoff. The [fixed-order bound](CC_ENERGY.md#3-an-explicit-distance-from-the-affine-corner-at-fixed-order)
also excludes \(f\ge8999/9000\) at order seven.

Use the notation of [the order-five proof](CC_ORDER_FIVE.md).
Here again the two inward signs agree. The minimizing left
coordinate is \(f=\theta/2\) in pair 4 and \(f=2\theta\) in
pair 5. As in [the all-order calculation](CC_MINIMUM.md),
take \(r\in[0,8]\) or \([0,64]\) respectively. Each row of
[the trial log](cc_order_seven_trials.txt) uses
\(f\in[i/256,(i+1)/256]\). The fields are the outcome, pair,
index \(i\), denominator of \(\theta\), boxes visited, successful
propagations, phase exclusions on accepted boxes and trial steps.
Of the 31 sectors attempted, 15 passed and 16 exceeded the
100-million-step budget. The remaining 33 sectors were skipped.

For every **PASS** row the matching residual has nonzero radial
derivative at any actual order-seven C–C match satisfying these
conditions. Thus \(f_L\) is a regular local coordinate there.
A failed or absent row gives no information about existence,
nonexistence or regularity. In particular a computation that
uses up its step budget is inconclusive.

## Why a successful sector suffices

The radial covers, derivative and terminal gates are as in
[the minimizing-endpoint proof](CC_MINIMUM.md#2-two-sheared-rectangles-and-the-long-passage).
Both comparisons for \(H\) in (3) there apply. The code retains
the lower test on \(L\) in pair 4 and the upper test in pair 5.
Dropping the other inequality weakens exclusion only.

For the order-specific tests count alternating strict samples
of \(H\), beginning opposite its initial sign. Eight changes are
impossible. After seven, the signs of \(A,Z\) and the tests on
\(L\) are exactly those [after five at order five](CC_ORDER_FIVE.md#1-the-last-zero-and-the-terminal-tests).
That argument uses the parity and the last interval only. It also
gives the sharper upper bound on \(H\) in pair 5 after the last
zero, and shows that \(p>0\) can occur only before the last zero.
No sampled sign is counted when the interval contains zero.

Use the six rates and the correction of
[the order-six proof](CC_ORDER_SIX.md#2-correcting-the-angular-increment).
At a cut with \(p>0,R>-.62\), the accumulated score on consecutive
qualifying completed steps forces at least seven preceding zeros if
the score reaches 9000. Indeed the starting \(R\) was at most .20
and the angle increase is bounded below by
\[
     9000/400-.821/(2\cdot24/25)>7\cdot22/7>7\pi .
\]
This is incompatible with the location of the last zero.
All accepted sectors in the trial log had zero phase exclusions.

## Replay

Run `python3 -B cc_minimum_extension.py --seven` to rebuild and
compare the successful probes. The [driver](cc_minimum_extension.py)
checks the sources, phase arithmetic and expected set of successful
probes. The same strict floating-point requirements as in
[the all-order proof](CC_MINIMUM.md) apply. To investigate an
inconclusive row, compile `cc_order_seven.cpp` with those flags and
supply its three integer inputs, for example `4 245 128`. The later
two-sided count also covers \(255/256<f<8999/9000\).
