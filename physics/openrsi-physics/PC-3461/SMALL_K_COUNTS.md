# The first signed fibers at small angular constant

Set \(\Lambda=-1,\ c=1\) and count interior zeros of \(W=G'''/G\).
Use the sign of the mode at the left axis. An order-\(n\) resonance
is included only when stated. All intervals and circles below count
ordered axes unless a quotient is specified.

## Exact small-level diagram

For some \(\delta>0\) the following table holds **at every fixed**
\(0<K<\delta\). This is a deduction from the computer-assisted
[two-simple-axis theorem](SIMPLE_RAYS.md) and the prior results
linked below. The value of \(\delta\) is existential.

| Order and sign | Non-affine fiber | With its two resonances |
|---|---|---|
| 0, negative | one open interval | one closed interval |
| 0, positive | one open interval | one closed interval |
| 0, both signs | two open intervals | one circle |
| 1, negative | one open interval | one closed interval |

The projection to \(K\) is regular in these regions on the
additional sheet. In particular the signed non-affine sets over
this strip are connected. At order zero reflection exchanges the
intervals. At order one it acts on the negative interval by an
involution interchanging the ends with exactly one fixed point.
There is no conclusion here for positive order-one solutions.

### Why the local results exhaust the entire fiber

Take either sign at order zero, or the negative sign at order one.
Adjoin the two resonances to that signed fiber, calling the result
\(F_K\). It is compact and contains an interval between the two
resonances by [fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
Near each resonance, \(F_K\) has just one regular half-arc.

We show that for all small \(K\), every point of \(F_K\) is regular
as a point on the signed sheet over \(K\), allowing a boundary at
the resonances, and is connected **at the same value of \(K\)** to
a resonance. If either conclusion fails, choose violating points
along \(K_j\downarrow0\). Pass to one of the following limits
using [fixed-order compactness at zero](ADS_COMPONENTS.md).

1. **Degenerating slope.** After choosing the smaller slope first,
   the points eventually lie in a
   [passage chart](SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio).
   There \(K=\Omega^2\epsilon^2(1-\rho^2)\), with
   \(\epsilon>0,\ |\rho|<1\), so \(K\) is regular. The entire
   local switching arc belongs to every path of that sign joining
   the two resonances at this \(K\), by
   [the crossing argument](SLOPE_ARCS.md#3-connection-to-kerr).
2. **Comparable slopes and \(L=0\) in the limiting interior.**
   The [exceptional sector](ADS_COMPONENTS.md#5-local-attachment-at-both-exceptional-profiles)
   is a regular positive quadrant in saddle coordinates.
   Every sufficiently small fixed positive level in a small disk
   there is one regular arc. At order zero the unique separating
   crossing on the relevant side is on this arc. At order one
   the unique even solution of negative sign lies on the arc and
   in the component joining the resonances. Both assertions follow
   from [the sector attachment proof](ADS_COMPONENTS.md#6-which-components-contain-these-two-sectors).
   Thus the selected points are connected to a resonance in
   \(F_{K_j}\).
3. **Comparable slopes and \(L>0\) in the limiting interior.**
   At least one end must be C. Two C ends are excluded for these
   orders and signs by [the interlacing and moment argument](SIMPLE_ENDS.md).
   At an affine limit the two ends have types A and C. Indeed
   an affine warp function vanishing at both ends would be zero.
   Orient so that the other end is A or B and C is on the right.
   The [finite-end graphs](SIMPLE_RAYS.md#6-counting-and-continuing-the-roots)
   give coordinates \((q,K)\) near the limit. This proves
   regularity. In A, the entire compact segment in \(q\) from
   the limiting value to the resonance persists for every small
   positive \(K\). Include a neighborhood of \(q=1\) in the
   segment, using the divided chart and stopping at the perturbed
   resonance. If the limiting point is itself a resonance the
   local chart alone suffices. In B follow a compact segment to
   a small fixed \(q>0\) inside the type-0 passage chart.
   This chart is open at each of its closed sides relative to the
   space with \(K\ge0\) at fixed small \(\epsilon>0\).
   The deformed segment therefore meets the switching arc in
   case 1. In either case the continuation kept \(K\) fixed.
   Reflection permutes the order-zero signs and preserves the
   order-one signs, so the original sign is recovered.

This rules out a violating sequence. Thus \(F_K\) is a connected
compact one-manifold with exactly two boundary points, hence a
closed interval. The two order-zero intervals meet only at their
two ends, giving the circle. The same local submersion argument,
including the resonance boundaries, gives a product over every
compact subinterval of the strip by lifting \(\partial_K\)
tangentially to the boundary. Properness on compact strips follows
from positive-level compactness. This proves the signed connectivity
statement and the description of reflection.

### Lens quotients and possible detached components

Delete the resonances. Up to local isometry the order-zero answer
is one open interval. The negative order-one answer is one half-open
interval, including the even profile. At fixed lens order \(m\), use
all unit labels \(q\bmod m\) and [simultaneous inversion under axis
exchange](GLOBAL_VERIFICATION.md). Let \(s(m)\) count self-inverse
units. At order zero there are \(\varphi(m)\) open intervals. At
order one of negative sign there are
\((\varphi(m)-s(m))/2\) open intervals and \(s(m)\) half-open
intervals. Indeed two labels exchanged by inversion contribute
one copy before taking a reflection quotient, and a fixed label
contributes the quotient by reflection.

In the three signed cases of the table, every putative component
whose closure misses Kerr must be **compact in the regular
non-affine locus**. It is bounded away from zero by the table,
and from \(K_*=32/729\) by the [order bound](lean/OrderCeiling.lean).
Any limit on this compact strip has the same order after adjoining
resonances. The [separation theorem](lean/CatalogResidual.lean)
rules out a Kerr limit, and components are closed in the remaining
locus. This leaves the [compact-component obstruction](ADS_ISOLAS.md)
as a necessary test. Nothing here rules out a compact component.

## A separate monotonicity law on B to C

The B-to-C curve at \(K=0\) has an additional global coordinate.
Use unit-slope jets \((g_i,p_i,D_i)\) separately at each axis.
Put \(q=D_L/g_L\) in B and
\[
           I_R=p_R D_R^2,\qquad \beta=k_R/k_L.
\]
Along every such curve, at **every** order,
\[
             \frac{d\log I_R}{d\log q}=-\frac{1}{\beta}<0 .       \tag{1}
\]
In particular prescribing \(I_R\) gives at most one B-to-C
solution of that order.

To prove (1), work on the analytic positive collar and fix \(K\).
The endpoint potential is \(U=2\log g+\log p\) and \(K=2gpD\).
Exactly, before taking the limit,
\[
 U_L=\log(K/2)-\log q,\qquad U_R=2\log(K/2)-\log I_R .
\]
Apply [the endpoint variation](ADS_VARIATION.md) at fixed \(K\),
namely \(dU_L+\beta\,dU_R=0\), and then take the limit in
the regular \((q,K)\) chart. Both quantities being differentiated
stay strictly positive. This also proves the same strict sign
on compact parts of the positive collar.

There is a resulting comparison across orders. Let \(I_j\) be
the value \(pD^2\) at the simple end of the
[unique exterior of order \(j\)](EXTERIOR_COUNT.md), with jets
in unit slope. Then the range on B to C at order \(n\) is
\[
               \begin{cases}
               (0,I_n) & n=0,1,\\
               (I_{n-2},I_n) & n\ge2 .
               \end{cases}                                      \tag{2}
\]
In particular \(I_n>I_{n-2}\) for all \(n\ge2\).
For \(q\downarrow0\) the pure \(g\) limit is the type-0 passage
to exterior \(n\), as in the finite-end proof. For \(q\to\infty\)
the first jet tends on subsequences to a pure \(D\) jet by the
uniform jet bounds and exclusion of triple vanishing. These
compactness statements also follow by approximating each point
by its positive collar, taking errors in the two nonzero jets
small relative to those jets. The B-to-C length \(h\) in unit
first slope satisfies \(h=2\beta+1/2\) and \(h\ge1\) since
\(Q(x_L+t)\ge t(1-t)\). Thus only the first slope can degenerate.
The [vertex alternatives](RAY_BOUNDARY.md#3-all-three-vertices)
give type 2 and exterior \(n-2\) if \(n\ge2\). At orders zero
and one the limit is exceptional, so the opposite jet is pure
and \(p_R D_R^2\to0\). This proves both endpoints in (2).
For \(n\ge2\), integration of (1) gives the convergent sum rule
\[
             \log(I_n/I_{n-2})=\int_0^\infty
                              \frac{dq}{q\,\beta(q)} .
\]
The strict inequality and the integral compare limiting exterior
data. They do not specify an intermediate positive transition level.

## Asymptotic value of the integral

In fact the right-end invariant approaches \(1/16\) from below,
and the two parity sequences have the **same leading deficit**.
Put \(d_0=2\pi/\sqrt{15}\), \(a_n=(n+1)d_0\). Let \(\beta_n(q)\)
denote the right slope in (1). Define \(R_B(q)\) as the limiting
log slope offset on the unique B cap of ratio \(q\) from
[the face theorem](TAIL_FACES.md), using the divided mode convention
of [the one-sided test](TAIL_ZERO.md#analytic-one-sided-test-on-a-face).
Then
\[
     C_B=\int_0^\infty e^{-R_B(q)}\,\frac{dq}{q}\in(0,\infty),
 \qquad
 \log\frac{1}{16 I_n}
      \sim\frac{C_B}{e^{2d_0}-1}e^{-a_n}.                      \tag{3}
\]
In particular \(I_{n+1}>I_n\) for all sufficiently large \(n\).

First, the right unit-slope jets of exteriors tend to those of
[the double end](TAIL_EXTERIORS.md#1-matching-from-the-limiting-connection) by the long
exterior argument. They are \(p=1/4,\ D=1/2\) in the limit.
Hence \(I_n\to1/16\), and the strict two-step inequality implies
\(I_n<1/16\) for every \(n\).

For \(q\) in a compact subinterval of \((0,\infty)\), §2 of
[the ray boundary proof](RAY_BOUNDARY.md#2-the-open-edges) and
the corresponding slope formula give
\[
              \log\beta_n(q)=a_n+R_B(q)+o(1)
\]
uniformly. This is the value at the edge \(K=0\), obtained by
continuity from the positive collar at each fixed order. The
one-sided units and the limiting cap depend continuously on the
ratio, so the convergence is uniform on compact subintervals.

At either extreme of \(q\) we need a uniform integrable majorant.
For a sequence \(n\to\infty\) with \(q\to0\) or \(q\to\infty\),
the first direction tends respectively to the \(g\) or \(D\)
vertex. The [vertex chart](RAY_BOUNDARY.md#3-all-three-vertices)
applies with \(\alpha=0\) or 2 respectively. On the B side its
\(\epsilon\) is a positive fixed multiple of
\(\theta^{3/2}\min(q,1/q)\), where \(\theta\) is the active jet.
Use the [uniform scale formula (8)](TAIL_EXTERIORS.md#the-incoming-scale)
to obtain
\[
        \log\beta_n(q)=a_{n-\alpha}-\log\epsilon+O(1).
\]
For precision about taking the edge value, approximate each such
boundary point by a point in its positive collar with the same
ratio \(D/g\). Take \(K\) so small that \(nK\to0\), that the
log slope changes by \(o(1)\), and that the vanishing jet \(p\)
is \(o(\min(g,D))\). This is possible separately at each member
of the sequence. Then \(a_{n-\alpha}(K)-a_{n-\alpha}(0)=o(1)\)
and \(\epsilon\) has the same asymptotic size as on the side.
The same approximation justifies use of the one-sided matching
equation on the compact subintervals.

It follows by contradiction along sequences that, for all large
\(n\), \(e^{a_n}/\beta_n(q)\le C\min(q,1/q)\) on the entire
positive axis. This majorant is integrable against \(dq/q\).
Dominated convergence in (1)–(2) now gives
\[
        \log(I_n/I_{n-2})\sim C_B e^{-a_n}.
\]
Sum from \(n+2\) in steps of two. The relative error is uniformly
small on each sufficiently late tail, so the geometric sum gives
(3). Taking consecutive ratios of the deficits proves the final
strict inequality.
