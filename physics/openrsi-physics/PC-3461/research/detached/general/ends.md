# Complete derivative signs on the three limiting curves

The three slope offsets in the [small angular test](tilt_zero.md)
have **one critical point between them**. It is a nondegenerate
minimum on B. This removes the last large-order obstruction to
excluding local maxima of the modified comparison. It also gives
unique C–C profiles at prescribed slope ratio and high order.

These results use written proofs and interval calculations outside
Lean. They give neither a numerical order threshold nor an exclusion
of every finite-order maximum.

## 1. Derivative theorem

Use the unit inward jets \(g,P_0,D_0\) and \(K=2gP_0D_0\).
On each open row below the other two jets have the indicated ratio
and the radius is chosen so the cap tends to \(E_+\). This choice
exists, is unique and depends analytically on the ratio by the
[face theorem](../../../TAIL_FACES.md). Use the limiting log slope
offset from the [one-sided matching problem](../../../DETACHED_CONNECTIVITY.md#8-positive-angular-constants-and-uniform-counts-in-the-middle-strip).
Its derivative is given by the [scale and phase formula](tilt_tail.md#2-from-the-two-complex-coordinates-to-the-offset).
In particular every derivative below includes the change of radius.

| Curve | Parameter | Complete sign of the derivative |
|---|---|---|
| \(B_{\rm B}\) with \(P_0=0\) | \(t=D_0/g>0\) | Negative before \(t_*\), zero at \(t_*\), positive after \(t_*\) |
| \(B_+\) with \(g=0\) | \(0<t=D_0/(2P_0)<1\) | Strictly negative |
| \(B_-\) with \(g=0\) | \(1<t=D_0/(2P_0)<\infty\) | Strictly positive |

Here
\[
 \frac{7337}{2048}<t_*<\frac{7339}{2048},\qquad
 B_{\rm B}''(t_*)>\frac1{50}.
\]
The exceptional ray \(t=1\) of C has **no** \(E_+\) cap.
At both sides of the puncture the quantitative result is
\[
       (t-1)B_\pm'(t)>\frac1{10}
                    \qquad (0<|t-1|\le2^{-20}).
\]
Thus the offset diverges to \(-\infty\) at least logarithmically
there. Each C offset is an analytic diffeomorphism onto the real
line. The B offset increases to \(+\infty\) at both ends when
moving away from its minimum.

In fact the C result admits one uniform lower bound, including
the two ends at the puncture and both vertex ends. Set
\(u=\log((t-1)^2/t)\) on either C row. Then
\[
  \boxed{\quad \frac{dB_\pm}{du}
    =\frac{t(t-1)}{t+1}B_\pm'(t)>\frac1{21}.\quad}
\]
In particular for any two parameters on the same C row,
\(|u_2-u_1|\le21|B_\pm(t_2)-B_\pm(t_1)|\).
This estimate concerns the limiting offsets.

### Proof and coverage

The [central calculation](tilt_offset.md) proves the B signs on
\([2^{-10},7/2]\) and \([15/4,2^8]\), strict convexity between
these intervals, and the signs at the two rational endpoints of
the bracket. Its C intervals are \([2^{-10},7/8]\) and
\([9/8,2^6]\). The following two pairs of results cover all
remaining points.

* Near \(t=1\) the [finite calculation](ends_bridge.md) covers
  \(2^{-20}\le|t-1|\le1/8\). It subtracts the affine cap at
  the same radius before estimating the small oscillation.
  The [long passage estimate](ends_double.md) covers
  \(0<|t-1|\le2^{-20}\). It subtracts the oscillation itself
  from its first variation. A small offset derivative would then
  force the relative derivative of a positive angular integral to
  exceed \(0.5\), while the incoming data bound the same quantity
  by \(0.013\). This argument allows arbitrarily long passages
  between the two equilibria.
* At each vertex put \(\eta=t\) at zero or \(\eta=1/t\) at
  infinity. The [finite extension](ends_passage.md) uses the
  angular flux to evaluate the small variable \(L\) without
  cancellation. The [vertex argument](ends_vertex.md) solves
  a boundary problem in \(\log L\) for every passage duration
  and proves \(1/2<-dB_i/d\log\eta<2\). The four intervals overlap
  as shown below. This last estimate also gives divergence to
  \(+\infty\) at the vertices.

| End | Finite extension in \(\eta\) | Arbitrary duration in \(\eta\) |
|---|---|---|
| B at zero | \([2^{-22},2^{-10}]\) | \((0,2^{-19}]\) |
| C\(_+\) at zero | \([2^{-22},2^{-10}]\) | \((0,2^{-21}]\) |
| B at infinity | \([2^{-22},2^{-8}]\) | \((0,2^{-17}]\) |
| C\(_-\) at infinity | \([2^{-22},2^{-6}]\) | \((0,2^{-19}]\) |

The uniqueness on each ray identifies all overlapping solutions.
Different local phase lifts change only additive constants.
For the uniform bound, on the finite covers the
[shared verifier](tilt_offset.cpp) forms the interval
\(s(s-1)B_s/(s+1)\) *after* including the derivative error from
the Cauchy estimate. Here \(s=t\) or \(s=1/t\), both giving the
same result because \(u(1/t)=u(t)\). Every accepted C interval
must have lower bound greater than \(1/21\). In the analytic
puncture estimate use \(t/(1+t)\ge(1-2^{-20})/(2-2^{-20})\)
and multiply by \(1/10\). At the two C vertices use
\((1-\eta)/(1+\eta)\ge(1-2^{-19})/(1+2^{-19})\) and multiply
by \(1/2\). Both products exceed \(1/21\). The Lipschitz
estimate follows by integrating in \(u\).

## 2. Consequences for the modified comparison

Let \(h=k_R/(k_L+k_R)\), \(a=1-h\), \(r=\log(h/a)\).
On the non-affine interior with ordered axes take
\[
 F_1=\tfrac23\left(\log K-\sqrt2\log K_{\rm aff}-\log(ah)\right).
\]
Local extrema here refer to the full matching surface, allowing
variation of \(K\).

1. **A common interval at zero.** There is a \(\kappa>0\) such
   that no order has an interior local maximum in \(0<K<\kappa\).
   Otherwise [the small angular reduction](tilt_zero.md) gives a
   critical point on one of the three curves with second derivative
   nonpositive. Section 1 excludes this.
2. **All angular levels at high order.** There is an \(n_0\)
   such that no \(n\ge n_0\) has any interior local maximum.
   Indeed, the [upper limit](tilt_top.md) and
   [compact angular bands](hessian_tilt.md#3-a-compact-angular-band)
   force any sequence of maxima with orders tending to infinity
   to have \(K\to0\), which item 1 precludes. The
   [attainment argument](hessian_tilt.md#1-why-this-is-still-a-test-for-detachment)
   therefore excludes detached components at sufficiently high
   orders by this comparison. High-order connectivity already
   has a [separate derivative proof](curvature_extremes.md).
3. **The small-\(K\) stationary points.** For sufficiently large
   \(n\) and in a common sufficiently small angular interval, the
   only stationary points are two nondegenerate saddles exchanged
   by reflection. More precisely there is one in \(r\ge0\), on the
   negative left sign with \(r>0\), and its reflection. At that
   positive-ratio saddle,
   \[
    \frac{K}{a}\longrightarrow\frac{1+\sqrt2}{16},\qquad
    a\exp\left(\frac{2\pi(n+1)}{\sqrt{15}}\right)
               \longrightarrow e^{-B_{\rm B}(t_*)}.
   \]

For item 3, consider any sequence of stationary points with
\(n\to\infty,\ K\to0\) and orient by \(r\ge0\). The
[vertex estimate](hessian_tilt.md#2-exclusion-at-all-three-vertices)
and [two long sides](tilt_zero.md#1-two-long-sides) exclude
stationarity in both unbounded-offset alternatives. In the bounded
case [equation (6)](tilt_zero.md#2-bounded-offsets) excludes row A
already by stationarity and forces \(K=O(a)\) on B and C.
The [scaled expansion (7)](tilt_zero.md#3-the-limiting-hessian-and-the-one-dimensional-test)
then forces a critical point of the corresponding offset, before
any use of a second variation. The only possibility is \(t_*\)
on B. The limit in \(z=\log(K/a)\) is
\(\log((1+\sqrt2)/16)\), with strictly negative second derivative
in \(z\) and strictly positive second derivative in \(t\).
The same expansion gives a unique nearby saddle for every sufficiently
large order. These saddles have \(K\to0\). Any extra stationary
points for arbitrarily large orders and arbitrarily small \(K\)
would contradict the local uniqueness along a subsequence.
This proves the rectangular assertion after shrinking the interval
and increasing the order cutoff.

These are existential statements. The proof leaves open interior
maxima at the remaining finite orders and whether there is any
detached component there. A maximum on its own would not establish
detachment.

## 3. Consequences for counts at prescribed slope ratio

**On the C–C boundary at \(K=0\)**, for every sufficiently large
order and either ordered sign there is exactly one profile at
every \(r\in\mathbb R\). The ratio has no critical point.
Indeed the [high-order line theorem](../../../DETACHED_CONNECTIVITY.md#6-complete-connectivity-of-the-boundary-problem-at-high-order)
gives a smooth line with both infinite ends. Along any sequence of
putative critical points of increasing orders, reflect if needed.
If \(r-2\pi(n+1)/\sqrt{15}\) diverges in either direction, the
two-sided inverse or the vertex derivative in that proof rules
out a critical point. Otherwise pass to bounded offsets along a
subsequence. The [exact C–C charts](../../../DETACHED_CONNECTIVITY.md#7-uniform-bounds-and-a-one-variable-transition-test-on-cc)
converge in \(C^1\) on compact subintervals and capture every
profile there, contradicting the two strict C signs. A function
on this line without a critical point and with the two stated
ends takes each real value once.

**For positive \(K\)**, fix any bounded offset window
\(|w|\le C\), with \(r\ge0,\ w=r-(n+1)d(K)\) as in the
[middle strip theorem](../../../DETACHED_CONNECTIVITY.md#8-positive-angular-constants-and-uniform-counts-in-the-middle-strip).
For all sufficiently high orders and all sufficiently small \(K>0\)
each C row contributes one regular solution throughout the window.
There is an exact B minimum \(w_{\rm B}(n,K)\) with
\[
 w_{\rm B}(n,K)=B_{\rm B}(t_*)+O(K+e^{-cn}),\qquad c>0 .
\]
The B contribution, all of negative left sign, is zero below this
level, one at the level and two above it, counting distinct profiles.

To see this, enlarge the window to include \(B_{\rm B}(t_*)\)
in its interior. Choose compact intervals containing all limiting
preimages with endpoints mapping strictly outside the window.
The cited theorem gives exhaustion by exact charts and convergence
in \(C^2\) on such intervals. Thus on each C interval the derivative
keeps its sign. On B it keeps its sign away from a small neighborhood
of the minimum, where strict convexity persists. The critical
value estimate follows by minimizing the uniform value approximation.
This also covers offsets depending on \(n,K\) arbitrarily close to
the minimum. The counts in this paragraph omit the A contribution.
The positive-\(K\) transition diagram still requires that separate
row and further work at finite orders.

## Replay

Run from the problem directory with Python, SymPy and a C++20
compiler supporting strict floating point. The numerical checks
assume binary64 under the conditions in the linked proof notes.

~~~sh
python3 -B research/detached/general/ends.py --jobs 8
~~~

The [driver](ends.py) checks the rational interval joins and runs
five verifiers. The three continuous finite covers use 4,602
central intervals, 1,728 vertex extensions and 3,064 intervals
near the puncture, totaling **9,394**. The two remaining verifiers
supply the finite chart bounds and numerical inequalities in the
unbounded-duration arguments. The differential equations, invariant
bounds, contraction and matching arguments in the notes remain
mathematical proofs to be read with the computations.
