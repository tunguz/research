# Order-two connectivity for negative Λ

**15 December 2026.** With axes ordered, \(\Lambda=-1,\ c=1\) and
the endpoint slope ratio free, every angular level
\[
     0<K<K_2=\frac{197641728}{4750104241}
\]
has **exactly one open arc of each sign**. Both ends of each arc meet
the affine Kerr family at that level. There are no non-affine profiles
of order two at \(K\ge K_2\).

**Each signed order-two locus is path connected.** There is no
detached component. With the affine resonances included, the space
over positive levels is an open disk with the homogeneous profile at
its center. Reflection exchanges the two signs. The
[prescribed-slope count](../../../TWO_MOMENT.md)
retains its separate lower limit \(332173981728/7984925229121\).
These results use a written argument and interval arithmetic outside Lean.

## Proof by angular transport

At order two the two simple interior zeros of \(W=G_{xxx}/G\) imply
opposite **inward** signs at the axes. The ordered sign is the sign
at the first axis. Every profile can be shot from either end, and
[one passing derivative](../README.md#only-one-end-needs-to-pass-the-test)
at fixed \(K\) suffices. Thus proving regularity in one orientation
can address **both** ordered signs.

The test concerns the divided shooting equation \(F=I-3=0\).
A nonzero derivative along \(\ker dK\) gives a surface on which
\(K\) is a submersion. At the two affine marks below resonance
the bifurcation chart gives the same conclusion. Compactness on each
closed positive band then gives [transport preserving both marks](upper.md#angular-transport).
This carries the completed circle from the [order-two disk theorem](../../../TWO_MOMENT.md)
to every certified lower level. Removing its two marks gives the
two open arcs. In particular the transport applies to the **entire**
completed fiber. A further component could not disappear inside a
compact band of regular levels.

For any two profiles of the same sign choose a closed interval in
\((0,K_2)\) containing both levels. Transport the first to the level
of the second, then join them within their common open arc. For the
completed space choose a vector field with \(dK(X)=1\), tangent to
the two marked curves below \(K_2\). Local choices can be patched
by a partition of unity. Compactness on closed positive bands gives
a flow between any two strictly positive levels below resonance.
This attaches a cylinder to the boundary of the upper closed disk,
giving the stated open disk. No limiting profile at \(K=0\) is needed.

| Angular band | Starting end | Argument |
|---|---|---|
| \(1/64\le K<K_2\) | Positive inward \(W\) | [Upper proof](upper.md) and [return estimates](upper_cone.md) |
| \(1/128\le K\le1/64\) | Positive inward \(W\) | [Necessary conditions](positive.md) and [960 square retests](continuation.md) |
| \(1/256\le K\le1/128\) | Negative inward \(W\) | [Decreasing warp estimates](continuation.md) and [large initial warp](neg_high_free.md), together covering all \(128^2\) squares |
| \(0<K\le1/256\) | End selected by central flux | [Negative inward case](axis.md) with both supplements, [positive inward case](pos_flux.md) with the [first-zero comparison](pinch.md) |

## Small positive levels

For \(0<K\le1/256\), choose the end by the
[central flux](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum).
The sign at this end can differ from the ordered sign. Normalize
its inward \(Q\)-slope to one. Write
\[
 g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad
 w=p+D,\quad q=D/w,\qquad K=2gq(1-q)w^2.
\]

* **Negative inward \(W\).** All 14,336 squares pass. The
  [original sweep](axis.md), including its [opposite-end comparison](bridge.md),
  settled 14,270. Of the remaining 66, the [lower supplement](neg_low.md)
  settles 18 using bounds at the other axis and the [upper supplement](neg_high.md)
  settles 48 by direct integration. The supplements together
  account for 5,771,338 terminal boxes.
* **Positive inward \(W\).** A simultaneous failure requires
  \(g<1/4,\ q<2/3\) by the [positive-end proof](positive.md).
  The [flux-selected calculation](pos_flux.md) covers this region
  with 2,752 initial squares. It covers 2,748 in full and the
  part \(g\ge1/4096\) in [four others](pos_flux_open.txt).
  One useful comparison follows the second zero of \(W\) from
  the left, which is the first from the right. The
  [reverse integration](neg_low_reverse.md) bounds the opposite
  warp there and the [right-end calculation](pos_flux_right.md)
  determines two variation signs.
* **Last four subregions.** Here \(g<1/4096\) and
  \(50\le128q\le54\). The earlier bounds give \(K/g<10/29\),
  hence \(0<K<1/8192\). In addition to the second-zero test,
  [compare across the first zero](pinch.md). A positive quadratic
  form on the left must remain positive along the corresponding
  variation, while the [opposite-end calculation](neg_low_first.md)
  forces a negative value on the middle segment. This rules out
  joint failure of the two derivative tests. All 128 smaller rectangles
  pass, with 84,311 first-zero and 2,409,921 second-zero comparisons.
  These counts describe interval decisions and carry no multiplicity
  information about solutions.

## Reproduce the checks

From PC-3461 with Python assertions enabled, SymPy and python-flint,
use the [combined driver](connectivity.py) to check the constants,
parameter covers, saved totals and overlaps of the angular bands.
The other commands check and query the angular calculator.

~~~sh
python3 -B research/detached/order_two/connectivity.py --records-only
python3 -B adjacent_caps.py
python3 -B verify_angular_orders.py
python3 -B angular_orders.py 1/1000000 --order 2
~~~

For a **full replay**, including the [upper disk](../../../TWO_MOMENT.md#replay),
use Clang with C++20 support and run

~~~sh
python3 -B research/detached/order_two/connectivity.py --jobs 8
~~~

This compiles the solvers and repeats the adaptive integrations. The
records-only command does neither. The calculations here used Python
3.9.6, SymPy 1.14.0, python-flint 0.6.0 and Apple Clang 21 on arm64.
Some early estimates choose the direction of a subdivision or a tilt.
The exact subdivision counts can depend on the compiler and platform.
A discrepancy stops the replay for inspection.

For a partial replay, replace
<code>connectivity.py</code> with <code>upper.py</code>,
<code>positive.py</code>, <code>continuation.py</code>,
<code>axis.py</code>, <code>neg_low.py</code>, <code>neg_high.py</code>
or <code>pinch.py</code>. The axis driver includes the bridge,
continuation includes the large-warp calculation, and pinch includes
pos_flux and all associated opposite-end checks. The
[arithmetic assumptions](../positive_orders/README.md#3-interval-cover-and-arithmetic),
the new estimates and the angular transport argument are outside Lean.

## Verification on 15 December

All seven drivers passed their record checks. The adaptive runs that
produced the new records were followed by fresh integrations of all
66 negative-end supplement squares, all 128 final positive-end
rectangles and all 46 opposite-end panels for the first-zero test.
The replays matched the saved subdivisions and counts. The upper
disk verifier reproduced [its earlier output](../../../two_moment_replay.txt).
Other sweeps received selected replays. A second complete run of
every integration in the combined driver has not been performed.
