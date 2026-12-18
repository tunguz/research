# Confining a possible detached component at order zero

**Computer-assisted result.** Orient a non-affine order-zero profile so
that its inward initial \(W=G'''/G\) is positive. A detached component
can contain only profiles satisfying all four strict inequalities
\[
 \boxed{\quad 0<g<1/128,\qquad
       44/128<q<58/128,\qquad
       24/32<w<27/32,\qquad
       0<K<729/262144.\quad}                                      \tag{1}
\]
Here \(g\) is the first-axis warp, \(q=D/(p+D)\), \(w=p+D\),
\(K=2gq(1-q)w^2\) in the unit inward slope normalization. This
uses the [extra peak exclusion](zero_peak.md) on a single corner
of the parameter square. The result is outside Lean.

The radial test alone leaves a region around \(q\simeq .4\) where
returns become sensitive as \(g\) decreases. The [two derivative
tests](zero_ridge.md) exclude detachment in (1). See the
[complete order-zero proof](../../ORDER_ZERO_CONNECTIVITY.md) for
angular regularity on the full domain.

## Orientation and compact slices

At order zero \(W\) has constant nonzero sign and inward reversal
changes it. Thus exactly one ordered presentation has
\(d_0=D-2(1-g)(p-g)<0\), since \(W(0)=-10d_0/3\). Then
\(p>g\), so \(g<1/2\) by [the energy bound](../../FIXED_AXIS.md#2-locating-the-high-orders)
\(g^2p\le1/8\). Also \(D<2p\), whence \(q<2/3\),
and the [axis bound](../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
\(3p/16\le1\) gives \(w<16\).

The [verifier](zero_divided.cpp) proves \(F_w\ne0\) at all these
matches whenever **any** of
\[
          g\ge 1/128,\quad q\le44/128,\quad q\ge58/128              \tag{2}
\]
holds. Here \(F=I-1\) is the [analytic divided shot](../../UNIFORM_SHOT.md).
We use two different consequences of [fixed-warp properness](../../AXIS_PARITY.md).

* If a detached component has a point with \(g\ge1/128\), take its
  compact slice at this fixed \(g\). At a maximum of \(q\) the
  implicit function theorem in \(w\) gives points on this component
  at the same \(g\) and larger \(q\), a contradiction.
* If there is a detached point with \(q\) in either of the other
  ranges of (2), fix this \(q\) and let \(g_0>0\) be its initial
  warp. Projection of the completed order onto \((g,q)\) is proper
  over the compact segment \([g_0,1/2]\times\{q\}\).
  The detached component is closed in that order and its sign is
  constant. It therefore achieves a maximum of \(g\) on this slice.
  At that maximum \(g<1/2\) and \(F_w\ne0\), impossible by the same
  argument with \(g,q\) exchanged.

Thus even if the projection has folds in the remaining region,
no detached point can be in (2). Over the remaining rectangle the
separate bracket computation excludes *all* such order-zero matches
outside \(24/32<w<27/32\), including at the two endpoints.
Finally \(q(1-q)\le1/4\) gives the stated upper bound on \(K\).

## Dividing through the affine locus

The state, tangent machinery and [rounding argument](zero_interval.md#cover-and-arithmetic)
are those of the first order-zero verifier with the following changes.
Use \(\widehat u=u/d_0,\widehat v=v/d_0\) as unknowns. Keep \(d_0\)
as a constant Taylor variable with its own three input coefficients,
value and tangent errors. Compute the divided germ **directly**
with initial \(\tilde d=1,\tilde e=-10/3\) and
\(H a_t=Ca+d_0\tilde d\). This is exactly the normalized germ in
the contraction proof. Its coefficient and derivative tail bounds
are at most the previously allowed ones. There is no floating-point
division by an enclosure containing zero.

The only changed middle equation is \(A'=rA/2+d_0\widehat u\).
Both the Taylor recurrence and the positive majorant include the
constant multiplier. For a state and tangent error \(e_u,e_\delta\),
the added bounds in the \(A\) row are
\[
       |d_0|e_u,\qquad |d_0|e_\delta+|\delta d_0|e_u .
\]
The code computes the direction \(\delta=w\partial_w/16\)
with \(g,q\) fixed, so
\(\delta d_0=(D-2(1-g)p)/16\).
Require \(\widehat v>0\) along any order-zero match, since \(W>0\)
and \(d_0<0\). On the right cap use
\(h=b\widehat v/\widehat u\), \(b=-r\), and the **physical**
\(d=b^2d_0\widehat u\). For the fixed-section variations use
\[
 \delta d=b^2(d_0\delta\widehat u+\widehat u\,\delta d_0).
\]
Consequently the [right-end cone](zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
again gives the sufficient test
\[
 b\,\delta\widehat v-h\,\delta\widehat u+
 12|\widehat u|\max(|\delta G|,|\delta a|/8,|\delta d|/20)<0 .
\]
Here the first variations include the section-time correction.
Vanishing of \(F_w\) would give a regular right variation to first
order. Since \(d_0\ne0\) at the match, using the divided mode in
the angle equation and the physical triple in the local inverse
preserves that implication. All interval estimates are conditional
on being an order-zero solution with \(d_0<0\). A box that straddles
zero curvature may therefore be accepted. No conclusion about
ordinary affine solutions is inferred.

## Reproduction

Each row gives first the four **integer** endpoints of \(128g,128q\).
The coarse panels have width \(1/128\) in those two variables and
54 closed \(w\)-intervals covering \([0,16]\). They use 48 steps of
width \(1/32\), five of width \(1/2\), then \([4,16]\). The largest
depth reached in the [recorded batches](zero_divided_replay.txt)
is 27. The regular radial passes including the corner used 296,460
initial boxes and ended with 6,734,132 leaves, of which 2,415,354
passed a tangent test. These counts refer to interval boxes.

Only the \(0\le128g,128q\le1\) corner enables the extra exclusion
\(G>.996,\ 2.78<r<2.8284,\ A>0\) from [the peak argument](zero_peak.md).
The final bracket pass uses \(44\le128q\le62\), a slight overlap
with the other passes. There a successful tangent test triggers
further subdivision. All 6,084 leaves exclude matches.

The replay collects separately run batches. The final driver groups
the same radial batches under `outside` and the corner and bracket
under `special`. From the problem root run both with

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread research/detached/zero_divided.cpp -o /tmp/pc3461-zero-divided
/tmp/pc3461-zero-divided all 16
~~~
