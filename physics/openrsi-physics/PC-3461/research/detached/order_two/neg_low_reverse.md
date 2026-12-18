# Bounding the opposite warp by starting at a node

Use \(\Lambda=-1,\ c=1\), and \(0<K\le1/256\).
Orient a non-affine order-two profile from the end with **positive**
inward \(W=G_{xxx}/G\). Write
\[
 \frac{dx}{ds}=\sqrt Q,\qquad
 (G,A,r,U,V)=(G,\sqrt QG_x,Q_x/\sqrt Q,QG_{xx},Q^{3/2}W).
\]
At the second interior zero of \(W\) in this orientation suppose
\[
 .54\le G\le .80,\qquad -A\ge .16,\qquad .40\le-r\le1.20,
 \qquad U\le-.26,\qquad U\le A .                                \tag{1}
\]

**Computer-assisted theorem.** The right endpoint satisfies
\(g_R=G(x_R)<11/16\). In particular the region \(128g_R\ge88\)
can be omitted from a right shooting argument with these hypotheses.
No flux selection, tangent sign or slope ratio enters the conclusion.

The second node from this side is the first from the right. In the
right inward direction the values of \(A,r\) both change sign,
so (1) requires \(A_{\rm in}\ge.16,\ .40\le r_{\rm in}\le1.20\)
and \(U+A_{\rm in}\le0\). The signs of \(U\) and \(G\) are unchanged.

## Initial domain at the node

The [logarithmic equations and energy](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
and the [bound on \(G^2P\)](../../../FIXED_AXIS.md#2-locating-the-high-orders)
give
\[
 H=GP=G\big(2G(1-G)+rA+U\big)-A^2>0,\qquad 8GH\le1 .
\]
Consequently
\[
 -U < 2G(1-G)+Gr^2/4\le(2+1.20^2/4)^2/8<3/4.
\]
In view of \(U\le A\), a closed initial box is therefore
\[
 64G\in[34,52],\qquad -64A\in[10,48],\qquad
 r\in[-5/4,-3/8],\qquad U\in[-3/4,-1/4],\qquad V=0 .
\]

Let \(a=A/G,\ z=(\log H)_s,\ \ell=H_s\).
The physical equations read
\[
  G_s=A,\quad A_s=rA/2+U,\quad r_s=6G-2-r^2/2,\quad
  U_s=rU+GV,\quad V_s=-3rV/2-10U .
\]
Thus \(\ell=2G(A+rU)+G^2V-AU\). In the energy identity
\[
  6G-4+H/G^2+K G/H^2
     =r(a+z)-a^2+az-z^2
     \le r^2/4+3ra/2-3a^2/4
\]
use both the upper bound and the identity after multiplication by \(H^2\).
The latter bounds
\[
 KG=H^2(4-6G-a^2+ra)-\ell^2+H\ell(r+a)-H(H/G)^2
\]
between zero and \(G/256\). These tests take place before propagation
and avoid division by a possibly small interval for \(H\).

## Exclusions and end comparison

On the remaining open interval \(V>0\) by the order and chosen
orientation. We require \(0<G<1,\ H>0,\ 8GH\le1,\ r<3\).
The last inequality holds initially and the equation for \(r\)
has a strictly negative derivative at \(r=3\).
Set \(b=-r\). At samples with \(A,U>0\), positivity of \(G_{xxx}\)
forces \(G_x,G_{xx}\) to stay positive. Then \(b_s>0\), since at
its zeros \(b_{ss}=-6A<0\) and \(b\to+\infty\) at the right axis.
In this case \(V<3U\) for \(b\ge9/4\) by the
[ratio barrier](upper_cone.md#persistence-of-the-cut-estimates).

At \(b\ge3\), the [regular cap](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
has \(U>0,\ 2U\le bV\le6U\), independently of the sign of \(A\).
At every such sample
\[
               g_R\le G+\frac{2\max(A,0)}{b}+\frac{2U}{b^2-6}.      \tag{2}
\]
Indeed \(b\) increases, and \(U_s/U=-b+GV/U\) is bounded above by
\(-b+6/b<0\) using the sampled \(b\). Thus the remaining integral
of \(U\) is at most \(U/(b-6/b)\). Applying the integrating factor
to \(A_s=-bA/2+U\) bounds the remaining integral of \(A\) by
\((2/b)(\max(A,0)+U/(b-6/b))\). This proves (2).

## Interval cover and replay

The [verifier](neg_low_reverse.cpp) starts directly at the node.
It uses the [divided Taylor integrator](../zero_divided.md)
with amplitude one, so the five stored coordinates are
\((G,A,r,U,-V)\). The first four linear columns enclose the four
independent initial coordinates. All variation widths are set to zero.
The integrator uses the same polynomial remainder check and rounding
allowances with step numerator .34. The terminal condition here needs
only a strict contradiction to the necessary bounds, or a strict upper
bound in (2) below \(11/16\). A failed arithmetic check, a large
interval or a step limit causes bisection. Each split preserves both
endpoints exactly and failure at depth 48 would abort the run.

There are 18 panels in \(64G\), each with 38 starting cells in
\(-64A\), all with the stated \(r,U\) intervals. Each
[record](neg_low_reverse.txt) row gives the two lower integer indices
and running totals within its panel. The columns after the indices
are maximum depth, splits, initial exclusions, interior exclusions,
cap exclusions, strict endpoint comparisons and sampled states.
The 684 starting boxes gave 2,702,831 terminal boxes, with 641,862
strict endpoint comparisons, 64,366,597 sampled states and greatest
depth 30.
The [driver](neg_low_reverse.py) verifies the energy algebra,
the rational bounds, the complete tiling and the totals.
From the PC-3461 directory run

~~~sh
python3 -B research/detached/order_two/neg_low_reverse.py --records-only
python3 -B research/detached/order_two/neg_low_reverse.py --jobs 6
~~~

The second command also compiles and repeats every integration.
This proof is outside Lean.
