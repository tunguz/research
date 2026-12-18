# Fixed initial curvature at the positive slope extreme

Use the unit inward jet \(g,P,D\) of [the single derivative
criterion](equal_switch.md), \(S=2(1-g)(P-g)-D=-G''(0)\),
\(K=2gPD\), and the vector field in **raw** coordinates
\[
             X=\partial_P+2(1-g)\partial_D .
\]
It fixes \(g,S\) and increases \(G'(0)\) at unit speed. Write
\(\Phi\) for actual minus stable log-volume velocity on a late
incoming cut, and \(\mathcal D\) for the finite moment in that
criterion. Here are two results.

* On each compact interior \(K\)-interval the high-order strict
  sign on **all** selected matches is equivalent to the **weak**
  inequality \(X\Phi\ge0\) on the regular stable half-lines.
  A negative value forces selected zeros at every sufficiently
  large order at that very \(K\). Section 4 extends the equivalence
  to a **uniform** threshold over the whole angular range.
* On the zero-constant face \(g=0,\ P,D>0\), the interval test below
  proves \(X\Phi>0\) for
  \(2^{-12}\le D/P\le 2^{12}\) wherever a stable shot exists.
  This gives the strict finite sign on approaching that part of
  the face at large order. The exceptional direction \(D=2P\)
  has no stable shot. Its double-end cap has a different limit.

The [two corner checks](curvature_zero.md#4-the-entire-stable-face-with-vanishing-initial-warp)
extend the second result to **all** positive \(D/P\ne2\).
With these checks, [§4](#4-a-single-limiting-inequality-for-uniform-high-order-positivity)
proves the equivalence uniformly over the entire open angular
range. The interval proofs are outside Lean.

**Further results.** The [two-point criterion](halfline_order.md)
equivalently asks for uniqueness at fixed initial warp and curvature.
The [coverage table](README.md#the-limiting-half-line-inequality)
collects explicit positive-\(K\) regions where the strict sign holds.

## 1. Why a zero of the limiting derivative is harmless under a weak sign

Let \(J\Subset(0,32/729)\) be a closed interval. Put
\[
 d(K)=\pi\gamma/\omega,\qquad
 \gamma^2=3m-1,\qquad \omega^2=(25-35m)/4,\qquad
 K=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2.
\]
Then \(d'(K)<0\). Write \(\epsilon_n=\exp(-(n+1)d(K))\).
At the positive extreme \(\log(k_R/k_L)=(n+1)d(K)+O(1)\),
the [matching equation](../../../TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
and the [orientation argument](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
give
\[
 F_n=\Phi+\epsilon_n c_n=0,\qquad
 \operatorname{sgn}(XF_n)=\operatorname{sgn}(-W_R\mathcal D)
\]
at non-affine matches. Indeed the log jet direction in that moment
is \(PD\,X\) in raw coordinates, and the angle-to-residual factor
in the orientation argument is positive for every variation.
The \(c_n\) are bounded away from zero positively with bounded
first derivatives on smaller compact charts, including in \(K\).

Suppose \(X\Phi\ge0\) on every regular stable shot at levels in
\(J\). Take any contrary sequence of selected non-affine matches
with \(n\to\infty\). The [slope comparison and central
estimate](equal_switch.md#2-relation-to-selecting-the-larger-slope)
and [slope bound](../../../FIXED_K_TAIL.md) put a subsequence at
the positive extreme. The limit is a regular stable shot, possibly
constant. Its fixed-\(K\) gradient is nonzero by
[stable transversality](../../../FULL_PROJECTION.md#2-from-transversality-to-uniqueness)
and the [constant-shot formula](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).
Thus one can project each match to \(\Phi=0\) **at its own \(K\)**
within \(O(\epsilon_n)\) by the implicit function theorem.
This keeps the projection in \(J\), even at an endpoint. The
smoothness of \(X\Phi\) gives \(X\Phi\ge -C\epsilon_n\) at the
matches. But
\[
 XF_n \ \ge\ \epsilon_n\left((n+1)(-d'(K))\,c_n\,
             2g[D+2(1-g)P]-C'\right)>0
\]
eventually. The coefficient of \(n+1\) has a positive lower bound
on this chart. This proves the sufficiency, including arbitrarily
degenerate stable zeros.

Conversely suppose \(X\Phi<0\) at a stable shot. At a constant shot
both jet derivatives are strictly positive, so this shot is
nonconstant. Fix its \(K\). On its [signed
graph](../../../FULL_PROJECTION.md#2-from-transversality-to-uniqueness)
join it to a nonconstant shot sufficiently near the constant end
to have \(X\Phi>0\). The resulting compact arc avoids both
ends. In the graph coordinates \((U,c)\) its \(c\)-interval
stays compactly inside a signed half-line, and \(\Phi_U|_{K,c}\)
is nonzero. Hence for each sufficiently large \(n\) the exact
equations give a nearby arc of matches at this same \(K\).
This follows by implicit solution for \(U\) on finitely many
overlapping charts, using local uniqueness on overlaps and
the phase lift for order \(n\). The arc stays non-affine. Its
slope ratios tend uniformly to infinity, so the left end is
strictly selected by the slope comparison. The continuous
quantity \(-W_R\mathcal D\) has opposite signs at its ends,
by \(C^1\) convergence in those charts. This proves the claim
about exact zeros. Such a zero alone would not show detachment.

## 2. A face with zero initial warp

At \(K=0,\ g=0\), use \(q=D/P\) and the
[face theorem](../../../TAIL_FACES.md). There is one stable cap
\(P=f(q)>0\) for each \(q\ne2\), with nonzero derivative of
\(\Phi\) in the radial direction at this cap. The function \(f\)
is locally analytic on each open interval, and is bounded by
the axis estimates. First orient the radial derivative.

By the [analytic extension](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
in \((K,P,D)\) and radial transversality, every such stable cap
is a limit of stable shots as \(K\downarrow0\), keeping \(q\)
fixed. In particular \(g=K/(2PD)\to0\). In the notation of
[the signed projection](../../../FULL_PROJECTION.md) write
\(B=g^2P,\ U=\log B,\ V=\log(A/B)\) and let \(\widehat g\)
be the affine warp at \(K,B\). Then
\[
 \widehat g^3=\frac{4(1-\widehat g)B^2}
                   {K+4(1-\widehat g)B},\qquad
 \frac{\widehat g^3}{g^3}\to\frac{2P}{D},\qquad
 c=\frac{\log(\widehat g/g)}{V}\longrightarrow0 .
\]
Implicit differentiation at fixed \(K\) gives
\[
 \sigma=\frac{2B-\widehat g^3}
 {3B+\widehat g(B-\widehat g^3)/(1-\widehat g)}+c
 \longrightarrow\frac23 .
\]
The derivative of \(\Phi\) along
\((g\sigma,P(1-2\sigma),D(\sigma-1))\) is strictly negative
at the positive levels. The limit direction in the face is
\((0,-P/3,-D/3)\). Thus \(\Phi_P|_q\ge0\) there, hence
\(\Phi_P|_q>0\) by radial transversality. This orientation argument
applies to the entire open face away from \(q=2\).

On the graph,
\[
    X\Phi = \left(1-\frac{(2-q)f'(q)}{f(q)}\right)\Phi_P|_q
           =-\frac{\Phi_P|_q}{f(q)}
                \frac{d}{dq}\big((2-q)f(q)\big).
\]
Section 3 proves nonvanishing. On either connected piece of the
tested range the derivative of \((2-q)f(q)\) therefore has constant
sign. Its value must be negative, since this function is positive
to the left of \(2\), negative to the right and tends to zero
at \(2\). The claim extends to the included outer endpoints
by continuity and nonvanishing.

This also proves \(X\Phi>0\) in a neighborhood of each tested
stable cap at small positive \(K\). Along sequences of finite
matches with \(K\downarrow0,\ n\to\infty\) approaching such a
cap at the left end, [the face matching
equation](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
gives \(XF_n\to X\Phi>0\). Indeed the derivative of \(K\) along
\(X\) tends to zero, and \((n+1)\epsilon_n\to0\) uniformly
near this face. The same length and increasing-angle comparison
as in §1 gives \(-W_R\mathcal D>0\) there. The left end is
eventually selected. Both \(g_i=K/(2P_iD_i)\) are comparable
to \(K\), since the right end tends to the double-end cap
\(P_R=1/4,\ D_R=1/2\). Its \(W_R\) tends to zero whereas
the limiting \(W_L\) is nonzero.

## 3. Interval replay

Run from the repository root with Python 3 and Clang C++20.

~~~sh
python3 -B research/detached/general/curvature_extremes.py --jobs 6
~~~

The observed output was

~~~text
PASS fixed curvature direction g=0 (148 angular intervals, 1751808 accepted axis boxes, 0 A+ and 119 double-end tests).
~~~

The [driver](curvature_extremes.py) specializes
[the existing checker](../../../verify_tail_faces.cpp) in memory.
Use its option --source to inspect the complete translation unit.
The [rounding conventions, scalar germs and tangent
cones](../../../TAIL_FACES.md#7-replay-and-rounding) are inherited.
Here are the changes needed to reproduce the argument.

1. Use sectors 4 and 5 only, with the same full radial ranges and
   angular coordinate \(2^{-12}\le\theta\le1\). In sector 4 set
   \((r,\theta)=(P,D/P)\), and in sector 5 use \((D,P/D)\).
   The propagated variation is
   \[
     \partial_r+\lambda\partial_\theta,\qquad
     \lambda=(a-\theta)/r,\qquad
     a=2\text{ or }1/2
   \]
   respectively. It equals \(X\) or \(X/2\). When the radial
   interval contains zero, only state exclusion is enabled.
   The \(A_+\) test is disabled throughout this computation.
2. The interval axis derivatives \(v_r,v_\theta\) still bound the
   same state map over the same rectangle. Use the center
   \(\lambda_0\) of the slope enclosure to shear the two
   center columns \(b_r,b_\theta\) to \(b_r+\lambda_0 b_\theta\)
   and \(b_\theta\). Increase the second parameter radius by
   \(|\lambda_0|\operatorname{rad}r\), leaving the first unchanged.
   Bound the rounding of the sheared column by interval arithmetic,
   adding its radius times the first parameter radius to the
   state error. The tangent error is bounded separately by the
   magnitude of the interval \(v_r+\lambda v_\theta\) minus the
   stored sheared column, with subtraction **inside** the interval.
3. Near \(\theta=1/2\) in sector 5 the two oscillator components
   \(L,H\) at the cut are constant in \(r\) on that reference line.
   For each such \(v\), the quotient of its transported initial
   derivative by \(\theta-1/2\) is bounded in the interval sense by
   \[
         v_{r\theta}(r,\widetilde\theta)
                     -v_\theta(r,\theta)/r .
   \]
   The mixed derivative uses the interval enlarged to include
   \(1/2\). This supplies the numerator in the
   [relative estimate](../../../TAIL_FACES.md#removable-relative-estimates).
   All lower bounds for the denominator are unchanged.
4. The tangent cones prove transversality. They can accept
   either sign. Section 2 fixes that sign independently.

This test leaves the other faces and the positive-\(K\) stable
interior to separate arguments.

## 4. A single limiting inequality for uniform high-order positivity

The equivalence in §1 extends to the **entire open angular range**
with a **single** order threshold. Precisely, the following are
equivalent.

1. On every regular stable half-line at \(0<K<32/729\),
   \(X\Phi\ge0\).
2. There exists \(N\) such that for every \(n\ge N\), all selected
   non-affine matches have \(-W_R\mathcal D>0\).
3. There exists \(N\) such that for every \(n\ge N\), all selected
   non-affine matches have \(\mathcal D\ne0\).

Indeed (2) implies (3), and (3) implies (1) by the fixed-level
construction of exact zeros in §1. Assume (1) and take any sequence
contradicting (2), passing to a limit of \(K\). Section 1 excludes
every interior limit. The [upper strip](equal_switch.md#2-relation-to-selecting-the-larger-slope)
excludes \(32/729\). At zero,
[the high-order localization](curvature_zero.md#5-what-a-sequence-of-high-order-failures-would-require)
uses the central, vertex and complete zero-warp face tests.
It puts the selected left end at a regular incoming stable cap
on face A or B. In particular \(g>0\), with exactly one of
\(P,D\) positive, and the slope offset is bounded.

Use [the face chart](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
of the two nonvanishing jets and \(K\). The same projection as in
§1 works there, since the fixed-\(K\) derivative in the radial
direction of the two nonvanishing jets is nonzero at the limit
by [face transversality](../../../TAIL_FACES.md). The projected
points have the original **positive** \(K\) and are regular stable
shots, so (1) applies without any extra hypothesis at \(K=0\).
The operator \(X\) is smooth in this chart. The positive factor
\[
               XK=2g[D+2(1-g)P]
\]
has a strictly positive limit. On A, \(g=1\) would force
\(G'(0)=P>0\), violating \(G\le1\). On B, \(D>0\) suffices.
Also \(-d'(K)\) tends to a positive finite number since
\(K'(1/2)\ne0\) in the \(m\) parametrization. Hence the very
same lower bound for \(XF_n\) in §1 gives strict positivity
eventually, a contradiction.

This proof needs no strictly positive lower bound for \(X\Phi\)
on A or B. It uses the strict result on the zero-warp face C,
where \(XK\) tends to zero. The [four-direction proof](scale_upper.md)
now gives strict positivity throughout the positive angular
interval. The [finite comparison](effective_band.md) gives
explicit regional bounds. The all-angle numerical threshold
and the remaining lower orders still need investigation.
