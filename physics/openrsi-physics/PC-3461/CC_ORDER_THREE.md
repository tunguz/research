# The negative sign at order three

Consider the ordered C–C problem at zero angular constant, with
both endpoint warp values zero. Use the normalization and the
notation of [the order-two proof](CC_ORDER_TWO.md). In particular
the left and right inward jets give
\(\lambda_i=L(i)=D_i/(2p_i)>0\). Order three means three interior
zeros of \(W=G_{xxx}/G\). In this note the sign of \(W\) on
the left is negative, so its inward sign on the right is also
negative.

**Theorem.** Every such C–C solution satisfies
\[
              \max\{\lambda_L,\lambda_R\}>4.
\]
The negative C–C space at order three is one smooth line of
transverse matches. Exactly one member has equal endpoint values
of \(L\), and it is reflection symmetric.

For all sufficiently small positive \(K\), the negative signed
order-three space is one open interval, with the two resonances as
its ends. Reflection fixes exactly one member. Projection to \(K\)
on the additional sheet is regular throughout this strip. Any
detached negative component of order three must therefore be
compact in the positive non-affine locus.

This proof uses an interval calculation outside Lean and gives an
existential upper cutoff for the strip. The separate [positive sign
proof](CC_ORDER_THREE_POSITIVE.md) supplies the other interval and
the resulting circle. Possible compact components away from zero
remain open.

## 1. Bounds from the two outer extrema

By [interlacing](SIMPLE_ENDS.md), both endpoint values exceed 1.
Assume both are at most 4. Write \(a,b\) for the axes and
\(x_1<x_2<x_3\) for the three interior zeros of
\(d=Q(\log L)_x/2\). The successive signs of \(d\) are
\(-,+,-,+\). The signs of
\(z=Q(L-1)+Q_xd+d^2\) are \(-,+,-\), with the two sign changes
strictly interlacing the three zeros of \(d\).

In the variables \(Y=L^{-1/2}, E=G\sqrt L\) one has
\[
              Y_{xx}/Y = z/Q^2 = -3 E_{xx}/E .
\]
The two local maxima of \(Y\) are at \(x_1,x_3\).
On \([a,x_1]\) and \([x_3,b]\), the function \(Y\) is strictly
concave and \(L\) has average one by \(d_x=1-L\). The reciprocal
square of the chord on either interval has average equal to the
reciprocal product of the two endpoint heights. Thus
\[
              Y(a)Y(x_1)<1,\qquad Y(b)Y(x_3)<1 .
\]
Since \(Y(a),Y(b)\ge1/2\), both maxima are below 2. Consequently
\[
              L\ge 1/4,\qquad G\le 7/8 .
\]
The second bound uses \((Q(\log G)_x)_x=2G-2+L\) at a positive
maximum of \(G\). There is no need for a global upper bound on
\(L\).

In proper time \(dt=\sqrt{2/Q}\,dx\) use the
[sign variables](CC_ORDER_TWO.md#2-ordered-sign-changes)
\[
 \begin{aligned}
    R&=Q_x/(2\sqrt{2Q}),&\quad P_*&=(\log(G^3L))_t,
         & H&=(\log L)_t,\\
    Z&=L-1+2RH+H^2/2=z/Q,& A&=P_*+H/2=3 E_t/E .
 \end{aligned}
\]
Count strict alternating samples of \(H\), starting with a positive
sample since the initial sign is negative. Four such samples are
impossible. After three samples the profile is past \(x_3\). There
\(Z<0\) and \(E\) is convex with negative derivative at the right
axis, hence \(A<0\). Also \(L\) increases toward \(\lambda_R\le4\).
For \(R<-1\) the [terminal gap bound](CC_ORDER_TWO.md#2-ordered-sign-changes)
therefore gives, with \(B=-R-\sqrt{R^2-1}\),
\[
      H\ge -3B/4 \text{ everywhere},\qquad
      H\le 3B \text{ after three alternating samples}.
\]
Indeed these inequalities require bounds on \(L\) only from the
sample onward.

## 2. A sharper time bound near the double end

The [proper-time equations](CC_ORDER_TWO.md#3-a-finite-bound-near-the-affine-double-end)
give
\[
  h_{tt}+\Omega^2 h=0,\qquad h=Q^{1/4}H,\qquad
  \Omega^2=L+(3G-1)/4-3R^2/4.
\]
The oscillator is nontrivial since \(\lambda_L>1\).
If a quarter step begins with
\[
  |R|\le27/50,\quad |P_*|\le1/16,\quad |L-1|,|H|\le1/128 ,
\]
then throughout that step
\[
  |R|\le31/50,\quad |P_*|\le3/32,\quad
  |L-1|,|H|\le1/64,\qquad \Omega^2>(22/25)^2 .
\]
To check the first four bounds, enclose the right hand sides on
the second box and use \(-R^2+RP_*\le P_*^2/4\) for the upper
derivative of \(R\). The absolute increments over a quarter step
are strictly smaller than the differences between the respective
bounds, excluding a first exit. This also excludes an intervening
axis since \((\sqrt Q)_t=R\sqrt Q\). The energy identity for
\(6G\) gives the last inequality. The [rational check](cc_order_three.py)
tests all five estimates.

Fifty-eight consecutive such steps would force at least four
interior zeros. Indeed the angle of \((h_t,(22/25)h)\) increases
at rate at least \(22/25\), giving total advance at least
\((58/4)(22/25)>4\pi\). This contradicts interlacing. As in the
order-two test, the last qualifying sample suffices to count the
whole next step.

## 3. Exhaustion

The [interval driver](cc_order_three.cpp) uses pair 5 of the
[axis series](verify_tail_faces.cpp) with
\[
         g=0,\quad D=r,\quad p=r\theta,\qquad
         0\le r\le64,\qquad 1/8\le\theta\le1/2 .
\]
This covers all required data by \(3p/16+D/48\le1\) and
\(\theta=1/(2\lambda_L)\). Conclusions concern only \(r>0\)
and \(\theta<1/2\). The regularized series uses the jets directly
and its interval majorants on the actual boxes. Every angular
midpoint exceeds 0.12, so the imported proper-time code uses
\(L-1\) throughout. The tests concern only the reference state.

A box passes by the jet bound, the exclusions of §§1–2, or the
[earlier exclusions for two simple axes](SIMPLE_RAYS.md#3-earlier-exclusions)
used at order two. These last tests are \(8G^3L\le1\) when
\(P_*>0\), \((4R+X)R\le9/2\) when \(R<-1\), and the terminal
test named `quickP`, where \(X=2R-P_*-H/2\). Every flow split
propagates the same sign and time history to both children. An
inconclusive box requires both initial subdivisions to pass.
The calculation excludes the entire rectangle. This proves the
strict maximum assertion.

## 4. Consequences

At each \(\lambda_L\ge4\) the [second interval theorem](CC_SECOND_EDGE.md)
gives exactly one negative match, smooth in \(\lambda_L\), and its
local continuation with \(K\) as a second coordinate. Reflection
gives the analogous graph for \(\lambda_R\ge4\). These are two
connected subsets of the unique component with unbounded slope
ratio in [the C–C topology theorem](DETACHED_CONNECTIVITY.md).
They reach opposite ends and exhaust the locus by §3, so it is a
single smooth line. Along this line from the end with
\(\lambda_L\to\infty\) to that with \(\lambda_R\to\infty\),
the first graph is an initial segment on which \(\lambda_L\)
decreases to 4. The second is a terminal segment on which
\(\lambda_R\) increases from 4. Their overlap includes both finite
endpoints with strict inequality for the other coordinate. The
two coordinates coincide precisely once, and reflection therefore
fixes that point and no other.

For the small positive levels use the
[order-two exhaustion](CC_ORDER_TWO.md#5-connectivity-and-the-fixed-level-count)
with order three and only the negative sign. The
[zero-limit compactness theorem](ADS_COMPONENTS.md) again has
no exceptional \(L=0\) limit at this order. The large-ratio,
A–C and B–C charts apply without any change of order restriction.
Each C–C limit now belongs to one of the two graphs above, where
[regularity and attachment](CC_SECOND_EDGE.md#2-counting-and-attachment)
hold at nearby positive levels. Thus for all sufficiently small
positive levels the signed compact space with resonances is a
regular one-manifold, and every member connects to one of the two
resonances. The [fixed-level connection](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
joins those resonances, giving a single closed interval. At odd
order reflection preserves the sign and exchanges the resonances.
It acts as a decreasing involution of that interval, with exactly
one fixed point in its interior.

The same lifting and compactness argument as at order two keeps
any detached negative component away from zero, the order ceiling
and the affine profiles, so such a component would be compact.

## 5. Replay

~~~sh
python3 -B cc_order_three.py
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread cc_order_three.cpp -o /tmp/cc-order-three
/tmp/cc-order-three
~~~

The first command requires SymPy. Use assertions, IEEE binary64
with nearest rounding, correctly rounded square root and gradual
underflow, without reassociation, excess precision or contraction.
The interval arithmetic and Taylor bounds are those of
[the finite-cap proof](SIMPLE_RAYS.md#7-arithmetic-and-replay).
The initial angular intervals are \([i/512,(i+1)/512]\) for
\(64\le i<256\), checked at their exact dyadic endpoints. The
Sturm threshold 0.53999 lies strictly below \(27/50\). Other
non-dyadic comparisons use the margins of the earlier tests.

The [strict replay](cc_order_three_replay.txt) passed on arm64
with Apple Clang 21.0.0 on 12 December 2026. It visited 87,488
boxes in 192 sectors, with 42,688 propagated, 19 Sturm exclusions
and 8,735,973 trial steps. The symbolic checks passed. Section 4
also uses the independent [second interval replay](CC_SECOND_EDGE.md#3-replay).
The checked sources have the following SHA-256 digests.

~~~text
1bcfe8e64ea52da08d34837626a57ebc6496195f690e50a05c82460c7925b1c9  cc_order_three.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~
