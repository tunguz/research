# The two-ended boundary problem and the small angular levels at order two

Use \(\Lambda=-1,c=1\), ordered axes and the angular parameter
\(K\). Order means the number of interior zeros of \(W=G'''/G\).
The sign at an axis always uses the inward coordinate there.
We use the limiting C–C problem at \(K=0\) where \(G,P,Q\)
vanish simply at both axes and \(L=P/G\) has positive endpoint
values \(\lambda_L,\lambda_R\). In unit inward slope write
\(p=G_y(0),\ D=G_{yy}(0)+2p\), so \(\lambda=D/(2p)\).
This boundary problem is used to classify positive solutions.

## Results

At order two there is **one smooth C–C line per sign**.
Every point is transverse and continues to attached solutions at
small positive \(K\). Orient the line so the positive sign is
on the left. Every match then satisfies
\[
                \boxed{\lambda_L<1/4\quad\text{or}\quad
                                    \lambda_R>4.}                 \tag{1}
\]
There is exactly one ordered match with
\(\lambda_L\lambda_R=1\) in this orientation. The opposite
orientation follows by reflection.

For some \(\delta>0\), at **every** \(0<K<\delta\) the order-two
space with its two resonances is one circle. Without the resonances
there is exactly one open interval per sign. Reflection exchanges
them. The projection to \(K\) on the additional sheet is regular
on this whole strip. In particular every detached order-two
component would be compact in the positive non-affine locus.

These results use analytic estimates and certified interval
arithmetic outside Lean. The cutoff \(\delta\) is existential.
The proof leaves open whether a compact detached component
exists in the positive interior.

## 1. A bound on the whole profile from its endpoints

In the intrinsic coordinate \(x\in[a,b]\), take \(a=-2\) with
unit inward left slope, \(b=2\beta\) with right slope \(\beta\).
Use the variables of [the order-one argument](CONNECTED_SHOTS.md)
\[
 R_0=Q_x,\quad d=Q(\log L)_x/2,\quad
 z=Q(L-1)+R_0d+d^2,\quad
 Y=L^{-1/2},\quad E=G\sqrt L.
\]
We have
\[
 d_x=1-L,\quad z_x=6Gd,\quad Q E_x/E=(R_0-x)/3,\qquad
 \frac{Y_{xx}}{Y}=\frac{z}{Q^2}=-3\frac{E_{xx}}{E}.               \tag{2}
\]
Suppose the left sign is positive. The right sign is negative
by reflection. The [interlacing theorem](SIMPLE_ENDS.md)
gives \(\lambda_L<1<\lambda_R\) and precisely two interior zeros
\(x_1,x_2\) of \(d\), with signs \(+,-,+\). There is precisely
one interior zero \(c\) of \(z\), with signs \(+,-\), and
\(x_1<c<x_2\).

To prove (1) we can now assume
\[
             1/4\le\lambda_L<1<\lambda_R\le4.                    \tag{3}
\]
Put \(u=Y(a)\), \(v=Y(b)\), \(m=Y(x_1)\), \(M=Y(x_2)\).
The first and last subintervals, \([a,x_1]\) and \([x_2,b]\),
each have average \(L\) equal to one since \(d\) vanishes at
both of their ends. On the first, \(Y\) is strictly convex.
On the last, \(Y\) is strictly concave. Compare with the endpoint
chords, whose reciprocal squares have respective averages
\(1/(um),1/(Mv)\). Therefore
\[
            um>1,\qquad Mv<1 .
\]
Since \(u\le2, v\ge1/2\), this gives \(m>1/2,M<2\).
The two stationary points of \(Y\) have already been listed.
Together with the bounds on \(u,v\) this proves
\[
                1/4\le L\le4,\qquad G\le7/8.                    \tag{4}
\]
For the last inequality evaluate
\((Q(\log G)_x)_x=2G-2+L\) at the positive interior maximum of
\(G\). An important feature is the lower bound on \(L\), since
a long approach to the exterior equilibrium requires arbitrarily
small values of \(L\).

## 2. Ordered sign changes

The function \(E\) is strictly concave before \(c\), strictly
convex after \(c\), and positive with simple zeros at the two
ends. Thus \(E_x\) has exactly one zero \(s\) with \(s<c\).
In fact
\[
                        x_1<s<c<x_2.                           \tag{5}
\]
Otherwise \(s\le x_1\), so \(Y_x(s)\le0\) and \(Y\ge m\) on
\([a,s]\). Integrating (2) using \(E(a)=E_x(s)=0\) gives
\[
 \begin{aligned}
   3E(s)
     &=\int_a^s(x-a)\frac{E(x)}{Y(x)} Y_{xx}(x)\,dx\\
     &\le\frac{E(s)}m\big((s-a)Y_x(s)-Y(s)+u\big)\\
     &\le E(s)(u/m-1)<3E(s)
 \end{aligned}
\]
since \(u/m<u^2\le4\). This contradiction proves (5).

Use proper time \(dt=\sqrt{2/Q}\,dx\) and define
\[
 q=\sqrt Q,\quad R=Q_x/(2\sqrt{2Q}),\quad
 P_*=(\log(G^3L))_t,\quad H=(\log L)_t,\quad
 X=x/\sqrt{2Q}=2R-P_*-H/2.
\]
The variables for testing the signs are
\[
 A=P_*+H/2=2R-X,\qquad
 Z=L-1+2RH+H^2/2=z/Q,\qquad d=qH/\sqrt2.
\]
Thus \(A,Z,H\) have the signs of \(E_x,z,d\), respectively.
In particular the sign rules are as follows.

* \(Z<0\) implies \(A<0\).
* \(H>0,Z>0\) implies \(A>0\).
* After a sampled \(H<0\), a sampled \(H>0\) implies both
  \(Z<0\) and \(A<0\), with no subsequent negative \(H\).

These statements require only ordered samples, with no presumption
that the integration locates all zeros. One more bound used at
negative \(R<-1\) follows from Taylor's inequality
\(Q(x+h)\le Q(x)+hQ_x(x)+2h^2\) up to the right endpoint.
Positivity bounds \(b-x\) by the smaller positive quadratic root.
Integrate \(d_x=1-L\) back from \(b\) and use (4) to obtain
\[
   -\tfrac34 B\le H\le3 B,\qquad B=-R-\sqrt{R^2-1}.            \tag{6}
\]

## 3. A finite bound near the affine double end

The proper-time system is the one in
[the face calculation](TAIL_FACES.md). With \(a_*=L-1\) and
\(Z_*=(P_*^2+P_*H+H^2)/3\), its equations are
\[
 \begin{aligned}
 R_t&=1/4-R^2+RP_*-a_*/4-Z_*/2=(3G-1)/2-R^2,\\
 (P_*)_t&=RP_*-Z_*,\quad L_t=LH,\quad H_t=-a_*-RH,\\
 6G&=4-L+4RP_*-2Z_*,\qquad q_t=Rq .
 \end{aligned}
\]
Differentiating the \(H\) equation gives a scalar oscillator
\[
     h_{tt}+\Omega^2 h=0,\qquad h=\sqrt q\,H,\qquad
     \Omega^2=L+(3G-1)/4-3R^2/4 .
\]
It is nontrivial since \(\lambda_L<1\). The following test
avoids dividing the mode by a small amplitude near the affine
double end.

Suppose at the beginning of a time step of length \(1/4\)
\[
     |R|\le11/20,\qquad |P_*|,|a_*|,|H|\le1/16 .
\]
Throughout that step
\[
     |R|\le5/8,\quad |P_*|\le3/32,\quad |a_*|,|H|\le1/8,
                      \qquad \Omega^2>16/25.                  \tag{7}
\]
For a first exit from the displayed bounds on the four variables,
use the absolute bounds on their right sides over that box.
Use \(-R^2+RP_*\le P_*^2/4\) for the upper derivative of \(R\).
Multiplication by \(1/4\) and addition of the initial bounds place
all four strictly inside the box. The energy gives the asserted
lower frequency there. The [rational checks](cc_order_two.py)
give every one of these inequalities.

Forty-nine consecutive such steps are impossible. Their total
length is \(49/4\), with \((49/4)(4/5)>3\pi\). The angle of
\((h_t,(4/5)h)\) has derivative
\[
      \frac45\frac{h_t^2+\Omega^2 h^2}{h_t^2+(16/25)h^2}\ge4/5.
\]
There must be at least three interior zeros of \(H\), contradicting
the two zeros of \(d\). For the final step of this test the initial
bounds alone suffice. They keep the regular system bounded and
\(q>0\) throughout, so the right axis cannot intervene.

## 4. Exhausting the rectangle

The [interval proof](cc_order_two.cpp) uses the axis series
and proper-time propagation of [the finite-cap proof](SIMPLE_RAYS.md).
In its pair 4 coordinates take
\[
      g=0,\quad p=r,\quad D=r\theta,\qquad
      (r,\theta)\in[0,8]\times[1/2,2].
\]
The upper bound on \(r\) follows from
\(3p/16+D/48\le1\) in the [jet estimate](TAIL_FACES.md).
Using \(\theta>1\) merely allows the second jet to exceed the
first. The same recurrence with \(G/r\) starts with derivative
one and second derivative \(\theta-2\). The interval majorants
are checked on each actual box, including its actual \(\theta\).
The largest unscaled jet is at most 16, inside the common
arithmetic bounds. No division by \(2-\theta\) occurs. The
conclusions concern the side \(r>0,\theta<2\).

The driver uses only the reference shot, with no derivative test.
It rejects an enclosure by violation of (4), the sign rules in §2,
(6), the Sturm test, or one of the earlier necessary conditions
in [the finite-cap proof, §3](SIMPLE_RAYS.md#3-earlier-exclusions).
The earlier conditions are the increasing-product bound
\(8G^3L\le1\) when \(P_*>0\), the bound
\((4R+X)R\le9/2\) at \(R<-1\), and the terminal test
named \(\texttt{quick}\). All apply since the two endpoints are C.
Any flow split copies the same sign and consecutive-step information
into both subboxes. Only strict sampled signs advance the sign count.
An unresolved reference enclosure requires both initial subboxes
to pass. The full calculation rules out every initial box, proving (1).

## 5. Connectivity and the fixed-level count

The [first interval](CONNECTED_SHOTS.md) gives exactly one match
of order two for each \(0<\lambda_L\le1/4\), with
\((\lambda_L,K)\) local coordinates. The
[second interval](CC_SECOND_EDGE.md) applied after reflection
gives exactly one for each \(4\le\lambda_R<\infty\), with
\((\lambda_R,K)\) local coordinates. These graphs have the same
sign in the orientation of (1). Both meet the unique component
with two unbounded ends in the
[boundary compactness theorem](DETACHED_CONNECTIVITY.md).
One goes to the end at \(\beta\to\infty\), the other to
\(\beta\to0\). Their union exhausts the locus by (1).
Consequently the locus is connected and transverse everywhere.
It is a smooth line, with no extra circles or isolated points.

Orient this line from \(\beta\to\infty\) toward \(\beta\to0\).
On the first graph, an initial segment, \(\lambda_L\) increases
from zero to \(1/4\). On the second graph, a terminal segment,
\(1/\lambda_R\) decreases from \(1/4\) to zero. In their overlap
the two values therefore agree exactly once, since (1) is strict.
Outside the overlap equality is impossible. This proves the
balance assertion. Reversing the axes supplies the other signed line.

For the fixed-level count take a sequence with \(K\downarrow0\)
at order two, including the two affine resonances when required.
As in [the previous exhaustion argument](SMALL_K_COUNTS.md),
it suffices to show that each sequence has a subsequence on
which projection to \(K\) is regular and whose points connect to
a resonance at their own levels. Apply
[compactness at zero](ADS_COMPONENTS.md).

* With one degenerating slope, the
  [large-ratio charts](SLOPE_ARCS.md) cover the sequence,
  reversing the axes if needed. Their formula
  \(K=\Omega^2\epsilon^2(1-\rho^2)\) gives regularity, and the
  crossing argument gives connection at fixed level.
* With comparable slopes there is no exceptional limit with
  interior \(L=0\) at this order. With interior \(L>0\)
  at least one axis is C. If the other is A or B, orient from
  that axis. The [finite-axis graphs](SIMPLE_RAYS.md) give
  regularity. Follow a compact segment at the given level to
  a resonance in A using the divided chart, or in B to a
  small fixed \(D/g\) in the type-0 passage chart. The latter
  chart is on a large-ratio crossing at that level.
* At a C–C limit (1) places the limit in the interior of one
  of the two transverse graphs, both of which give fixed-level
  attachment at nearby positive points.

This proves the required uniform assertions by contradiction.
At each sufficiently small positive \(K\), the signed space
including the resonances is compact, smooth and has just the two
resonances as boundary points. By
[fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
these two points are joined within that signed space. Every point
connects to one of them. Hence each signed space is a closed
interval, and the two intervals together give precisely one circle.
Reflection exchanges signs because the order is even. Deleting
the resonances gives the stated two open intervals.

Properness over compact substrips and a lift of the unit
\(K\)-vector field tangent to the resonance boundaries give
signed connectivity throughout this small strip. A detached
component must stay away from zero. The
[order ceiling](lean/OrderCeiling.lean) keeps it away from
\(32/729\), so it must be compact by positive-level compactness
and closedness of components in the non-affine locus.

## 6. Replay and arithmetic assumptions

For the exclusion in §§1–4 run

~~~sh
python3 -B cc_order_two.py
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread cc_order_two.cpp -o /tmp/cc-two
/tmp/cc-two
~~~

The first command requires SymPy. The C++ proof uses the original
series, proper-time Taylor enclosure, generator splitting and
roundoff bounds of [the finite-cap verifier](SIMPLE_RAYS.md#7-arithmetic-and-replay).
Use assertions, IEEE binary64 with nearest rounding, correctly rounded
square root and gradual underflow, with no reassociation, excess
precision or contraction. The derivative band can start from zero
since the tests concern only the reference shot. As before,
a probe that does not decide is subdivided and both children must
succeed. The additional step size \(1/64\) is covered by the same
majorant checks. The initial angular intervals are
\([i/128,(i+1)/128]\) for \(64\le i<256\), with exact endpoint
checks. The Sturm comparison uses the strict upper threshold
0.54999 inside \(11/20\). The earlier non-dyadic comparisons keep
the margins of the shared implementation.

On 12 December 2026 the symbolic checks passed and the interval
run exited successfully on arm64 with Apple Clang 21.0.0.
The [replay output](cc_order_two_replay.txt) records 192 sectors,
19,408 boxes visited, 9,224 propagated, 20 Sturm exclusions and
1,043,027 trial steps. Section 5 uses the separate replays of
[the first interval](CONNECTED_SHOTS.md#6-arithmetic-and-replay)
and [the second interval](CC_SECOND_EDGE.md#3-replay).

The checked interval sources have the following SHA-256 digests.

~~~text
14b552d39995207040e8dec8d5f3546efe5eb3b4a0dd3b0a31e12f2ed3d15959  cc_order_two.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~
