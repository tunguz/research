# Order one, negative sign, at every angular level

For \(\Lambda=-1,\ c=1\), take ordered axes and \(K>0\). Here
“negative” refers to the sign of \(W=G'''/G\) at the first axis.
Let \(K_1=371469/9653618\) and use the [order-one maximum](../../../ONE_GLOBAL.md)
\(M_1=0.03849163513575257036\ldots\).

**Computer-assisted theorem.** There is exactly one connected
order-one component of negative sign. Its closure meets Kerr.
The complete negative-sign fiber is as follows.

| Level | Negative non-affine profiles |
|---|---|
| \(0<K<K_1\) | One open interval, with the two affine marks as its ends |
| \(K=K_1\) | One open interval |
| \(K_1<K<M_1\) | One circle |
| \(K=M_1\) | One profile |
| \(K>M_1\) | Empty |

In particular there is no detached component of this sign. The
[positive count](sections.md) uses a separate calculation.
The endpoint slope ratio is free here.

## 1. Which end to shoot from

It suffices to cover \(0<K\le1/256\). For the remaining range
use the [two-sign proof](README.md#4-from-the-local-test-to-the-fiber) through §4. Take its notation for the
divided shot \(F=I-2\) and the axis jets
\[
  g=G_L,\quad p=P_L,\quad D=K/(2gp),\qquad
  q=D/(p+D),\quad w=p+D,\quad
  \lambda=G_{xx,L}=D-2(1-g)(p-g)
\]
in unit inward slope. The condition is \(\lambda>0\) at both ends.
For the interval calculation we select a presentation by the
[central flux](axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum).
It guarantees \(g<7/8,\ q>(1-q)g^3\) and excludes any point with
\[
 2(G^2P)^2>K,\quad Q'-Q(\log(GP))'>0,\quad(\log(G^2P))'>0. \tag{1}
\]
This replaces the earlier end selection at the zero of \(W\).
Without a restriction on the initial warp, a sequence with \(g\)
tending to one could require unbounded integration time.

Write \(dx/ds=\sqrt Q\) and use \(G,A,r,u,v\) of
[the original proof](README.md#1-choosing-the-end-by-the-interior-mode-zero).
Let \(b=-r\), \(U=\lambda u=QG_{xx}\),
\(V=-\lambda v=Q^{3/2}W\). In these coordinates
\[
 H=GP=G(2G(1-G)+rA+U)-A^2,\qquad
 S=H_s=2G(A+rU)+G^2 V-AU .
\]
The equations give the second formula by differentiation. The
signs for (1) are then the signs of \(2(GH)^2-K,\ rH-S,\ GS+AH\).
The first two conditions on the initial jets and this interior
test require no information about the opposing axis.

## 2. The two ways of proving regularity

A hypothetical match with \(dF|_{\ker dK}=0\) must give a regular
right variation for every fixed-\(K\) shooting direction. The
[ordinary return test](README.md#2-the-test-at-a-return) rules this
out directly in many boxes. The other test can finish before the
mode reaches the cap.

**After the node.** Once a negative \(v\) is observed, \(W>0\)
throughout the remaining open segment because this is order one
with \(\lambda>0\). From that point the following arguments apply.

* The [high peak exclusion](../zero_peak.md) only uses positivity
  of \(W\) to the right of the test. We use it for initial cells
  with \(128g_0<4\) when \(G>.996,\ 2.78<r<2.8284,\ A>0\).
* For \(U,A,b>0\), both \(G_x,G_{xx}\) stay positive. Thus
  \(b_s=b^2/2+2-6G>0\), since a zero would have \(b_{ss}=-6A<0\)
  and prevent return to a regular axis. At \(b\ge9/4\) the
  [ratio barrier](../zero_cone.md#forward-bounds-on-the-matched-solution)
  gives \(0<V/U<3,\ GV/U<b\). In particular \(U\) decreases.
* Consequently the following region persists to the right axis
  when entered under these conditions,
  \[
      b\ge9/4,\quad G>3/5,\quad 0<A<6/25,\quad 0<U<9/50.
  \]
  At \(A=6/25\) we have \(A_s=U-bA/2<0\). Also \(0<V<27/50\)
  and \(G<\min(1,(b^2+4)/12)\).

**Variation at fixed right slope.** In this region use
\[
 \chi(g,q,w)=(-g,-3q(1-q),(2-3q)w)/16 .
\]
This variation fixes \(K\) and \(g^2p\). By the
[cap rank identity](../zero_slope_cone.md#1-why-vanishing-would-fix-the-right-slope),
the hypothesized vanishing of the entire angular differential
forces \(\chi\) to be regular at the right end and to fix its
inward slope to first order. This implication uses the two
cap germs and their angle equations. It is independent of how
many simple zeros of \(W\) precede the outgoing section.

At fixed elapsed \(s\) let \(l=\delta\log\sqrt Q\).
Set \(Y=(G,A,b,U,V)\), \(y=-\log Q\). The variation at fixed \(y\)
and its differential equation are
\[
 Z=\delta Y+2l Y_s/b,\qquad Z_y=D_5Z,\quad
 D_5=\partial_Y(Y_s/b).
\]
A regular variation preserving the slope has bounded \(Z\) at
the axis by the [analytic cap inverse](../zero_slope_cone.md#3-comparing-at-fixed-q).

Let \(C\) be the upper-left five-dimensional block of matrix \(C\)
in the [six-state test](../zero_faces.md#4-reversing-the-very-unequal-slopes).
Its sixth coordinate is orthogonal to the first five. Taking the
principal block of the proven matrix inequality gives
\[
             D_5^\top C+CD_5-(14/25)C\succ0
\]
throughout this region. Thus \(Z^\top C Z>0\) at a single cut
would force at least exponential growth in \(y\), contradicting
boundedness at the regular axis. The implementation evaluates
the quadratic expression as
\(z^\top Cz+2(z^\top C)e+e^\top Ce\) with \(z\) the interval
center and \(e\) the deviation.

## 3. Arithmetic and coverage

Use [one.cpp](one.cpp) with the compile-time flag
<code>PC3461_ONE_NEGATIVE</code>, which selects
[the negative-sign tests](negative.hpp). The
[tilted initial boxes, step estimates and arithmetic](README.md#3-interval-cover-and-arithmetic)
are unchanged. Use \(112\times128\) initial squares in \(g,q\)
and the same 56 intervals in the translated coordinate. The
angular interval is closed at zero for exclusion. The estimates
about matched profiles use only \(K>0\).

On squares with centers \(g_0<1/8,\ .70<q_0<.875\) the direction
is \(\chi\) and the time step numerator is .334. Elsewhere the
ordinary fixed-\(K\) direction and step numerator .40 are used.
Both are covered by the original step bound. The propagation uses
the divided flow, so the physical variations include
\(\delta U=\lambda\delta u+u\delta\lambda,
\delta V=-\lambda\delta v-v\delta\lambda\).

For \(\chi\), initialize \(l\in[-.01,.01]\) in the degree-12
series using the [initial scale bound](../zero_slope_cone.md#5-initial-scale-and-reproduction).
In degree 22 the larger complex disk gives
\(\lvert\delta G\rvert\le(5/4)256\) by Cauchy's estimate,
so that \(\lvert l\rvert\le6(5/4)256/(1024(1-8/1024)^2)<2\).
Use \([-2,2]\) there. Integrate \(l_s=\delta r/2\) by the
[polynomial step with rigorous remainder](../zero_ridge.md#first-pass-fixing-the-angular-constant).
No scale estimate is used for the other shooting direction.

## 4. Passing to the negative arc

At a non-affine match one presentation suffices for submersion
of the angular projection by [analytic reversal](../../../UNIFORM_SHOT.md#3-the-shooting-function).
Adjoin the two affine marks at every level below resonance to
the negative side alone. On a closed positive band below \(K_1\)
the resulting space is compact by [compactness at fixed order](../../../COMPACTNESS.md).
It is a smooth surface with boundary because at each mark the
local coordinates are \(K,\lambda\) with the negative side given
by \(\lambda\ge0\). Lift the unit vector in \(K\) tangent to
this boundary as in [the two-sign transport proof](README.md#4-from-the-local-test-to-the-fiber).
The single closed interval with its two marked ends at \(1/256\)
is transported to every smaller positive level. Removing the
marks proves the table. Every added negative profile therefore
has a path to Kerr in the completion at fixed \(K\). The unique
component of this sign whose closure meets Kerr is given by
[the global branch theorem](../../../BRANCH_TOPOLOGY.md#components-when-k-varies).

**Forgetting the axis order.** The two negative ends below resonance
are interchanged by reflection. On the completed interval this
involution is strictly decreasing, so it has a unique fixed point.
After removing the affine ends, the quotient is a half-open interval.
This also holds at \(K=K_1\) by the [reflection-fixed count](symmetric.md)
and the open-interval description. For \(K_1<K<M_1\) the circle
has exactly two fixed points, so the quotient is a closed interval.
At \(M_1\) the point is fixed. This concerns only the action on
profiles, independently of any labels for lens-space quotients.

## 5. Record and replay

The [completed sweep](negative.txt) covers all 14,336 initial
squares, or 802,816 initial boxes in three variables. Its
4,107,783 terminal boxes include 818,161 successful derivative
tests. The remaining boxes contradict a necessary condition.
The two derivative tests share a single output column. There were
250,602,643 sampled states, with maximum subdivision depth 26.

The [driver](verify_negative.py) uses exact rational arithmetic for
the constants, checks the flux identities and the formula for \(S\) symbolically, verifies
that the five-dimensional form is the claimed principal block
and checks the tiling. By default it then rebuilds and reruns the
adaptive proof. From the project root with Python, SymPy and Clang
available, run

~~~sh
python3 -B research/detached/positive_orders/verify_negative.py --jobs 8
~~~

Use the option <code>--records-only</code> to check the constants,
matrices and tiling without adaptive integration. The overlapping
upper portion from \(1/256\) is checked separately by
[the two-sign verifier](verify_one.py). These interval enclosures
and the transport argument have no Lean replay.
