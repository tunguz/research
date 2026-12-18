# Order two from the positive inward end

Work with ordered axes, \(\Lambda=-1, c=1, 0<K\le 1/256\).
Use the [central flux choice](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
and suppose the selected axis has **negative** inward \(W=G_{xxx}/G\).
Call it the left end. The right end has positive inward \(W\).
This note certifies a conditional alternative by integrating from the right.

## The two alternatives

Take \(dx/ds=\sqrt Q\) in the global direction from left to right and write
\[
  (G,A,b,U,V)=(G,\sqrt Q G_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W).
\]
Write \(*\) for the second interior zero of \(W\), the first one seen
from the right. For this result assume
\[
 G_*\ge .48,\quad b_*\ge 1.5,\quad A_*>0,
 \qquad b_*<1.7\ \Longrightarrow\ A_*\ge .025 .                 \tag{1}
\]
There is no requirement on the slope ratio.

At each end use unit inward slope, \(g=G(0),p=P(0),D=K/(2gp)\)
and the variation \(\chi:(\delta g,\delta p,\delta D)=(-g,2p,-D)/16\)
starting at that end. At the moving zero \(*\) take derivatives of
\(b_*\) and \(l_*=\log\sqrt{Q_*}\), with \(b\) always in the global
orientation. At interior cuts use the fixed-\(Q\) variation \(Z\)
of the five displayed state variables. Set
\[
 B(Z)=Z^\top [ C_0+\max(0,-V)C_1+(10/b-19/5)C_2 ]Z
\]
with the [extended matrices](../positive_orders/limit_extended.hpp).

**Computer-assisted alternative.** Every such profile satisfies at
least one of the following statements for the variation from the right.

* At \(*\) we have \(G_*<.85,\ b_*<2.5,\ \delta b_*>0,\ \delta l_*>0\).
* At some cut \(R\) strictly between \(*\) and the right axis we have
  \[
    G_R>.85,\quad 2.40<b_R<2.83,\quad U_R<0,\quad -2<V_R<0,
                      \qquad B(Z_R)<0.                            \tag{2}
  \]

The proof uses the [interval sweep](bridge.cpp) and its
[record](bridge.txt). Neither conclusion requires finding a matched
profile in any particular box.

**Scope of the right sweep.** The alternative itself holds at any
positive order with positive inward \(W\) at the end opposite the
flux choice, provided (1) holds at the **last** global node. Indeed
the proof below stops at the first node seen from the right, and
none of the flux exclusions uses the order. At higher orders a
separate count would be needed to place the left tests on the
correct nodal interval.

## Why the alternative suffices for a paired test

Suppose there is a match where the entire differential of the
[divided shot](../../../UNIFORM_SHOT.md#3-the-shooting-function)
at fixed \(K\) vanishes in both presentations. The
[two-cap rank argument](../positive_orders/positive_end.md#the-same-infinitesimal-field-from-both-ends)
applies unchanged at order two. It uses regularity of the two cap
germs and the fixed-\(K\) differential. In particular the left
variation is regular to first order, fixes the opposite slope and
induces a nonzero multiple of the right variation. Thus the columns
at the moving zero must be proportional by a single nonzero factor.
Indeed \(V_s=-10U\ne0\) at that zero, a translation of the endpoint
has no effect, and the correction from normalizing the opposite
\(Q\) by the square of its slope has zero variation. It follows that
the first alternative is impossible if the left column has
\(\delta b_*>0,\ \delta l_*<0\).

The first alternative is also impossible if a left sample between
the nodes has \(A,U>0\) and \(b>2.5\). On the remaining part up to
\(*\), \(G_{xxx}>0\) keeps \(G_x,G_{xx}>0\). A downward crossing
of \(b=2.5\) forces \(G\ge (2.5^2+4)/12>.85\) by
\(b_s=b^2/2+2-6G\). This comparison also verifies (1) for such
a sample with \(G>.65\). Indeed any later crossing of \(b=1.7\)
would give \(6G-4>1.7^2/4\), while the
[energy equation](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
with \(r=-b<0, a=A/G>0, h=(\log(GP))_s\) implies
\[
 6G-4 < r(a+h)-a^2+ah-h^2
       \le r^2/4+3ra/2-3a^2/4\le r^2/4 .
\]

Once the first alternative is excluded, apply (2). For any left
sample after the first node with
\[
 G_L>.65,\quad b_L>2.35,\quad 0<A_L<.17,\quad 0<U_L<.14,
                       \qquad B(Z_L)>0,                            \tag{3}
\]
the [relaxed order-one proof](../positive_orders/positive_end.md#relaxed-left-cut)
rules out the match. Here is why that proof, including its early
exclusions, still applies.

* After the first node \(W\) is positive up to \(*\), then negative.
  Thus \(G_{xx}\) increases and then decreases. Since \(U_R<0\) after
  \(*\), any left sample in (3) precedes \(R\), even if \(V_L\le0\).
  The scalar estimates on this segment use just this pattern,
  the bounds at the cuts and \(0<G<1\).
* The same holds for the two early exclusions of the relaxed proof
  when tested after the first node. In particular \(A_*>0\) and
  \(b_*<2.40, b_{s,*}<0\) already contradict (2). If \(A\) stays
  positive up to \(R\), a zero of \(b_s\) would have \(b_{ss}=-6A<0\).
  If instead \(A\) reaches zero, \(G\) then decreases to \(G_R>.85\).
  Neither case permits recovery to \(b_R>2.40\).
* The two fixed-\(Q\) fields are proportional by the same cap argument.
  The [160 exact matrix inequalities](../positive_orders/limit_cone.md#exact-verification)
  make \(e^{-2y/5} B(Z)\) strictly increasing for a nonzero field,
  where \(y=-\log Q\) and \(y_s=b>0\). The signs in (3) and (2)
  contradict this after multiplying by the square of the constant
  of proportionality.

One must still prove the required hypotheses and left tests using a
separate calculation from the selected end. The right sweep on its
own is a conditional result.

## Locating the first right node

In this section all variables are in the **inward right** direction.
Thus \(A,r=Q_x/\sqrt Q,U,V\) here equal \(-A,b,U,-V\) in the
global notation. Set
\[
 q=D/(p+D),\quad w=p+D,\qquad \lambda=D-2(1-g)(p-g)<0,
 \qquad u=U/\lambda,\quad v=-V/\lambda .
\]
The initial cut \(r=32\) precedes the first zero by the
[regular cap barriers](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section).
The pair \((u,v)\) never vanishes simultaneously by uniqueness.
For \(X=\sqrt{10}u,Y=v\), its lifted angle obeys
\[
   \theta_s=
 \frac{\sqrt{10}(X^2+G Y^2)-(5/2)rXY}{X^2+Y^2}.
\]
At \(v=0\) it is strictly increasing. On a step of length \(d\)
from \(r_0\) to \(r_1\), \(r_s=6G-2-r^2/2<0\) when \(|r|\ge3\).
Hence \(|r|\le\max(3,r_0,-r_1)\). The verifier checks \(v>0\)
at every sample used for a cut or node test, and
\[
 d\left(3.2+1.25\max(3,r_0,-r_1)\right)<3<\pi
\]
on each intervening step. This bounds the total angular variation.
Missing an excursion to negative \(v\) would require two consecutive
zeros, separated by \(\pi\) in angle, so the entire prefix has
\(v>0\). Failure of either strict check forces subdivision.

The node in (1) has negative inward \(A\). Before it, inward
\(G_{xxx}>0\) and \(G_{xx}\) strictly increases. The following
rejections therefore use only (1) and the prefix check.

1. If \(u<0\), then \(G_{xx}>0\), so \(A<0\) already.
   Once \(A<0\) anywhere on this prefix, it remains negative up to
   the node, because \(G_x\) decreases then increases and finishes
   negative. Thus \(G<.48\) is impossible on that part.
2. On the same decreasing part, \(r<1.5\) and \(G<.52\) prevent
   rising to \(1.5\), since \(6(.52)-2-1.5^2/2<0\).
   Also \(r<1.5\) and \(r_s<0\) prevent recovery because a zero of
   \(r_s\) has \(r_{ss}=6A<0\).
3. If \(r<-2, G<.48, G+A<.48\), consider any remaining positive
   portion of \(A\). There \(U<0\) by the first item and
   \(r<-2\) persists until \(G=.48\). Consequently
   \((G+A)_s=A(1+r/2)+U<0\). This prevents reaching \(.48\),
   and the decreasing part cannot reach it either.
   For \(r<-3\) the equation for \(r\) alone precludes recovery.

Before using the prefix check the code may reject \(G\notin(0,1)\),
\(GP\le0\) or violate a necessary
[flux condition](../positive_orders/next_sweeps.md#flux-orientation).
These rejections hold on the entire profile. With \(H=GP\) and
\(S=H_s\) from the [reconstruction](../positive_orders/negative.md#1-which-end-to-shoot-from),
the selected axis is the opposite one. Both signs
\(rH-S\) and \(GS+AH\) consequently reverse. Likewise the two
high rising exclusions use \(-r,-A\) in place of \(r,A\).

## Variation and arithmetic

The initial variation in \((g,q,w)\) is
\((-g,-3q(1-q),(2-3q)w)/16\). The
[degree-22 divided series](../zero_faces.md) and
[degree-14 flow](../zero_divided.md#dividing-through-the-affine-locus)
include the variation of \(l=\log\sqrt Q\), with \(\delta l_s=\delta r/2\).
Use the [step bound](../positive_orders/README.md#3-interval-cover-and-arithmetic)
with numerator .334, reducing the step to at most .079 when
\(u<0\) is certified. Both are within the previous .42 bound.
All variations of \(U,V\) include the derivative of the amplitude.

At a possible cut (2), convert to fixed \(Q\) in the right shot by
adding \(-2\delta l/r\) times the field to each variation. Negate
coordinates 2, 3 and 5 to enter the global orientation. Evaluate
the quadratic form by expanding around the interval center. Its
coefficient \(\max(0,-V_{\rm global})\) equals inward \(V\) here.

At a sample with \(0<V<5U\) the [node routine](axis_node.hpp)
can enclose the moving zero. Its state consists of the five
physical variables, their variations and \(\delta l\). On each
step of size \(1/64\), it checks a tube containing the initial box
plus all displacements bounded by that duration times the maximum
absolute vector field on the tube. Strict inclusion proves the
enclosure by the first-exit argument. The terminal box uses the
linear Taylor polynomial with the entire tube for the quadratic
remainder. Each tube that could contain a zero must have \(U>0\).
The routine collects the hulls of the outputs for all such tubes
until it proves negative terminal \(V\), with at most 17 steps.
At a zero the shift in time is \(\sigma=\delta V/(10U)\), since
\(V_s=-10U\) there. The reported variations are
\[
 \delta b_*=\delta r+\sigma(6G-2-r^2/2),\qquad
 \delta l_*=\delta l+\sigma r/2 .
\]
These are in global coordinates. The code rejects only strict
violations of (1), or records the four strict inequalities of the
first alternative. If a tube or sign test fails the ordinary step
can continue, subject to the same prefix check.

Since \(\lambda<0\), \(p>g,D<2p\), and the energy bound
\(8g^2p\le1\) gives \(g<1/2\). We use every closed square of the
\(64\times86\) mesh with side \(1/128\), covering \(0<q<2/3\).
The 56 intervals in \(w\) are the
[usual intervals](../positive_orders/README.md#3-interval-cover-and-arithmetic)
on \([-1,49]\), with **zero tilt**. The physical range is \(0<w<48\).
The angular upper bound \(1/256\) is exact in binary64.
The bisection depth limit 41 keeps the untransformed centers and
endpoints exactly representable. Subdivision preserves both
closed endpoints. The record has one row per panel with the
[section columns](../positive_orders/sections.md#5-interval-calculation-and-reproduction).
The penultimate count is the number of sampled states and the
last count is the number of cuts (2), included in the hit count.
The remaining hits certify the node alternative.

The completed sweep covers 5,504 squares and 308,224 initial boxes.
Its 954,185 terminal boxes include 497,081 node tests and 93,608
cuts (2). The 42,552,874 state samples do not count the separate
node tube steps. The maximum subdivision depth is 23.

## Replay

From the project root with Python, SymPy and Clang available, run

~~~sh
python3 -B research/detached/order_two/bridge.py --jobs 6
~~~

The [driver](bridge.py) checks the rational constants, phase
identity, energy estimate, node derivatives, extended matrices
and recorded tiling, then rebuilds the verifier and compares
every subdivision. Use the option <code>--records-only</code>
to skip the adaptive integrations. This proof is outside Lean.
