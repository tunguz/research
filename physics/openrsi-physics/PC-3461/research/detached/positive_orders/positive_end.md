# Comparing the two regular ends across the order-one node

Use ordered axes, \(\Lambda=-1,c=1\), and the [normalized axis
jets](README.md). This argument concerns positive order-one
profiles with \(K>0\). It gives a sufficient test for angular
regularity involving two short integrations from opposite ends.
There is no bound on the time between their cuts.

For the [complete order-one proof](sections.md), use the [relaxed
left cut](#relaxed-left-cut) and the [extended bounds](#extended-bounds).
The baseline and combined estimates provide alternative sufficient
tests. The extended estimate uses the excess integral derived in
the [wider comparison](#wider-bounds).

## The same infinitesimal field from both ends

Orient from the first axis, let \(dx/ds=\sqrt Q\), and use
\[
 Y=(G,A,b,U,V)=(G,\sqrt Q G_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W),
 \qquad W=G_{xxx}/G.
\]
The equations are
\[
 f=Y_s=(A,\ U-bA/2,\ b^2/2+2-6G,\ GV-bU,\ 3bV/2-10U).
\]
Here \(W\) starts positive, changes sign once and ends negative.
In inward unit-slope coordinates at either axis take the variation
\[
 \chi\colon (\delta g,\delta p,\delta D)=(-g,2p,-D)/16.
\]
It fixes \(t=\log K\) and \(\mathcal U=\log(g^2p)\). In coordinates
\((g,q,w)\) its components are
\((-g,-3q(1-q),(2-3q)w)/16\). Its \(h=-\frac12\log p\)
component is \(-1/16\).

Suppose at a match that \(dF|_{\ker dK}=0\), for the divided
shooting residual \(F\). The [comparison of defining
submersions](../zero_sturm.md#why-this-is-the-angular-test)
gives the same vanishing for \(d\tan\tau\), using the singular
angle at the opposite cap. Thus the left variation \(\chi_L\)
is regular at both ends to first order. The [cap rank equations
(2) and (3)](../../../ADS_ISOLAS.md#1-the-rank-equations)
give
\[
 \delta\mathcal U_R=0,\qquad \delta\kappa=0,\qquad
 \delta h_R\ne0
\]
for the right inward slope \(\kappa\) in the left normalization.
Indeed \(\tau=0\), \(\delta\tau=0\) and all fixed-\(t\) angle
derivatives vanish. If also \(\delta h_R=0\), the variation
would map to zero under the immersed map to
\((t,\mathcal U_R,2\sqrt3 h_R+4\tau,\tan\tau)\).
This is impossible since \(\delta h_L=-1/16\).

Consequently \(\chi_L\) induces a **nonzero multiple of
\(\chi_R\)** in the right unit-slope cap. The displacement of the
right endpoint can change. For this reason compare fields at
fixed \(Q\) on a segment with \(b>0\). A change from \(Q\) to the
right unit-slope variable \(Q/\kappa^2\) makes no difference
to first order because \(\delta\kappa=0\). Translation of the
volume coordinate disappears as well. By the regular jet
uniqueness and variational ODE uniqueness the two fixed-\(Q\)
fields are proportional by the same nonzero constant throughout
that segment. This reasoning only requires an infinitesimal
regular variation.

Use \(y=-\log Q\), \(l=\delta\log\sqrt Q\) at fixed elapsed \(s\).
In global coordinates the [corrected
field](../zero_slope_cone.md#3-comparing-at-fixed-q) is
\[
     Z=\delta Y+2l f/b,\qquad Z_y=DZ,\qquad D=\partial_Y(f/b).
\]
For a shot in the reverse direction, compute the correction
with its own signed \(b\), then multiply both the state and
the corrected field by \(\operatorname{diag}(1,-1,-1,1,-1)\).
In particular an inward right shot recording \(r=Q_x/\sqrt Q\)
has global \(b=r\). The sign change also applies to its derivative
according to the same convention.

If \(M(Y)\) is continuous and piecewise smooth at \(V=0\), with
\[
             D^\top M+MD+M_y-\rho M\succ0
\]
on both sides for some fixed \(\rho\), then \(e^{-\rho y}Z^\top MZ\)
is strictly increasing on this segment for a nonzero field.
The two values agree across the node by continuity. Hence a
strictly positive value at a left cut from \(\chi_L\) and a
nonpositive value at a right cut from \(\chi_R\) contradict
angular criticality. The unspecified scalar between the fields
is squared. The [matrix checks](limit_cone.py) use different
choices of \(M\). The same choice must work at both cuts.

## Ordering and selecting the two cuts

For the first version in global coordinates require at the left cut
\[
                 A_L>0,\qquad U_L>0,\qquad V_L>0
\]
and at the right cut \(V_R<0\). The subscripts in the remaining
argument indicate cuts, not axes. These cuts necessarily occur in
this order. Each is strictly before the node in its own shooting
direction. Two left cuts in opposite orientations are impossible.
Indeed \(G_{xx}\) increases up to the node from either end, so
positive \(U,A\) force strictly positive inward \(G_x\) at the
node. The two inward measurements there have opposite signs.
The [relaxed version](#relaxed-left-cut) instead allows the left cut
on either side of the node when \(U_R<0\).

Two right cuts in opposite orientations are likewise impossible
if \(G_R\ge .82,\ 0<b_R\le2.83\). In fact no such right cut
can be reached by shooting from the [flux-selected
axis](axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum).
To check this, work in the inward orientation with \(r=-b\)
in that orientation, so \(0<r\le2.83\). If \(A>0\), go forward
to its first zero. The warp increases and \(r_s=6G-2-r^2/2\)
keeps \(0<r\le2.83\) until then. Such a zero is necessary for
\(r\to-\infty\). For \(A\le0\) use the cut itself.

At this sample set \(a=A/G\le0,\ h=(\log(GP))_s,\ L=P/G\)
and \(J=K/(GP^2)\). The [energy](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
gives
\[
  0<6G+L+J-4=r(a+h)-a^2+ah-h^2 .
\]
Thus \(a+h>0\), then \(0<h<r\) and
\[
         J<2.83^2/4+4-6(.82)<2(.82)^3.
\]
This gives all three forbidden signs in the flux selection.
In particular one may first prove that any putative critical
match, in one orientation, reaches a right cut. Its other
orientation must then be the flux-selected one.

## Geometry between the cuts

The first two tests use \(b_L\ge2.4,\ b_R\le2.83\).
The combined and extended tests allow \(b_L\ge2.35\).
Since \(G_{xxx}=GW\), curvature is positive from the left cut
to the node and decreases strictly after the node. Its only
possible zero on the segment is after the node, from positive to
negative. The same is true of \(A\) by monotonicity of \(G_x\)
on the two curvature intervals. Hence
\(G\ge\min(G_L,G_R)\). Wherever \(A\le0\) on this segment,
\(G\ge G_R\).

Here are two consequences for \(B\) satisfying \(2.35\le B\le b_R\)
and \(G_R>(B^2+4)/12\).

* If \(b\le B\) and \(A\le0\), the equation \(b_s=b^2/2+2-6G\)
  prevents crossing back up through \(B\). At equality with
  \(A\le0\) the same conclusion holds, except at the right cut
  itself. Thus before that cut \(b\le B\) implies \(A>0\).
* While \(A>0\), a zero of \(b_s\) has \(b_{ss}=-6A<0\).
  Consequently \(b<B\) is possible only on an initial strictly
  rising part with \(G<(b^2+4)/12\). Otherwise \(b\) could not
  subsequently reach \(B\).

For the baseline test use \(B=2.6,\ G_R\ge.90\), and for the
wider test use \(B=2.4,\ G_R\ge.82\). Both give \(b\ge2.4\).
The combined test takes \(B=2.5,\ G_R\ge.86\), the extended one
\(B=2.35,\ G_R\ge.82\), both giving \(b\ge2.35\).
Also \(b\le2.83\) since \(b_s>0\) whenever \(b\ge2.83\).
Every bound above holds at the endpoints in weak form when needed.

There is a useful early exclusion in the flux-selected orientation
for any of the tests, assuming a right cut as above.
There can be no sample **before the right cut** with
\[
             A>0,\qquad 9/4\le b<B,\qquad b_s<0.
\]
The point precedes the right cut automatically if \(V>0\) there,
or if \(A_R,U_R<0\), since in this case \(A\) stays negative
from the right cut onward. Starting from the sample, \(b_s<0\)
persists while \(A>0\), so a first zero of \(A\) must occur
before the right cut in order to have \(b_R\ge B\).
At the zero \(G=M>( (9/4)^2+4)/12\). If this occurs before the
node, \(U\le0,\ V>0\), and at the zero we have
\(P_s=GV+2rU\) with \(r=-b\). If \(r\le0\) then \(P_s>0\),
contradicting the energy since \(6M>4\). Thus \(r>0\). The
same energy estimate as in the flux argument gives
\(J<r^2/4+4-6M\le3-3M<2M^3\) since \(b_s\le0\).
This again contradicts the flux choice. The zero cannot be
at the node because \(U>0\) there. A zero after the node
begins a decreasing part through the right cut, so
\(G\ge G_R\) on that part and \(b\) cannot cross up through
\(B\). This also proves the exclusion with no lower bound on
\(b\) when \(U>0\) or \(V<0\) at the sample, since the first
zero of \(A\) must then be after the node.

In particular, given \(U_R,A_R<0\), the combined test can
exclude either of the following conditions at any left sample,
without waiting for a left cut.
\[
 \begin{array}{ll}
 A>0,\quad (U>0\ \text{or}\ V<0), & b<2.5,\quad b_s<0,\\
 A>0\ \text{or}\ U>0\ \text{or}\ V>0, & b>2.83 .
 \end{array}
\]
In the first row \(A>0\) is required with either sign test.
Indeed after the right cut \(A,U,V\) all remain negative since
\(W<0\) makes \(G_{xx}\) strictly decreasing. Hence any sample
in either row precedes that cut. The first row was proved above,
and in the second row \(b\) could never come back to \(b_R\).
For the other tests replace \(b<2.5\) in the first row by
\(b<B\) with the corresponding \(B\).

## Baseline bounds

Require \(G_L\ge.60,\ A_L\le.17,\ U_L\le.14\), and
\[
           G_R\ge.90,\qquad b_R\ge2.6,\qquad -1\le V_R<0.
\]
In particular there is no need to assume a sign for \(A_R\) or
\(U_R\) for these bounds. Write \(j=V/U\) wherever \(U\ne0\).
Then
\[
           j_s=-10+\tfrac52 b j-Gj^2 .
\]

Before the node, \(U>0,\ V>0\) and \(j\) ends at zero.
For \(b\ge2.6\) one has \(j<2.6\), since at equality
\(j_s>-10+(3/2)(2.6)^2>0\). For \(b<2.6\) use
\(j<12b/(b^2+4)\). The barrier decreases as \(b\) increases
there, and at contact \(j_s>-10+18b^2/(b^2+4)>0\).
The first part of the barrier is larger than 2.6 at the join.
Thus \(j<3,\ Gj<b\), and \(U\) decreases. Between the node and
any zero of \(U\) both \(U,V\) decrease.

After such a zero \(j\) starts at positive infinity and stays
above 4. At \(j=4\),
\[
  j_s=-10+10b-16G>
   \begin{cases}
     -10+10b-16(b^2+4)/12,& b<2.6,\\
     -26+10b,& b\ge2.6 ,
   \end{cases}
\]
where the first lower bound is positive and the second
nonnegative. Hence \(V_s/V=3b/2-10/j>0\), so \(V\) decreases
throughout \(V<0\). With \(v_-=\min(V,0)\) this gives
\[
 \begin{gathered}
 -1\le V\le.42,\qquad v_-/4\le U\le.14,\qquad
 (5/26)v_-\le A\le.17,\\
 A\ge0,\qquad G\le(b^2+4)/12\qquad\text{if }b<2.6 .
 \end{gathered}
\]
For the upper bound on \(A\), use \(A_s=U-bA/2<0\) at
\(A=.17\). The lower bound is automatic until \(A\) becomes
negative. Afterwards \(b\ge2.6\) and \(U\ge V/4\).
At \(A=5V/26\), \(A_s\ge0\) while \(V_s<0\).

## Wider bounds

Here assume
\[
 \begin{gathered}
 G_L\ge.78,\quad A_L\le.17,\quad U_L\le.148,\qquad
 G_R\ge.82,\quad b_R\ge2.4,\quad -2\le V_R<0 .
 \end{gathered}
\]
The bounds are
\[
  -2\le V\le.47,\qquad v_-/3.6\le U\le.16,\qquad
  .14v_-\le A\le.17 .
\]
No sign of \(b_s\) is assumed. For \(c=1.07\) or \(1.5\), at
\(j=cb\),
\[
       j_s-c b_s=-10-2c+6cG+(2c-Gc^2)b^2>0.
\]
The minimum over the box is attained at \(b=2.4,\ G=1\).
Consequently \(j<1.07b\) before the node, and \(j>1.5b\ge3.6\)
after a zero of \(U\). The latter gives \(V_s/V>0\) there, so
\(V\) decreases throughout \(V<0\). At \(A=.14V\) in the part
with \(U<0\),
\[
    A_s-.14V_s=V\{(1+10(.14))/j-2(.14)b\}>0 .
\]
Before this part \(A>0\). This proves the lower bounds.

To estimate \(U\) before the node let \(e=Gj-b\), so
\(U_s=e U\). Wherever \(e>0\), \(e<.07b\), and
\[
 e_s=(A/G)(e+b)+b^2-2-4G+be/2-e^2
      \ \ge\ \tfrac23(b^2-5+b_s).
\]
The negative variation of \(b\) before the node is at most
\(.43\), since its derivative can only change from positive to
negative there. For an instant with \(e>0\), integrate this last
inequality over all remaining times with \(e>0\) up to the node.
The integral of \(e_s\) on this set equals \(-e\) at the
starting instant, by the derivative of the positive part.
Writing \(T\) for its remaining duration gives
\[
         e\le \tfrac23(.43-.76 T).
\]
As \(T\) decreases at speed one on the positive set, we obtain
\[
 \int e_+\,ds \ \le\
 \int_0^{.43/.76}\min\{.07(2.83),\tfrac23(.43-.76t)\}\,dt
 <.074.
\]
In particular \(U\le\exp(.074)U_L<1.077 U_L<.16\).
For positive \(V\) we use a second bound.
Indeed \(j<3\) before the node. At \(j=3\) the bound
\(j<1.07b\) forces \(b>3/1.07\), hence \(j_s>0\),
incompatible with \(j\) ending at zero. The maximum of \(V\)
is at the left cut or where \(j=20/(3b)\). Thus
\(V\le\max(3U_L,20(.16)/(3\cdot2.4))<.47\).
Finally \(A_s<0\) at \(A=.17\).

## Combined bounds

One can lower the minimum \(b_L\) by assuming
\[
 \begin{gathered}
   b_L\ge2.35,\quad G_L\ge.64,\quad A_L\le.17,\quad U_L\le.16,\\
   2.5\le b_R\le2.83,\quad G_R\ge.86,\quad -1.9\le V_R<0 .
 \end{gathered}
\]
Then
\[
 \begin{gathered}
 -1.9\le V\le.47,\qquad v_-/3.75\le U\le.16,\qquad
 .115v_-\le A\le.17,\\
 A\ge0,\quad G\le(b^2+4)/12,\quad U\ge v_-/4\qquad
   \text{when } b<2.5 .
 \end{gathered}
\]

For \(b\ge2.5\), at \(j=b\),
\[
               j_s-b_s=(2-G)(b^2-6)>0 .
\]
Thus before the node \(j<b\) on that part. Where \(b<2.5\),
use the constant upper barrier 2.9. It is above 2.5 at the
join and at contact
\[
 j_s>-10+(5/2)(2.9)b-(2.9)^2(b^2+4)/12>0.
\]
It is below \(12b/(b^2+4)\) on \(2.35\le b\le2.5\).
Thus \(Gj<b\) before the node, giving \(U\le.16\)
and \(V\le2.9(.16)<.47\). At \(A=.17\) we have \(A_s<0\).

In particular if a combined right cut is known to exist, then
at **any** earlier sample with \(A,U,V>0,\ b\ge2.35\)
one must have \(V<2.9U\). The upper barrier for \(j\)
used only these signs, the scalar bound \(G<1\) and the
right cut restrictions. Even at \(b\ge9/4\) such a sample
requires \(V<3U\), by using the baseline barrier
\(12b/(b^2+4)\) up to \(b=2.5\).

After a zero of \(U\), while \(b<2.5\) we again have \(j>4\)
since \(-10+10b-16(b^2+4)/12>0\). This is above \(1.5b\)
at the join. Where \(b\ge2.5\) the wider barrier \(j>1.5b\)
therefore applies, giving \(j>3.75\) throughout this part.
As in the wider proof \(V_s<0\) throughout \(V<0\).
Any negative \(A\) occurs at \(b\ge2.5\). On this part
at \(A=.115V\) we have
\[
    A_s-.115V_s=V\{(1+10(.115))/j-2(.115)b\}>0.
\]
This proves the lower bounds.

## Extended bounds

Finally the conditions
\[
 \begin{gathered}
 b_L\ge2.35,\qquad G_L\ge.65,\quad A_L\le.17,\quad U_L\le.14,\\
 2.35\le b_R\le2.83,\qquad G_R\ge.82,\quad -2\le V_R<0
 \end{gathered}
\]
give
\[
       -2\le V\le.5,\qquad v_-/3.5\le U\le.17,\qquad
       .16v_-\le A\le.17 .
\]
Use the wider comparison with \(c=1.17,1.5\), for which
\(-10+4c+(2c-c^2)(2.35)^2>0\) in each case. Thus \(j<1.17b\)
before the node. At \(j=3\) this forces \(b>3/1.17\), giving
\(j_s>0\), so again \(j<3\). The excess \(e\) on its positive
set is below \(.17 b<b/2\), so the same integrated bound gives
\[
     \int e_+\,ds\le\int_0^{.48/.5225}\tfrac23(.48-.5225t)\,dt
        =\frac{.48^2}{3(.5225)}<.147 .
\]
It follows that \(U\le e^{.147}(.14)<.163\) and
\(V\le3(.163)<.5\), with \(A_s<0\) at \(A=.17\).
After the zero of \(U\) we have \(j>1.5b>3.5\),
so \(V_s<0\) there as well as between the node and this zero.
The lower bound on \(A\) follows as before from
\(.16(2(2.35)(3.5)-10)>1\).

## Relaxed left cut

The extended test also works with these cut conditions in the
common orientation.
\[
 \begin{gathered}
 b_L\ge2.35,\quad G_L\ge.65,\quad 0<A_L\le.17,\quad 0<U_L\le.14,\\
 2.40\le b_R\le2.83,\quad G_R\ge.85,\quad
 U_R<0,\quad -2\le V_R<0 .
 \end{gathered}
\]
There is **no sign restriction on \(V_L\) or \(A_R\)**.
By \(V_R<0\) the right cut is after the unique node of \(W\).
Since \(G_{xx}\) is strictly decreasing from the node onwards,
\(U_R<0\) and \(U_L>0\) put the final zero of \(G_{xx}\) strictly
between these two cuts, even when \(V_L\le0\).

For \(V_L>0\) apply the extended proof directly. Otherwise \(G_{xx}\)
decreases throughout the segment, so the same monotonicity of \(G_x\)
on the two curvature intervals applies. In particular the
[geometric bounds](#geometry-between-the-cuts) with \(B=2.40\)
give \(2.35\le b\le2.83\) and \(G\ge.65\). From the left cut up to
the zero of \(U\), we have \(V\le0,\ U\ge0\), so both \(U,V\)
decrease. After this zero the previous estimate \(j>1.5b>3.5\)
still applies, since it uses only the bounds on \(b,G\) and starts
from \(j\to+\infty\). Hence \(V\) decreases all the way to \(V_R\).
The upper bound on \(U\) follows from \(U\le U_L\), the lower
one from \(j>3.5\) when \(U<0\). The two barriers for \(A\)
are unchanged. This proves all [extended bounds](#extended-bounds)
on the segment, so the extended matrix test applies with the
actual \(V_L\) in its coefficients.

Even before finding such a left cut, the existence of this right
cut excludes both rows below at any sample in the global orientation.
\[
 \begin{array}{ll}
 V>0\ \text{or}\ U>0\ \text{or}\ (A>0\ \text{and}\ G<.85),
     & b>2.83,\\
 A>0\ \text{and}\ [U>0\ \text{or}\ (V<0\ \text{and}\ G<.85)],
     & b<2.40,\quad b_s<0 .
 \end{array}
\]
Indeed at and after the right cut \(V,U<0\), so \(G_x\) decreases
strictly. A later sample with \(A>0\) must therefore satisfy
\(G\ge G_R\ge.85\). Both rows thus locate the sample strictly
before the right cut. The first row contradicts \(b_s>0\) at
\(b\ge2.83\). For the second, \(b_s<0\) persists while \(A>0\),
so there must be a first zero of \(A\) before the right cut.
Since either \(U>0\) or \(V<0\) at the sample, this zero must
be after the node and \(G\) then decreases to the right cut.
Thus \(G\ge G_R\) from this zero to the right cut, precluding
an upward crossing of \(b=2.40\). This argument allows either
sign of \(A_R\) and does not require flux selection.

All decimal constants are exact rationals. For the algebraic identities
and rational inequalities run

~~~sh
python3 -B research/detached/positive_orders/positive_end.py
~~~

The [checker](positive_end.py) does not integrate trajectories.
These estimates and the two-end comparison are outside Lean.
