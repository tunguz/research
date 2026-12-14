# Lower bound on the axis volume in the intermediate band

The [full estimate](#5-extension-in-the-ordinary-axis-coordinates)
proved below is \(t>51/1024=0.0498046875\).
First we prove a lower bound directly from the positive axis jets.

**Computer-assisted theorem.** Suppose \(0<K<32/729\) and the upper
homogeneous root satisfies \(|m-7/16|\le1/1024\). Every nonconstant
regular stable half-line, including any on a separate component, has
\[
 \boxed{\qquad t=\frac{G(0)^2P(0)}{2m^3(1-m)}>\frac1{32}.\qquad}      \tag{1}
\]
The result holds over the entire second axis coordinate in
[the intermediate-band tests](MIDDLE_FLOW.md). It does not require
a direction or sign assumption. In particular all the remaining
questions about separate components on this band can be restricted
to the part above this floor. The theorem is outside Lean.

## 1. A compact rectangle of jets

Take \(x\) increasing from the regular axis, \(Q(0)=0,\ Q_x(0)=1\).
Write
\[
 A=2m^3(1-m),\qquad K=8m^3(1-m)^2(1-2m),\qquad
 g=G(0),\quad P_i=P(0),\quad D_i=\frac K{2gP_i}.
\]
Throughout the band \(K>1/40,\ A<1/10\), by substitution of the
endpoints in the decreasing and increasing functions respectively.
The [finite jet bound](TAIL_FACES.md#1-the-finite-domain) gives
\(0<g<1,\ g/2+3P_i/16+D_i/48\le1\).
Consequently \(P_i>1/(40\cdot96)>2^{-12}\) and \(P_i<8\).
For any proposed counterexample,
\[
 P_i D_i^2=\frac{K^2}{4At}\ge\frac{8K^2}{A}>\frac1{20}.
\]
Thus \(D_i>2^{-4}\), and \(D_i<64\).
Cover the rectangle by the 150 products
\[
 [2^i,2^{i+1}]\times[2^j,2^{j+1}]
 \times[7/16-2^{-10},7/16+2^{-10}],\qquad
 -12\le i\le2,\quad -4\le j\le5 .
\]
Here the slots are \(P_i,D_i,m\), with \(g=K/(2P_i D_i)\).
Use the jet and volume bounds to discard whole boxes when possible.

## 2. A polynomial flow from the first cut

For the finite flow the
propagated variables are the six scalar data
\[
 (Q,R,G,F,Y,S)=(Q,Q_x,G,G_x,G_{xx},QG_{xxx}/G).
\]
They are regular at very small axis volumes. With \(dx/d\theta=Q\)
and a dot denoting \(d/d\theta\), the [mode equations](TAIL_FACES.md#1-the-finite-domain)
give the quadratic system
\[
 \begin{aligned}
 \dot Q&=QR,&\dot R&=6QG-2Q,&\dot G&=QF,\\
 \dot F&=QY,&\dot Y&=GS,&\dot S&=-2RS-10QY .
 \end{aligned}                                                   \tag{2}
\]
For a stable shot \(Q>0\) for all \(x>0\), and any certified finite
step in (2) has finite displacement in \(x\) by boundedness of \(Q\)
on that step. Thus the comparison at a finite cut is legitimate even
though the total available \(\theta\)-time to infinity can be finite.

At the axis
\[
 F(0)=P_i-2g(1-g),\qquad
 Y(0)=D_i-2(1-g)(P_i-g),\qquad (G_{xxx}/G)(0)=-10Y(0)/3.
\]
Use the [regular series](TAIL_FACES.md#4-reaching-the-first-cut-from-the-axis)
to reach \(x=1/4,1/8\) or \(1/16\). Each box either has a validated
continuation through the required cuts or is bisected. No numerical
guess of a threshold or crossing time enters the argument.

## 3. Three tests at interior cuts

**Volume and size.** On a nonconstant stable shot,
\(0<G<1\) and \(0<B=G^2P<A\). Writing \(L=P/G\), the equation
\((Q(\log G)_x)_x=L+2G-2\) gives
\[
 \begin{aligned}
 B&=G\left(2G^2(1-G)+QGY+RGF-QF^2\right),\\
 B_x&=(4-2G)G^2F+2RG^2Y+G^3 S+RGF^2-QF^3 .
 \end{aligned}
\]
The derivative follows by (2). A violation of \(B<A\) or \(G<1\)
is sufficient.

**Growth of \(G\).** Let \(a=QF/G\). At a cut with \(F>0\), take
positive lower bounds \(a_0,G_0\) for \(a,G\). On successive
\(x\)-intervals of length \(\delta=1/16\) use
\[
 a_{j+1}=a_j+2\delta(G_j-1),\quad
 h_j=\frac{\delta a_{j+1}}{\overline Q_j},\quad
 G_{j+1}=G_j(1+h_j+h_j^2/2),
\]
only continuing when \(a_{j+1}>0\). The number \(\overline Q_j\)
bounds \(Q\) from above on the interval. Use \(Q_{xx}\le4\) and
the larger endpoint value of \(Q+Ry+2y^2\) for displacement \(y\)
from the cut. As long as \(G_j\le1\), the differential inequality
\(a_x>2(G-1)\) keeps \(a\) positive on the step, since until a
first zero \(G\ge G_j\). Hence \(a\ge a_{j+1}\) there. Integration
of \((\log G)_x=a/Q\) proves the proposed next lower bound on \(G\).
A lower bound exceeding 1 excludes stability. At most 16 such
comparisons are attempted per cut.

**Volume rate.** Apply (9) of
[the global radial estimates](MID_RADIAL.md#5-a-linear-rate-estimate-and-the-exact-comparison-function).
Set
\[
 z=3m-1,\quad b=3m/(2-m),\quad
 h=(1/4-b^2/12)/2+b/4,\quad \lambda=m(3-b)/(6z),\qquad
 u=B/A,\quad w=u^\lambda .
\]
In the notation there, \(e^{-\alpha M}=w\), and
\(h_s\) of that note equals \(\sqrt Q(F/G-B_x/(2B))\).
Substitution into (9) and multiplication by positive factors gives
\[
 \frac R2+\frac{bQF}{2G}
 +2\sqrt{Qz}\,(G/m)^{b/2}u^{\lambda-h}
 -\left(h+\frac{\lambda w}{1-w}\right)\frac{QB_x}{B}>0.           \tag{3}
\]
The factor \(QB_x/B\) is positive on stable shots. For verification
use \(0<\lambda-h,\ b/2+\lambda-h<1,\ \lambda<17/32\), also checked
by intervals. The product in the third term is at most
\[
   1+\tfrac b2(G/m-1)+(\lambda-h)(u-1)
\]
by weighted AM–GM. In the last term \(w\ge u_{\rm low}^{17/32}\)
for any positive lower bound \(u_{\rm low}\le u<1\).
This power uses just two factors obtained by repeated square roots.
An upper bound below zero in the resulting relaxed (3) excludes the
entire box. This test can detect excessive volume growth long before
the volume itself exceeds \(A\).

## 4. Verification

Run the following in this directory with Python 3 and a C++20 compiler.

~~~sh
python3 -B floor.py --jobs 3
~~~

The [generator](floor.py) uses the [same arithmetic](middle_flow.py)
as [the finite flow](MIDDLE_FLOW.md#6-arithmetic-and-replay), with
the same source digest check, binary64 assumptions, compiler flags
and underflow test. Its [cover](floor.cpp) uses the following changes.

* The two input slots called \(X,t\) by the shared code now contain
  **\(P_i,D_i\)**. Neither slot is the volume ratio in (1). The
  initial series uses order 16 for \(Y,W=G_{xxx}/G\), order 18
  for \(G\) and order 19 for \(Q/x\). The center is evaluated with
  intervals and the three first partials over the full input box,
  each weighted by \(2^{-14}\) in the series tail estimate. Use
  the mean value theorem to enclose the full box in the initial
  six-dimensional frame.
* Replace the vector field and its nonnegative majorant by the
  six equations (2). Each Taylor step uses degree 13 and the same
  [absolute-sum tail estimate](TAIL_FACES.md). Here all nonlinear
  coefficients are integers of magnitude at most 10. The propagated
  frame has six columns, with interval inversion for each change of
  basis. The auxiliary tangent variables do not enter any exclusion.
* Every accepted leaf is an input exclusion or an interior cut
  exclusion. Every failed attempt, including an enclosure failure,
  requires both children. Splits are dyadic with an exact center
  check. Work or depth exhaustion fails the run. The driver requires
  success for all 15 strips of 10 starting boxes each.

The replay gave 915,252 nodes, comprising 20,771 input exclusions,
436,930 finite-flow exclusions and 457,551 split nodes. It checked
9,220,929 flow states and reached maximum bisection depth 21. No
box remained unresolved. These counts depend on the subdivision
heuristics. The conclusion is the lower bound (1), without a count
of stable shots above the bound.

## 5. Extension in the ordinary axis coordinates

**Stronger bound.** In the band of (1) every nonconstant regular
stable half-line satisfies \(t>51/1024\). This uses the preceding
certificate and the following additional computation. The [extended
generator](floor_ext.py) reuses the exact same polynomial flow (2).
The [extension checker](floor_ext.cpp) now uses the ordinary
coordinates of [the intermediate test](MIDDLE_FLOW.md),
\[
 g=m X\sqrt t,\quad P_i=2m(1-m)/X^2,\quad
 D_i=2m(1-m)(1-2m)X/\sqrt t .
\]
By (1) and \(g<1\), \(X<32^{1/2}/m<13\). Also \(X>1/4\) by
\(P_i<16/3\). The initial \(X\)-intervals cover \([1/4,13]\),
with mesh \(1/4\) in rows 8–11 and \(1/32\) thereafter. Each
starts with the entire \(m\) band. Rows 8–11 cover
\([j/256,(j+1)/256]\) in \(t\), and from row 12 onward each row
continues the preceding one at half the width.

In the extension only \(G<1,\ B<A\) and the rate test are used in
the flow. To retain correlations, set
\[
 w_0=u^{17/32},\qquad C=1+\tfrac b2(G/m-1)+(\lambda-h)(u-1).
\]
After replacing \(w\) by the lower bound \(w_0\) and using \(C\)
as above, clear the positive multiplier \(GB(1-w_0)\) in (3).
The test is now
\[
 (RG/2+bQF/2+2G\sqrt{Qz}\, C)\,B(1-w_0)
        -\big(h+(\lambda-h)w_0\big)GQB_x>0 .
\]
Evaluate this expression using the same affine forms and error
accumulators as the Taylor coefficients. The six columns of the
enclosure are first multiplied by their interval radii, so the
six inputs lie in \([-1,1]\). The product rule retains the constant
and linear terms and bounds the product of deviations by their
absolute bounds. For a square root use the exact identity
\[
 \sqrt{a+\epsilon}
   =\sqrt a+\frac{\epsilon}{2\sqrt a}
        -\frac{\epsilon^2}{2\sqrt a(\sqrt a+\sqrt{a+\epsilon})^2}.
\]
The checker uses a symmetric interval for the last term. A failure
to certify the positive domain of any required square root leads
to subdivision. Reusing a parameter as an independent interval
in the test can only enlarge its range.

Replay the extension with the same assumptions as section 4.

~~~sh
python3 -B floor_ext.py --jobs 4
~~~

| Row | Upper endpoint of \(t\) | Initial boxes | Nodes | Flow states tested | Maximum depth |
|---:|---:|---:|---:|---:|---:|
| 8 | \(9/256\) | 51 | 32,939 | 372,224 | 14 |
| 9 | \(10/256\) | 51 | 54,581 | 660,361 | 14 |
| 10 | \(11/256\) | 51 | 121,623 | 1,643,639 | 16 |
| 11 | \(12/256\) | 51 | 393,695 | 6,581,850 | 19 |
| 12 | \(25/512\) | 408 | 820,912 | 17,224,544 | 19 |
| 13 | \(51/1024\) | 408 | 2,591,986 | 77,969,793 | 22 |

Combining both runs, all 1,170 initial boxes were resolved in
4,930,988 nodes and 113,673,340 flow-state tests. Of the 2,466,079
leaves, 20,973 were excluded from the initial data and 2,445,106
from a finite continuation. These totals are for the recorded
subdivision, whose costs increase rapidly in the last row. The
options `--first j --last k` run exactly rows \(j\) through \(k-1\)
of the extension. The same result follows by replaying disjoint
consecutive ranges with union \(\{8,\ldots,13\}\). The upper
endpoint \(51/1024\) is a certified lower bound on the axis ratio.
No claim is made that it is the exact infimum.
