# Fixed-level extrema of the modified comparison

Write \(a=1-h\), with \((a,h)\) the inward slopes normalized to sum
to one, and set
\[
 J=\tfrac32F_1=\log K-\gamma\log K_{\rm aff}-\log(ah),
 \qquad \gamma=\sqrt2.
\]
Here \(K_{\rm aff}\) is the
[same-slope affine constant](structural_slope.md). On a smooth
piece of the matching space where \(d\log K\ne0\), stationarity
of \(F_1\) on a fixed-\(K\) slice is equivalent to
\[
                   dF_1=G_*\,d\log K.                     \tag{1}
\]
The single number \(G_*\) is the derivative of \(F_1\) along **any**
variation with \(d\log K=1\). A full local maximum must be a
slice maximum and have \(G_*=0\). Thus a sign test for \(G_*\)
only needs to work on slice maxima. This test needs separate
treatment at a singularity of the projection to \(K\).

## 1. Exact order-four count on the upper angular strip

The [expanded strip](four_capture.md) proves the same conclusions
for \(K_4(1-1/16384)\le K<K_4\). The proof here supplies the
argument and estimates for the original strip.

**Theorem.** At every
\[
 \frac{92926185}{2147483648}\le K<K_4=\frac{45375}{1048576},
\]
there are exactly two slice maxima and two slice minima of \(F_1\)
at order four. Each sign has one of each. All are non-affine and
nondegenerate on the slice. At the maxima \(G_*<-11\), and at the
minima \(G_*>2/5\). In particular the slice maximum value is strictly
decreasing and the slice minimum value strictly increasing as
functions of \(K\) on this interval.

Use the [order-four band proof](four_band.md) with
\(b=1/16\), coordinates \((s,z)\), \(\Phi=(K/K_4-1)/b^2\),
and \(r=\log(h/a)\). Each level including the two resonances
is one strictly convex oval in the disk of radius .042. In this
section \(H\) denotes the mean called \(h\) in that disk proof.
Its bounds and the [additional rational checks](four_search_peak.py)
give
\[
 \begin{aligned}
 &7I<-D^2\Phi<35I,\qquad
  8.3<-\Phi_{ss}<9.2,\quad 32.2<-\Phi_{zz}<33.1,\quad
  |\Phi_{sz}|<.5,\\
 &.594<J_{ss}<.85,\qquad -60b^2<J_{zz}<-20b^2,
                   \qquad |J_{sz}|<.08.
 \end{aligned} \tag{2}
\]
We justify the extra entries below. The gradients of both \(J\)
and \(\Phi\) vanish at the center by simultaneous reflection.

At a slice critical point put
\[
 \nabla J=k\nabla\Phi,\qquad
 k=\frac{3b^2 G_*}{2(1+b^2\Phi)}.
\]
The slice Hessian on a tangent \(v\) equals
\((D^2J-kD^2\Phi)[v,v]\). Integrating from the origin against
\((s,-z)\) cancels the mixed terms in the first derivative identity,
so that
\[
 .594s^2+20b^2z^2<sJ_s-zJ_z=k(s\Phi_s-z\Phi_z),\qquad
 -9.2s^2+32.2z^2 < s\Phi_s-z\Phi_z < -8.3s^2+33.1z^2.
\]
In particular \(k\ne0\).

* If \(k>0\) then \(k>20b^2/33.1\) and \(|s|<2|z|\). As
  \(1+b^2\Phi>.9998\), this gives \(G_*>2/5\). The tangent
  \((1,w)\) with \(w=-\Phi_s/\Phi_z\) has \(|w|<.61\) by integrating
  the Hessian bounds in (2). The slice curvature is greater than
  \(.594-.16|w|-60b^2 w^2>0\).
* If \(k<0\) put \(p=-k>.594/9.2\), giving \(G_*<-11\). The
  \(z\) equation, integrated from the origin, gives
  \[
      (32.2p-60b^2)|z|\le(.08+.5p)|s| .
  \]
  Thus \(|z|<.062|s|\). The tangent \((w,1)\) with
  \(w=-\Phi_z/\Phi_s\) has \(|w|<.32\) and the slice curvature is
  below \(.85 w^2+.16|w|-7p<0\).

As the unit tangent winds once monotonically around the circle,
these horizontal and vertical cones give four disjoint arcs,
two for each kind of critical point. An arc cannot contain two
critical points of its kind, since a critical point of the other
kind would lie between them. The extrema exist and simultaneous
reflection pairs each of them without fixed points, giving exactly
two of each. Neither tilted resonance is critical. There
\(d\log K_{\rm aff}=d\log K\) by the
[angular gap](../../../ADS_ANGULAR.md), and \(dr\) is independent
of \(d\log K\) by the [transverse sign theorem](../../../AFFINE_SIGN.md).
Thus the slice derivative of \(-\log(ah)\) is nonzero there.
Reflection exchanges the two signs at this even order. Finally
slice nondegeneracy gives smooth local extremizing branches, and
(1) gives the asserted derivatives of their values.

### Mixed derivative estimates

All checks after the [angular disk](four_band.md#4-curvatures-and-the-stationary-equation)
are in [four_search_peak.py](four_search_peak.py). The quadratic
coefficients there and the Hessian drift below .4 give the bounds
on \(\Phi\) in (2), as well as \(\|D^2r\|<.4\).
Together with \(r_s(0)=-5\sqrt3/8,\ r_z(0)=0\), this gives
\(|r_s|<1.1,\ |r_z|<.017,\ |r|<.047\).
For \(H\) each Hessian entry at zero has modulus below .386.
With \(R=.134,\ d=.042,\ e=.003\), the degree 4 to 28 cost per
entry is at most
\[
 .007\max_{4\le j\le28}\frac{j(j-1)d^{j-2}}{R^j}
\]
by the absolute coefficient bound in the disk proof. Add
\(2\cdot .047((d+e)/R)^{30}/e^2\) for the remaining terms by
Cauchy's estimate on lines and polarization. This gives
\(|H_{ij}|<.86,\ |H_i|<.052,\ |H|<.0016\).

Write \(P(M,u)=\log K_{\rm aff}\) in the
[two-moment formula](tilt_direct.md#1-coordinates-and-positive-curvature)
with \(M=5(1+bH)/16,\ u=b(1-b)s/\sqrt3\).
On \(.3124<M<.3126,\ |u|<.00143\), the six log factors give
\(|P_M|<2\) and each second derivative below 65 in modulus.
Here \(|M_{ij}|<.017,\ |M_i|<.0011,\ |u_s|<.034,\ u_z=0\).
Use the chain rule for the \(ss,sz\) entries, bounding the
slope term \(2\log(2\cosh(r/2))\) by
\((|r_i r_j|+|r||r_{ij}|)/2\) after two derivatives. The
\(ss\) term of \(\log K\) is negative and its mixed term is
bounded by
\[
 \frac{.5 b^2}{.9998}+\left(\frac{35d b^2}{.9998}\right)^2 .
\]
These give the remaining entries in (2). The lower \(ss\)
and both \(zz\) bounds for \(J\) come directly from the disk proof.

For the upper strip, replay both checks with Python, python-flint,
SymPy and C++17 under the arithmetic assumptions in the disk proof.

~~~sh
python3 -B research/detached/general/four_band.py
python3 -B research/detached/general/four_search_peak.py
~~~

## 2. Three possible limiting derivatives at each fixed order

**Theorem.** Fix \(n\ge2\), including order four. Along any
sequence of slice critical points satisfying (1) on the regular
matching locus with \(d\log K\ne0\) and \(K\downarrow0\), the
distance of \(G_*\) to the following set tends to zero.
\[
       \left\{\tfrac23(1-\sqrt2),\quad
               \tfrac23,\quad \tfrac13(1-\sqrt2)\right\}.       \tag{3}
\]
In particular \(|G_*|>1/8\) for all sufficiently small positive
\(K\) at this order. There is no explicit cutoff here.
For order four the [regular circle theorem](../../../CC_ORDER_FOUR.md)
makes the projection regular throughout a sufficiently small strip.

### Comparable slopes

The [fixed-order compactness and simple-end classification](../../../ADS_COMPONENTS.md)
give only A–C, B–C or C–C up to reflection, since the two limits
with \(P/G=0\) have orders zero and one. In the unit inward jets
\((g,P_0,D_0)\), the faces A, B, C respectively have
\(D_0=0,P_0=0,g=0\). All other jets are positive.

At A–C and B–C the [simple-end graph theorem](../../../SIMPLE_RAYS.md)
gives analytic coordinates \((K,t)\) through the limiting match,
using the divided sheet at an affine resonance. At A–C the length
at zero is \(\ell=2h-a\), so
\[
     m+q=(\ell-2+3a)/(3\ell)=0,
     \qquad m=(2-1/\ell)/6,\qquad q=(1-2h)/(2\ell).
\]
Consequently \(K_{\rm aff}=K U(K,t)\) for an analytic \(U\).
The [sharp angular comparison](../../../ADS_ANGULAR.md) gives
\(U\ge1\) up to the limit. In (1) evaluate on \(K\partial_K\)
at fixed \(t\). The terms from \(\log U\) and \(\log(ah)\) vanish
in the limit, leaving \(G_*\to2(1-\gamma)/3\).

At B–C the length is \(\ell=2h+a/2\) and \(K_{\rm aff}>0\)
at the limit. For the last assertion use the upper left
\(2\times2\) block of the [cubic pencil](../../../ADS_PENCIL.md#1-nested-symmetric-matrices).
The third coordinate decouples since \(J_{\rm flux}=K/(GP^2)=0\)
in the limiting interior. The off-diagonal entry of the block is
\(\sqrt{QP/G}>0\), so its larger eigenvalue has strictly positive
derivative \(6G|v_1|^2\) for a unit eigenvector \(v\).
The endpoint diagonals of the block are
\[
 (4a,-2a)/3,\qquad (2\ell-h,2\ell+2h)/3.
\]
Indeed the endpoint values of \(Q(\log G)'\) are \(0,-h\) and
those of \(Q(\log GP)'\) are \(a,-2h\), by the simple-end
exponents. Thus \(\ell+h>2a\), and \(\ell+a>2h\) already follows
from the length. Hence \(m>|q|\), giving the assertion.
The same derivative \(K\partial_K\) now gives \(G_*\to2/3\).

At C–C one has \(\ell=2\), so \(m=1/4>|q|\). Here is a proof
of \(G_*\to2/3\) even without a regular chart at the limit.
In the [compact analytic jet charts](../../../ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes)
the smooth matching locus and the condition (1) are subanalytic.
This follows by writing the differentials of logs as rational
expressions in analytic functions and their derivatives. If the
claimed convergence fails, select an analytic arc approaching the
limiting jets with \(|G_*-2/3|\ge\delta>0\), by
[analytic curve selection](structural_slope.md#5-excluding-the-boundary-at-every-order)
on the projected set of such jets. On the arc
\(K=c v^p(1+O(v))\) with \(c>0,\ p>0\), and
\(K_{\rm aff},ah\) are analytic units. Evaluating (1) on
\(v\partial_v\) gives \(G_*(p+O(v))=2p/3+O(v)\), impossible.
The same argument works on a finite subanalytic stratification
by restricting (1) to the tangent of each stratum.
In particular no uniform inverse bound on a radial shooting
derivative is needed for this limit.

### Unbounded slope ratio

Orient so \(a\to0\). At each fixed order, in the
[three vertex charts](../../../SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio)
put \(D=\epsilon\partial_\epsilon\), \(-1<\rho<1\). We have
\[
 K=\Omega_\alpha^2\epsilon^2(1-\rho^2),\qquad
 a=c_\alpha\epsilon(1+o(1)),\qquad
 K_{\rm aff}=\frac{a}{32}P_\alpha(\rho)(1+o(1)),
 \qquad
 (P_0,P_1,P_2)=(1+\rho,2+2\rho,3+\rho).
\]
The relative errors here tend uniformly to zero through two
derivatives in \(D,\partial_\rho\). To spell out the extra
derivative in the [comparison expansion, (12)–(13)](structural_slope.md#the-other-end-of-the-slope-range),
the bracket multiplying \(1-\rho^2\) in (13) is
\[
 VZ_L+\frac{h}{a}VZ_R,\qquad V=D-\rho\partial_\rho.
\]
There \(Z_L=C_L+o(1)\), \(Z_R=C_R+c_R\epsilon\rho+o(\epsilon)\).
These expansions with three weighted derivatives follow by
Cauchy estimates on smaller complex neighborhoods in the
[holomorphic passage proof](../../../ADS_PASSAGE.md#4-the-passage-estimate)
and the analytic implicit equation for the exterior root.
The same estimates apply to the relative scale error in
\(a\) by the [incoming scale calculation](../../../TAIL_EXTERIORS.md#the-incoming-scale).
As \(V(\epsilon\rho)=0\), the bracket is \(o(1)\) through
two derivatives. The factor \((1-\rho^2)/P_\alpha\) extends
smoothly to both sides. Thus even at a vanishing side the claimed
relative estimate follows.

The vector \(W=\rho D+(1-\rho^2)\partial_\rho\) is a nonzero
slice tangent. Uniformly, with one weighted derivative,
\[
 WJ=-(1+\gamma)\rho-\gamma(1-\rho^2)P_\alpha'/P_\alpha+o(1).
\]
At types zero and one this is \(-\rho-\gamma+o(1)<0\).
There are **no slice critical points** near either vertex.
At type two it is
\[
 -\frac{\rho^2+3(1+\gamma)\rho+\gamma}{3+\rho}+o(1).
\]
The numerator is strictly increasing on \([-1,1]\), with a single
simple root \(\rho_*\simeq-0.200831\). Outside a small neighborhood
of the root the signs persist. In that neighborhood solve for
\(\epsilon=\sqrt K/(\Omega_2\sqrt{1-\rho^2})\).
Here \(W\) is \((1-\rho^2)\) times the derivative at fixed \(K\).
The derivative of \(WJ\) along this slice is strictly negative
after shrinking, so there is **exactly one nondegenerate slice
maximum** in this chart at every sufficiently small \(K>0\).
Its \(\rho\) tends to \(\rho_*\). Since \(D\log K=2\), at this
maximum \(G_*=DF_1/2=(1-\gamma)/3+o(1)\). This proves (3).
The exclusion at types zero and one holds also at orders zero
and one for the charts present there.

### Where could a positive derivative at a slice maximum come from?

At order four, a sequence of slice maxima with \(K\downarrow0\)
and \(G_*>0\) would have to approach a **critical point of the
slope ratio on the B–C or C–C boundary line**. A nondegenerate
minimum of that ratio on B–C with \(h/a>6/5\) is also excluded.

Indeed (3) and its proof leave just these two faces. In each
case analytic coordinates \((K,t)\) hold up to the limiting match
by the two regularity results cited above. On each face the
restriction of \(J-\log K\) depends only on the slope ratio.
Write \(b=h/a\). On B–C, \(b>1/2\) by the pencil argument, and
substitution of the length gives
\[
 K_{\rm aff}=64 b^2 (4b^2-1)(1+b)/(1+4b)^6 .
\]
Writing \(D_b=b\partial_b\) yields
\[
 D_b^2\log K_{\rm aff}
 =-\frac{16b^2}{(4b^2-1)^2}+\frac b{(1+b)^2}
                      -\frac{24b}{(1+4b)^2}<0 .
\]
Since \(-\log(ah)\) is strictly convex in \(\log b\), the face
function is strictly convex there, with positive second derivative.
Its derivative is negative at \(b=1\) and positive at \(6/5\),
as follows by direct substitution. On C–C the affine constant
is a positive constant times \(ah(2+ah)\), so the face function
has strictly positive second derivative in \(h\).

If the slope ratio were regular on the face, vanishing first
derivative and nonpositive second derivative along \(t\) would
contradict these signs. At the indicated B–C minimum, the first
derivative of the face function in \(\log b\) is positive and
the second derivative of \(\log b\) in \(t\) is positive. This
again contradicts the required second derivative. This reduction
does not determine the critical points of the two boundary ratios.

## 3. The fixed-level test changes sign at the known saddles

At the four [certified asymmetric saddles](tilt_search.md),
the restrictions to fixed \(K\) have a **strict local maximum**
at orders two and three, and a **strict local minimum** at
orders four and five. Thus the test \(G_*<0\) at every slice
maximum would need an order restriction.

Indeed, in the nonsingular \((\ell,h)\) chart at those points
the fixed-level tangent is \((T,1)\), with
\[
 T=B+\frac{x}{ah}A>0
\]
by [the length test](four_analytic.md#first-derivatives).
Here \(x=2h-1\), \(A=1/(\sqrt2\,\partial_\ell\log K_{\rm aff})\)
and \(B=-\partial_h\log K_{\rm aff}/\partial_\ell\log K_{\rm aff}\).
The multiplier of \(d\ell\) in \(d\log K\) is \(1/A\ne0\).
Since the full first derivative vanishes, the relevant sign is
that of \(S_{11}T^2+2S_{12}T+S_{22}\) for the Hessian in the
saddle certificate. All three entries are positive at four
and five. At two, \(T>3\) by the length test, so the quadratic
is below \(-1851T^2+3222T-966<0\). At three, the
[interval replay](tilt_search.cert.py) gives
\[
  .98706<h<.98707,\quad 1.99774<\ell<1.99775,\qquad
 S_{11}<-2745,\quad S_{12}<913,\quad S_{22}<34477 .
\]
Thus \(y=\ell+1-3h>.0365\) and
\(T>3+1.5y+xy/(\sqrt2\,ah)>5\) by the same test.
The bound \(-2745T^2+1826T+34477<0\) proves the claim.

## 4. Numerical search at orders four and five

This section is exploratory. It does not prove the number of
slice extrema or exclude additional stationary points. The
[interval proof](four_patch.md#two-folds-of-the-slice-critical-curves)
now establishes both order-four mergers locally, including the
strict transverse sign and attachment to Kerr.

On the numerically continued closed loop through the two affine
crossings, the following counts agreed between maximum step sizes
0.10 and 0.05 at both orders. Each count includes both orientations.
These are extrema of \(F_1\) at prescribed \(K\).

| Sampled \(K\) | Slice maxima | Slice minima |
|---|---:|---:|
| 0.00001, 0.0001, 0.0005 | 6 | 6 |
| 0.001, 0.002, 0.005 | 4 | 4 |
| 0.01, 0.02, 0.03, 0.04, 0.043 | 2 | 2 |

All sampled slice maxima had negative \(G_*\). At order four,
three further slices at \(10^{-6},10^{-7},10^{-8}\) each gave
six maxima and six minima, with largest \(G_*\) among the maxima
approximately \(-0.18097,-0.15268,-0.14281\), respectively.
The type-two limit in (3) is about \(-0.13807\).

Following the slice critical curves gave the following candidate
mergers of a maximum and a minimum, listed for \(h>1/2\).
A fold here refers to the projection of the *slice critical
curve* to \(K\).

| Order | \(K\) near fold | \(h\) | \(G_*\) |
|---:|---:|---:|---:|
| 4 | 0.00076568136 | 0.99755539 | −0.32688 |
| 4 | 0.00609873215 | 0.99886586 | −0.75736 |
| 5 | 0.000857074 | 0.99947125 | −0.44023 |
| 5 | 0.00662687 | 0.99973655 | −0.86993 |

The only refined zeros of \(G_*\) were near the known
[asymmetric saddles](tilt_search.md) at \(K\simeq0.00025278036\)
and \(0.00006219694\), and the [symmetric saddle](hessian_symmetry.md)
at order five near \(0.04352428311\). The slice curvature there
was positive. A sign reversal of the normalized derivative across
a turn in \(K\) very near the order-five peak is unresolved by
this search. Such a reversal can come from the normalization itself.

### Method and replay

The [integrator](four_search.cpp) uses first jets of the
[proper-time shooting equations](hessian_census.md). At each end
divide both mode components by the initial second derivative
\(d=K/(2gP_0)-2(1-g)(P_0-g)\), inserting the physical multiplier
\(d\) in the equation for the first warp derivative. The divided
mode starts with unit normalized amplitude and continues through
\(d=0\). Match its two unit directions at the common cut by
their determinant, checking the dot-product sign after reversing
the right velocity. Equate the two physical amplitudes with
relative sign \((-1)^{n+1}\). Together with the other three
matching conditions this gives five residuals of expected rank
four in the six log-jet, log-angular and proper-time coordinates.

The [driver](four_search.py) follows pseudo-arclength steps at
fixed \(K\) using least-squares corrections and an oriented unit
null tangent \(T\) from the singular value decomposition. It
checks mode sign-change counts at the samples. A second tangent
orthogonal to \(T\) with \(d\log K=1\) gives \(G_*\) at roots of
\(dF_1(T)=0\). The driver brackets sign changes of the latter on
the loop and refines by projected interpolation. Centered
differences with displacement \(10^{-5}\) estimate the derivative
of the oriented slice gradient in the two tangent directions.
A second continuation follows the slice critical curves, starting
from selected maxima and near-central minima at \(10^{-5}\), toward
increasing \(K\) and through turns until \(K<10^{-6}\). The matching
residual tolerances are \(10^{-9}\) on slices and \(2\cdot10^{-9}\)
on critical curves, with slice gradient tolerance \(10^{-7}\) on
the latter. These give no rigorous error bounds. Close or
even-multiplicity roots, additional loops or critical curves,
and singular solutions can be missed.

The separate `--mergers` run refines both order-four folds in both
orientations. It starts at the smallest \(h>1/2\) maximum on the
sampled loops at 0.0005 and 0.005, respectively. It solves four
independent matching rows together with the slice first and
second derivative equations, using a centered six-point stencil
of spacing 0.0004 for the latter. Reversing the orientation
requires solving again for the proper time because the cuts
are at different values of the inward velocity. The table uses
these refined values at order four. The two orientations agree
in the four swapped logarithmic jet coordinates within
\(10^{-6}\) in this test.

Run from the problem directory with C++17, Python, NumPy and SciPy.

~~~sh
for n in 4 5; do
    python3 -B research/detached/general/four_search.py "$n"
    python3 -B research/detached/general/four_search.py "$n" --step 0.05
done
python3 -B research/detached/general/four_search.py 4 --small
python3 -B research/detached/general/four_search.py 4 --mergers
~~~
