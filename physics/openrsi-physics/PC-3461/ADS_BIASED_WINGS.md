# A compact test for both types of detached component

This gives a test on finite wings for the two obstructions in
[the band topology theorem](ADS_BAND_TOPOLOGY.md). One is a
component of the open recollapse domain away from the bounding
planes. The other is a bounded hole in its **closed exterior**.
The latter may have empty interior and need not register as a
local maximum on the recollapsing side.

We use a freely adjustable bias in the angular variable. Obstructions
of either type require a continuum of solutions of the finite-wing
equations. Three parts of the argument are important.

* At any bounded bias the new test is compact, even when there
  are critical stable shots at intermediate angles or at the cuts.
* The hole argument uses linking cycles and also applies to
  an isolated point of the closed exterior.
* Large biases force finite critical wings on specified sides of
  the angular endpoints of each obstruction, with a power bound
  for the distance from the upper homogeneous value.

This is a written reduction using the analytic estimates cited below.
It does not prove emptiness of the test, count all transitions or
supply numerical cutoffs. The obstruction statements concern high
orders. The finite-wing test itself does not involve the order.
The [symbolic checks](verify_ads_biased_wings.py) cover the bias,
cut signs, upper-pole expansion, local envelope reductions,
regular-cut algebra and scalar moment normalizations.

## 1. Statement

Put \(t=\log K\) and fix \(a<b<\log(32/729)\). Write
\[
 \Omega=\{(t,z):a<t<b,\quad z=(U_i,h_i)\in\mathcal U_{e^t}\},
 \qquad \Delta=U_+-U_->0 .
\]
Here the initial regular axis has slope one. The opposite cap may
be singular. Use [the maximum test](ADS_MAXIMUM.md) with a wing
pointing **from the maximum to the initial regular cap**, normalized
to \(Q=1\) at the maximum. Denote the entire locus
\[
 \begin{gathered}
 a<t<b,\qquad p=0,\quad D+3y^2=0,\quad (y,D_h)\ne(0,0),\quad
 r\in\mathbb R,\\
                  \tau=\tau_r=\kappa_r=0
 \end{gathered}                                                     \tag{1}
\]
by \(Z\). In particular \(U\) on this section is the maximum
\(\mathcal M\) of the shot. Write \(B=U_+-\mathcal M\), and set
\[
 \boxed{\displaystyle
 C=\frac{\tfrac23(1+\ell_r)-U_+'}{U_+-U}
       +\frac{\Delta'}{\Delta}-\frac1{t-a}+\frac1{b-t}.}           \tag{2}
\]
Primes on homogeneous data mean differentiation in \(t\).

**Theorem.** The map \(C:Z\to\mathbb R\) is proper. For each
real \(c\) its fiber is a compact analytic locus with finitely many
values of
\[
       F_c(t,z)=(t-a)(b-t)e^{ct}\frac{B(t,z)}{\Delta(t)} .           \tag{3}
\]
If either of the following exists, \(C\) is onto.

1. A component of \(\Omega\) whose angular projection has closure
   \([\alpha,\beta]\subset (a,b)\).
2. A bounded connected component of
   \(\mathbb R^3\setminus\Omega\), with angular projection
   \([\alpha,\beta]\). Necessarily \(a<\alpha\le\beta<b\).

In fact for **each** such obstruction there are solutions of
\(C=c\) for all sufficiently large positive and negative \(c\)
with the following limits.

| Obstruction | As \(c\to+\infty\) | As \(c\to-\infty\) |
|---|---|---|
| Component of \(\Omega\) | \(t\to\beta\) from below | \(t\to\alpha\) from above |
| Bounded exterior component | \(t\to\alpha\) from below | \(t\to\beta\) from above |

At either end, writing \(e\) for that limiting value, the solutions
can be chosen with
\[
 |t-e|\asymp |c|^{-1},\qquad
 U_+-U\asymp |c|^{-\nu/2}                                      \tag{4}
\]
for a fixed rational \(\nu\ge1\) for that end. They approach
nonconstant regular stable shots, excluding the affine double end.
Here and below an assertion about approaching a set allows different
subsequential limits in it.

By [the band formula](ADS_BAND_TOPOLOGY.md#4-interpreting-the-two-obstructions),
the two types exhaust the possible sources of closed pairs on
a fixed band at sufficiently high orders. Indeed its ambient
interior is exactly \(\Omega\) in the new coordinates. The change
of angular variable on the closed band extends to a homeomorphism
of the ambient real line by affine continuation. A component of
the closed-band recollapse domain disjoint from both end planes
need not a priori stay a positive distance from them. For this
application **enlarge the band slightly**. Such a component is
already a component of the entire open recollapse domain by the
path argument of the band formula, so it meets condition 1 on the
enlarged band. In the usual application with both end planes in the
interiors of the two simple strips, no enlargement is necessary.
Each nearby slice in the strips is connected through the lower
homogeneous data by the fixed-level circle formula.

Thus finding even **one** omitted bias on the enlarged band
would exclude all high-order closed pairs on the original band.
If it spans both simple strips, this would prove eventual signed
connectivity by [the detachment criterion](DETACHED_LEVELS.md).
It suffices, for example, to exclude (1) with the single extra
equation (2) at \(c=0\), a compact test even for the obstruction
from the exterior. A discrete \(Z\) cannot give detachment either.

## 2. Behavior at a limiting stable shot

The following estimates explain why the poles in (2) cannot cancel
near the angular cuts. All constants may be local on a slightly
extended closed band.

Take a sequence of planar critical wings (1) escaping compact
subsets of the wing section with the **closed** angular band used
for this compactness question. The exclusions in
[sections 1–4 of the fixed-angle compactness proof](ADS_CRITICAL.md)
up to its final fixed-slice gradient argument apply along a
subsequence with \(t\to e\): the finite transports and strict
oscillator signs persist at the interior limiting parameter, and
the long-wing estimates are uniform there by
[the analytic band passage](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme).
In detail, large negative and positive slopes are excluded by the
nonzero slope derivatives, the lower pole by the rotation of the
regular line, and bounded short upper wings by the oscillator
determinant. For the remaining long approach the central argument
at the double end varies only the radial mode at **fixed** angle
and still excludes that end. The nonzero planar gradient at the
constant upper shot still excludes that shot. Thus \(B\to0\) and
the limiting regular axis gives a nonconstant stable shot away
from both poles.

Take a common late incoming cut near \(E_+\). Use the analytic
function \(\Phi=p_i-P_s(r_i,\Gamma_i)\) there. Write
\(f=-\Phi>0\) on the recollapsing side here, without dividing by
a matching coefficient. The incoming mode norm stays bounded
below as the limiting stable shot is nonconstant and non-affine.
Let \(S\) be time from this cut to the maximum, and let
\(L=\partial_{p_i}U(S)\) at fixed length and other cut data.
Equations (8)–(10) of
[the long approach estimate](ADS_CRITICAL.md#4-a-long-approach-to-the-maximum)
give
\[
 f\asymp e^{-2\gamma S},\qquad
 |d_z f|\le A f,\qquad L\asymp e^{\gamma S}>0,\qquad
 B\asymp e^{-\gamma S}.                                         \tag{5}
\]
For the lower bound on \(B\), expand \(D+3y^2=0\) at the upper
pole. There \(D_U=2\gamma^2>0\) and \(D_{hh}>0\), so
\(B\asymp(h-h_A)^2+y^2\) on this section. The two coordinates are
equivalent to the terminal mode in norm near \(r=2\gamma\)
by the nonsingular energy coordinates. The terminal mode has
the lower as well as upper bound by the inverse transfer in
the same proof.

There is an angular derivative version, where \(B_t\) is taken
at fixed initial regular coordinates:
\[
     \frac{B_t}{B} = \underbrace{\frac{Lf}{B}}_{\asymp 1,\ >0}
                     \frac{f_t}{f}+O(1+S).                      \tag{6}
\]
To see this, use the mixed boundary problem with terminal \(p=0\)
at a fixed length. Write \(P_0\) for its required initial \(p\)
and \(U_0^*\) for its terminal \(U\). Differentiate with the
incoming \(r_i,\Gamma_i\) depending on the shooting data. The
envelope formula at the maximum gives exactly
\[
 B_t=\partial_t(U_+-U_0^*)-L\partial_t(P_s-P_0)+L f_t.
\]
The first two differentiated quantities before their multipliers
are respectively \(O((1+S)e^{-\gamma S})\) and
\(O((1+S)e^{-2\gamma S})\). For clarity, the complex weighted
contraction giving (8) of the long approach works on a complex
angular disk of radius \(\epsilon/(1+S)\) with the real weights
at its center. The free exponents and frequencies change by
\(O(\epsilon/(1+S))\), so every propagation factor over any
subinterval changes in norm bound by at most \(e^{O(\epsilon)}\).
The gap bounds and small contraction constants persist after
shrinking \(\epsilon\). The terminal mode square and the
growth of the signed difference from the stable graph then give
the same upper estimates on that disk. Cauchy's inequality costs
at most \(O(1+S)\). This is also obtained by the phase-time
rescaling of the band passage, keeping the phase length fixed
when differentiating since the endpoint position contributes zero.
No derivative of the maximizing time is used.

We give the small analytic observation that fixes the sign in (6).
Near a limiting point \((e,z_*)\) consider the set
\[
                   f>0,\qquad |d_z f|\le A f .
\]
For small \(f\) it misses \(t=e\) by the fixed-slice gradient
inequality. Along this set tending to the limiting point,
\[
       0<c_0\le (t-e)f_t/f\le c_1<\infty .                     \tag{7}
\]
Indeed otherwise apply analytic curve selection to the graph of the
ratio compactified by \(v\mapsto v/\sqrt{1+v^2}\), as in
[the transition analysis, §3](TRANSITION_DIAGRAM.md#3-a-finite-list-of-powers-and-coefficients).
Along a selected analytic arc of parameter \(u\downarrow0\), let
\(j,k>0\) be the vanishing orders of \(t-e,f\). Then
\[
 \frac{d}{du}\log f=\frac{k}{u}+O(1)
     =\frac{f_t}{f}\frac{dt}{du}+O(1)
\]
because \(z'(u)\) is bounded. The ratio tends to \(k/j>0\),
excluding zero, negative and infinite limits.

On finitely many cells near the limit one also has
\[
                    f\asymp |t-e|^\nu,\qquad
                    \nu\in\mathbb Q,\quad \nu\ge1.             \tag{8}
\]
This uses just the bounded log-gradient part of the
[cell estimate](TRANSITION_DIAGRAM.md#3-a-finite-list-of-powers-and-coefficients).
On each side, at fixed \(t\), points in the same cylindrical
cell slice connect by paths of uniformly bounded length. Hence
\(f\) differs by bounded factors from its value on a definable
section, which has a Puiseux leading power if it tends to zero.
The lower bound on the exponent follows from (7) and bounded
\(f_t\). These arguments need only the linear bound in (5),
so do not assert a common leading coefficient on each cell.

Consequently \(S=O(1+|\log|t-e||)\). Equations (5)–(8) yield the
two-sided **positive** estimate
\[
                     (t-e) B_t/B\asymp 1 .                     \tag{9}
\]
It only applies at the planar critical points in question. In
particular no asymptotic sign is assumed for the slope of a
general shot near the stable sphere.

## 3. Compactness of the biased equation

At a planar critical wing the angular derivative of \(\mathcal M\)
equals \(2(1+\ell_r)/3\) by
[the cap variation](ADS_MAXIMUM.md#2-rank-at-the-maximum-cut).
Thus (2) is
\[
      C=-B_t/B+\Delta'/\Delta-1/(t-a)+1/(b-t).
\]
The full critical points of (3) away from the lower homogeneous
line are precisely (1) with \(C=c\).

At an escape as in section 2 with \(e\) interior, (9) gives
\(-(t-e)C\asymp1\). The same conclusion holds if \(e=a\)
or \(b\): the corresponding pole adds **one** to this expression.
If the wing itself stays compact but \(t\) approaches a cut, its
limit is a finite planar critical wing on that cut, and the pole
alone gives \(-(t-e)C\to1\). All other sequences retain a
convergent subsequence in (1), by analytic finite transport.
This proves properness.

For fixed \(c\), the compact locus is covered by finitely many
closed boxes in analytic charts. All equations are restricted
analytic there. On any differentiable cell of the solution set,
the regular cap parameters vary differentiably and (3) has zero
differential by the critical point test. Finite cell decomposition
therefore gives finitely many values. This also holds for the
union with the single global maximum below.

## 4. The variational levels

The positive function (3) tends to zero on the entire boundary
of the bounded open set \(\Omega\), by
[properness of the maximum](ADS_MAXIMUM.md#1-continuity-compactness-and-differentiability).
Its unique global maximum is on the lower homogeneous line at the
unique maximizer of \((t-a)(b-t)e^{ct}\), by strict concavity of
its logarithm and \(B/\Delta\le1\) with equality only on that line.

Here is a detail for deformation arguments at the remaining points
of that line. In centered coordinates
\((t,U_i-U_-,h_i-h_H)\), the derivative in \(t\) of \(B/\Delta\)
extends continuously by zero there. Indeed the homogeneous
profile is constant, so the fixed-cut derivative of \(U\) tends
to \(U_-'\) at all interior maximizing positions, as well as
at the initial regular end. At positions converging to the other
end use the terminal coordinate \(\xi\) and the differentiated
expansion (5) in the maximum proof. For a positive maximizing
\(\xi\to0\), \(\tau^2=O(\xi^\eta)\), so
\(\sin\tau\log\xi\to0\). The remaining derivative converges
to the derivative of the constant cap value, namely \(U_-'\).
At an actual regular terminal maximizer the cap value formula
gives the same conclusion. This proves the extension, including
when the maximizer is not unique on the homogeneous profile.
Hence off the global maximum the line admits local strictly
increasing vector fields for \(F_c\), directed along the centered
\(t\) coordinate.

It follows that any compact strip of positive values below the
global maximum missing (2) at \(c\) admits a deformation raising
its lower superlevel into the upper one. Choose smooth increasing
local fields near the line as above and off it by the \(C^1\)
maximum formula. Patch by a finite partition of unity, with
the latter fields supported off the line, then cut off outside
a slightly larger strip. The directional derivative is bounded
below on the strip by a positive constant. The flow preserves
the line, and the ordinary chain rule holds on it and separately
off it. Flow for a common sufficiently long time.

For an interior component \(W\) of type 1, let \(V(c)=\max_W F_c\).
This is positive, attained by properness and strictly below the
global maximum since the whole homogeneous line misses \(W\).
It is a critical value from (2).

For a bounded exterior component \(E\) of type 2, fix \(x\in E\)
and define
\[
 V(c)=\sup_{Z'}\ \min_{\operatorname{supp}Z'} F_c ,
\]
where \(Z'\) ranges over finite oriented two-cycles in \(\Omega\)
with nonzero linking number about \(x\). Equivalently the cycle
has nonzero class in \(H_2(\mathbb R^3\setminus\{x\})\).
Such cycles exist even when \(E\) has empty interior. The closed
exterior has finitely many components by
[the exterior calculation](ADS_BAND_TOPOLOGY.md#4-interpreting-the-two-obstructions).
Separate the compact \(E\) from the other components and take
the oriented boundary of a finite union of small grid cubes
containing \(E\) in its interior and avoiding the rest of the
exterior. Its boundary chain has linking number one.

Thus \(V(c)>0\). It is strictly below the global maximum because
all superlevels sufficiently near that unique maximizer fit in
a ball inside \(\Omega\), where every cycle has linking number
zero. If \(V(c)\) were not a critical value from (2), a compact
strip about it would admit the raising deformation just proved,
preserving the linking number. Applying it to a cycle arbitrarily
close to the supremum contradicts its definition. This proves
surjectivity for either type.

## 5. Locating the forced wings

The chosen \(V(c)\) in either case is continuous. In fact
\(\log V\) is Lipschitz with constant \(\max(|a|,|b|)\) by
pointwise comparison of (3). For type 1 one immediately has
\[
 \lim_{c\to+\infty} c^{-1}\log V(c)=\beta,\qquad
 \lim_{c\to-\infty} c^{-1}\log V(c)=\alpha .
\]
Use the boundedness of \(F_0\) and test points arbitrarily close
to the corresponding end.

For type 2 these limits are \(\alpha,\beta\), respectively. Indeed
the linking number is locally constant on the complement of a
cycle's support and is nonzero throughout the connected set \(E\).
Consequently the angular range of the support brackets
\([\alpha,\beta]\), since a strict separation by a plane would
give linking number zero. This gives the upper bounds for \(V(c)\)
using \(\sup F_0\). For the lower bounds choose the preceding
cube boundary within an arbitrarily small neighborhood of \(E\)
and use the positive minimum of \(F_0\) on it. Dividing by
negative \(c\) reverses the inequalities as required.

Choose any critical wing realizing this \(V(c)\). Along an
unbounded bias sequence, take any convergent angular subsequence
with limit \(e\). The wing must escape or approach a cut, since
\(C=c\). Section 3 gives
\[
                       -(t-e)c\asymp1.
\]
If the limit is a finite wing on a cut, \(B\) stays positive.
At a stable limit it is comparable to a power of \(|t-e|\)
by (5) and (8). Thus in all cases
\(\log V(c)=ct+O(1+\log |c|)\). This identifies every angular
limit with the endpoint computed above, which lies strictly
inside the band. Consequently only stable limits occur. The sign
in the last display gives the sides in the table.

For each bias direction the possible limiting shots form a compact
set away from both poles by section 2. A finite cover gives a
common finite list of powers in (8). Thus
\[
           \log V(c)=ce-\tfrac{\nu}{2}\log|c|+O(1)
\]
for one of the finitely many exponents at each large bias.
The bounds are uniform by the same finite cover. The indicated
intervals for distinct powers are eventually disjoint with gaps
tending to infinity, so continuity fixes one power throughout
each tail. This proves (4).

## 6. Counting by small Hessian matrices

Here is a conditional numerical target stronger than absence of any
solutions. It uses only ordinary analytic derivatives of a finite
wing. Fix a bias and put
\[
 \Lambda_c(t)=(t-a)(b-t)e^{ct}/\Delta(t),\qquad u=-F_c .
\]
At each solution of (1)–(2) choose the analytic section of
[the maximum test](ADS_MAXIMUM.md#2-rank-at-the-maximum-cut).
Substitute
\[
           U=U_+(t)-L_0/\Lambda_c(t)
\]
in the terminal angle \(\tau\), calling the resulting function
\(T\). Evaluate it at \(L_0=F_c\) and the section point.
Form the symmetric matrix
\[
                  H=\frac{T_{ww}}{T_{L_0}},                    \tag{10}
\]
taking the indicated partials at fixed other coordinates. The
denominator is nonzero since \(\tau_U\ne0\) there.

* When \(y\ne0\), use the section \(p=0\) and \(w=(t,h,r)\).
* When \(y=0\), use the section \(y=0\) and \(w=(t,r)\),
  fixing \(p=0\) for these derivatives.

Suppose **all** the matrices (10) at the chosen bias are
nonsingular. Then there are only finitely many solutions. If
\(N_j\) counts the matrices having \(j\) negative eigenvalues,
\[
 b_0(\Omega)-1\le N_0,\qquad b_1(\Omega)\le N_1,\qquad
 b_2(\Omega)\le N_2 .                                          \tag{11}
\]
In particular on a band spanning the two simple strips, the
number of high-order detached pairs is at most \(N_0+N_2\).
Finding only indices one and three is enough to exclude both
obstructions. No nonsingularity assumption is used in sections 1–5.

### Local index, including a flat maximum in the profile

When \(y\ne0\), solve \(T=0\) implicitly for \(L_0=F_c\) on
the section, which stays a maximum by transversality. Since
\(T_w=0\), (10) is exactly the Hessian of \(u\).

When \(y=0\), solve for the regular surface in \((w,p)\)
coordinates. With \(s\) signed proper time from this section,
set
\[
  g(w,p,s)=\Lambda_c(t)[U(w,p,s)-U_+(t)] .
\]
Here \(U(w,p,s)\) follows the regular surface, including its
implicitly determined initial value. Locally
\(u(w,p)=\max_s g(w,p,s)\), with the unique maximizer near zero.
Indeed at the center \((w_0,0)\),
\(y_s=-D_h/6\ne0\) and \(p_s=rp/2-p^2/4-3y^2\)
along the orbit. Hence \(p\) along that orbit changes sign
from positive to negative through zero. Two fixed nearby cuts
bracket all the maxima by continuity and strict decrease of
\(U_x\). For all nearby \(w\),
\[
 g_s(w,p,0)=\Lambda_c p,\qquad
 g_{ss}(w,0,0)=0,\qquad g_{ws}(w,0,0)=0.
\]
At a maximizing position for \(p\ne0\), \(g_{ss}<0\), since
the only nearby zero of the orbit's \(y\) is the starting
section itself. The envelope therefore has
\[
 u_{pp}=g_{pp}-g_{ps}^2/g_{ss}>0
\]
in a sufficiently small punctured neighborhood \(p\ne0\),
since \(g_{ps}\) tends to a positive number and \(g_{ss}\)
tends to zero. The first derivative is continuous through zero.
Thus the envelope is strictly convex along the \(p\) coordinate.

At the critical point solve \(g_p=g_s=0\) analytically for
\((p_*(w),s_*(w))\). The derivative matrix has determinant
\(-\Lambda_c^2\ne0\). The solution gives the maximizing position
and the strict minimum in \(p\) of the envelope. In coordinates
\[
  (w,\operatorname{sgn}(p-p_*)\sqrt{u(w,p)-u(w,p_*)})
\]
the function is exactly the sum of the reduced analytic function
and one positive square. This is a local homeomorphism by strict
monotonicity on either side and continuous dependence of the
inverse, for instance by compactness on a smaller closed box.
The Hessian of the reduced function at the center is simply
\(g_{ww}\). Indeed the Schur correction vanishes because
\(g_{ws}=0\) and the \(pp\) entry of the inverse of the
\((p,s)\) Hessian is zero. Since \(p=s=0\) gives the section
value, \(g_{ww}\) is (10) by implicit differentiation. Hence
the negative index is exactly that of the smaller matrix, with
one additional positive direction in the local quadratic model.
Critical points are isolated under the stated hypothesis in
both cases, giving finiteness by properness.

### Homology bound

Use sublevels of \(u\), all compact at values below zero.
Sufficiently small sublevels about its global minimum have the
homology of a point. Indeed they lie inside arbitrarily small
balls centered there. A smaller sublevel fits inside such a
ball in the interior of the first sublevel, and inclusion is a
homotopy equivalence by the regular-strip deformation. Likewise
after the last critical value the sublevels compute the homology
of \(\Omega\) since each finite cycle or bounding chain has
compact image.

For clarity, at any remaining critical value \(d\) the relative
homology added is the sum of the local groups
\[
  H_j(\{u\le d\},\{u\le d\}\setminus\{x\})
      \quad (x\text{ critical at }d).
\]
To see this use the decreasing fields of section 4, smoothly
cut off to zero only at the finitely many critical points on a
small compact strip about \(d\). They may be chosen smooth
even at those points by summing local fields supported away
from the points, with positive coefficients small enough for
uniform convergence of all derivatives on the strip. The flow
starting above \(d\) stops at first arrival at \(d\) or
converges to a critical point there. The latter holds since
the limit set is connected and every regular point in the strip
has strictly negative derivative. This stopping deformation is
continuous, using infinite time as the final parameter when
necessary. Indeed on a small closed annulus about an isolated
critical point the rate of decrease is bounded below and
the speed bounded above. Crossing the annulus costs a fixed
positive drop, impossible above \(d\) once sufficiently close
in value. This proves continuity at infinite arrivals and at
the critical points themselves. Finite regular arrivals use
strict decrease. The level subspace with the critical points
removed similarly deforms down to the lower edge of the strip,
since each trajectory starting there immediately drops below
\(d\) or already lies below. Excision now gives the local groups
displayed above. In each quadratic chart the group is one copy
of the coefficient field in the negative index and zero otherwise,
by retracting the nonpositive cone onto its negative subspace.
The exact sequence for each successive pair proves (11).

The exterior identification is as in the band formula. Equivalently,
the interior \(\Omega\) has the homotopy type of the closed-band
recollapse domain. Move both bounding slices slightly inwards
with a continuous positive step smaller than the distance to
the complement of the full open recollapse domain, tapering the
motion to zero away from the slices. Straight interpolation is
a homotopy on both spaces. The number of components meeting the
bounding slices is at least one by the homogeneous line, so the
closed-pair formula gives the claimed bound.

## 7. Four equations using only a regular initial value problem

There is a direct implementation that avoids inverting any terminal
cap, differentiating a hitting time, or computing integrals at a
singular point. Integrate **inwards** from a regular cap of unit
slope at \(x=0\). The four real unknowns are
\((t,U_i,h_i,x_*)\), where \(x_*>0\) is a proposed maximum.
Use the volume equations in
[the scalar variation](ADS_JACOBI.md#1-reduction-at-fixed-u),
with \(Q>0\) to and including \(x_*\), and integrate their
linearization for \(\delta=\partial_{h_i}\) at fixed \(x,t,U_i\).
All quantities below are evaluated at \(x_*\). Require
\(U_-<U<U_+\) and set
\[
 \begin{aligned}
 b_1&=h_x,\qquad d_1=h_{xx}+b_1 Q_x/(2Q),\\
 T_*&=\frac{b_1\,\delta h+
             d_1(\delta h_x+b_1\delta Q/(2Q))}{b_1^2+d_1^2},\\
 N&=\delta Q_x-Q_{xx}T_*,\\
 A_c&=U_+'+(U_+-U)
              \left(c+\frac1{t-a}-\frac1{b-t}
                                -\frac{\Delta'}{\Delta}\right).
 \end{aligned}
\]
On the proposed maximum section the denominator of \(T_*\)
cannot vanish away from homogeneity. The exact system for
(1) and \(C=c\) is
\[
 \boxed{\displaystyle
 U_x=0,\quad \delta U=0,\quad \delta Q-Q_xT_*=0,\quad
                (2-3A_c)N+2T_*=0 .}                            \tag{12}
\]
For the unweighted planar problem use just the first three
equations at fixed \(t\). The nonzero denominator \(N\) on
those three equations is automatic. This formulation also
works at a flat interior maximum.

The [exploratory shooter](ads_biased_shoot.py) evaluates (12)
at any proposed cut using only the Python standard library.
For example, from this directory run

```sh
python3 -B ads_biased_shoot.py --self-test
python3 -B ads_biased_shoot.py --shot -3.3 -2.9 0.67 0.22 -4 -3.2
```

The six arguments are \(t,U_i,h_i,x_*,a,b\). The optional
`--bias` sets \(c\) and defaults to zero. The example is a
noncritical trial. The self-test compares all six variational
coordinates against centered finite differences and checks energy
conservation. These floating-point checks do not prove inclusion
or exclusion of any root.

To prove the equivalence, \(U_x=0\) makes this point the unique
maximum by strict decrease. Reverse orientation toward the
initial cap and rescale to unit \(Q\) at the cut, so that
\(q=\sqrt Q\) before rescaling gives
\[
 r=-Q_x/q,\qquad \kappa=1/q,\qquad \ell=x_*/q .
\]
For nearby shots use the transverse section in the maximum
test, either \(p=0\) or, at a flat maximum, \(y=0\).
Write \(Y\) for the induced variation on this section. Its
variation of \(U\) is exactly \(\delta U\), since \(U_x=0\)
at the base point. The exterior derivative of
[(6) of the maximum test](ADS_MAXIMUM.md#2-rank-at-the-maximum-cut)
on \((\partial_r,Y)\) gives
\[
                    2\sqrt3\,\kappa\,\tau_r=\delta U.
\]
Indeed both variations annihilate \(dU_i\) and \(dt\), while
\(Y\) annihilates \(d\tau\) and has \(dh_i(Y)=1\).
The two sides of that exterior derivative are therefore
\(-2\sqrt3\kappa\tau_r\) and \(-dU(Y)\).

When \(\delta U=0\), \(Y=R\partial_r\) with \(R\ne0\).
In fact the other section coordinate has nonzero \(U_i\)
derivative in either chart, while \(dU_i(\partial_r)=0\).
Write the actual cut displacement as \(-T_*\) for the moment
and \(\beta=Y(\log q)\), using the scale of the initial
unit-slope shot. Because the normalized state except \(r\)
is fixed, \(h\) and \(q h_x\) have zero cut variation. Hence
\[
 \delta h=b_1 T_*,\qquad
 \delta h_x=h_{xx}T_*-b_1\beta,\qquad
 \delta Q=Q_xT_*+2Q\beta.
\]
These equations give exactly the formula above for \(T_*\),
including at \(b_1=0\). Differentiating the three normalized
outputs gives
\[
 R=-(N-\beta Q_x)/q,\qquad
 R\kappa_r=-\kappa\beta,\qquad
 R\ell_r=(-T_*-x_*\beta)/q.
\]
Thus \(\kappa_r=0\) is the third equation of (12), and there
\(N\ne0\) and \(\ell_r=T_*/N\). The final equation now says
precisely \(2(1+\ell_r)/3=A_c\), as required.

## 8. Equivalent scalar moment test

For a second implementation, rescale the inward interval to
\(Q(x_*)=1\) and keep its initial slope \(\kappa\) fixed for the
variation in \(h_i\). On \(0\le x<x_*\) use
\[
 u_1=U_x>0,\qquad w=h_x/u_1,\qquad
 (Q e_x)_x+V e=0,\qquad e(0)=1
\]
with the regular solution and potential from
[the scalar variation](ADS_JACOBI.md#1-reduction-at-fixed-u).
Put \(z_1=x_*-x\), and take \(m_1=0\) if \(h_x(x_*)\ne0\),
\(m_1=1\) otherwise. Then (1) with the bias equation is
equivalent, after finding an interior maximum, to
\[
 \begin{gathered}
 e=O(z_1^{2+m_1}),\qquad
               \int_0^{x_*} w_x e\,dx=0,\\
 \int_0^{x_*}\!
   \left[(2-3A_c)\{G+(Q_x w)_x\}-2(xw)_x\right]e\,dx=0 .
                                                                    \tag{13}
 \end{gathered}
\]
All these integrals converge under the first condition.

Here is the endpoint computation. Take the unit variation of
the outward \(r\) in the maximum test and express it in inward
volume at fixed distance from the initial cap, allowing that
cap to be singular under variation. At the base regular cap
\(dU_i(\partial_r)=0\), so the variation flux vanishes by the
cut identity. Denote this variation by a dot and write
\[
 T=\dot U/u_1,\qquad e_r=\dot h-h_x T.
\]
The scalar variation proof applies in the interior since it only
uses zero flux. In computing endpoint expansions add the translation
\(\ell_r\partial_x\) to this field, fixing the position of the
maximum. This adds \(\ell_r\) to \(T\) and leaves \(e_r\)
unchanged. At the maximum the translated field fixes
\(Q,U,U_x,h,h_x\) and changes \(Q_x\) by \(-1\).
Taylor expansion of the volume equations gives the leading terms
in this table, with \(d\ne0\) the leading coefficient of \(h_x\).
Dots in the table denote the translated field.

| \(m_1\) | \(h_x\) | \(u_1\) | \(\dot h\) | \(\dot U\) | \(e_r\) |
|---|---|---|---|---|---|
| 0 | \(d\) | \(3d^2z_1\) | \(d z_1^2/2\) | \(d^2z_1^3\) | \(d z_1^2/6\) |
| 1 | \(d z_1\) | \(d^2z_1^3\) | \(d z_1^3/3\) | \(3d^2z_1^5/10\) | \(d z_1^3/30\) |

Indeed \(\dot Q=z_1+O(z_1^2)\). The linearized flux
\(Q\dot h_x+\dot Q h_x\) has derivative linear in
\(\dot U,\dot h\), both initially of order at least two.
This gives the stated \(\dot h\) from its leading derivative.
The linearized equation
\(\dot U_{xx}=-u_1\dot U_x/2-6h_x\dot h_x\)
then gives \(\dot U\). For \(m_1=1\) the coefficient
\(d=D_h/6\) is nonzero. In both cases the independent scalar
solution obtained by reduction of order grows like
\(z_1^{-1-m_1}\).

At the initial cap, in the untranslated field, only the singular
angle variation can give a logarithmic term in \(e_r\), with
coefficient \(\tau_r/\sqrt3\). The logarithmic exponent of \(U\)
has zero derivative at the regular angle and \(u_1(0)>0\).
This follows directly from the differentiated
[cap expansions](ADS_SPHERE.md#2-singular-cap-coordinates).
Thus \(e_r\) is proportional to the regular solution precisely
when \(\tau_r=0\), equivalently when the first condition of
(13) holds. The factor of proportionality is nonzero by the table.

Assume this condition, and revert to the untranslated field.
The zero-flux identities give
\[
 \chi=T_x+6we_r,\qquad \chi_x=6w_x e_r,\qquad
 \dot Q=Q_x T-2Q T_x-6Qwe_r .
\]
Here \(T(0)=0\) and differentiation of the last formula at zero
gives \(\chi(0)=-\kappa_r/\kappa\). The table gives
\(T(x_*)=-\ell_r,\ \chi(x_*)=0\). Integrating twice yields
\[
 \kappa_r/\kappa=6\int w_x e_r\,dx,\qquad
 \ell_r=6\int (xw)_x e_r\,dx.
\]
Finally \((Qw)_{xx}+Vw=-G\) from the scalar variation gives
\[
 [Q(w_x e_r-w(e_r)_x)]_x
            =-\{G+(Q_xw)_x\}e_r .
\]
The bracket is zero at the initial cap and tends to \(1/6\)
at the maximum in both rows of the table. Hence
\(\int\{G+(Q_xw)_x\} e_r\,dx=-1/6\), supplying the missing
normalization for \(2(1+\ell_r)=3A_c\). This gives the last
equation of (13) after cancellation of the common nonzero factor.
