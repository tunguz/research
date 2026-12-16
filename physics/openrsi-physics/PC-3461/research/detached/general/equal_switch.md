# Choosing an endpoint without losing the maximum

Consider a fixed completed order of the negative cosmological constant
problem with ordered axes and varying \(K>0\). A detached component
is one disjoint from the component of the affine resonances. Write
\(k_i>0\) for the two inward slopes of \(Q\) in common coordinates.
At each end **separately** use the unit inward coordinate to measure
\[
 g_i=G_i,\quad p_i=P_i,\quad D_i=K/(2g_i p_i),\quad
 S_i=2(1-g_i)(p_i-g_i)-D_i=\tfrac3{10} W_i,\quad W_i=(G'''/G)_i.
\]
Thus \(S_i=-G''_i\) in that coordinate. Both \(S_i\) are nonzero
on a non-affine match by uniqueness. The left jets below are
\(g,p,D,S\). The dot in the integral test always starts from the
**right**, normalized to unit inward slope.

## 1. A single derivative sufficient for connectivity

Select the presentation by
\[
                   \boxed{g_L|W_L|\ \ge\ g_R|W_R|.}             \tag{1}
\]
This compares the absolute third derivatives of \(G\) in the two
unit inward coordinates. At a tie allow both choices. Put
\(P_*=2(1-g)p>0,\ X_*=-2g(p+1-2g)\). Define
\[
 \mathcal D=D(\dot I_L-\dot I_J)+P_*\,\dot I_J,\qquad
 \mathcal E=-2D\,\dot k_L+(S+X_*+D)\dot I_J.                    \tag{2}
\]

**Theorem.** Every detached component together with its reflection
contains a selected match with \(\mathcal D=\mathcal E=0\).
In particular **just** \(\mathcal D\ne0\) on the selected matches
suffices for signed connectivity. One may restrict all tests to the
region below the [known upper collar](../../../FINITE_PROGRESS.md).
The single test is equivalent to varying the initial \(G'\) while
keeping \(G,G''\) fixed. It requires neither a sign convention for
the terminal residual nor a nonzero derivative in the other orientation.

**Proof.** Maximize \(g_L|S_L|\) on the union of the component and
its reflection. This positive maximum exists. Indeed \(S_L\) is
bounded by the [jet bounds](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets)
and \(g_L\to0\) along any sequence on that union with \(K\to0\)
by the [boundary exclusion](../../../AXIS_PARITY.md#5-extending-the-cubic-exclusion-test-to-zero-angular-constant).
Use closedness in the completed order and compactness above positive
cutoffs for the rest. Reflection gives (1) at the maximum.

In logarithmic left jets the [opposite-end normal](variation.md#all-three-derivatives-from-one-opposite-end-field)
and the differential of the smooth objective up to nonzero factors are
\[
 N=(\dot I_J-2\dot k_L,\ \dot I_L-\dot I_J,\ \dot I_J),\qquad
 g^{-1}d(g S)=(S+X_*,P_*,-D).
\]
If \(N\ne0\), the entire local matching surface is in this union
and the two covectors must be proportional. The same dependence
holds when \(N=0\). The two minors with the last column are exactly
(2) up to sign. The first minor is the return derivative on
\((0,D,P_*)\). This direction holds \(g\) and \(S\) fixed, and
changes \(G'=p-2g(1-g)\) by \(pD>0\). In raw jet coordinates
one can therefore propagate the single initial variation
\[
        (\delta G,\delta G',\delta G'',\delta W)=(0,1,0,0)
\]
with the initial position and slope fixed. Its change in \(K\)
is \(2g(D+P_*)\). This proves the theorem.

Several useful relaxations follow.

* If both pure jet derivatives have the same strict sign at the
  selected profile then \(\mathcal D\ne0\). It suffices even if
  one vanishes. If \(\mathcal D=0\) and \(N\ne0\), the second
  condition forces \(\dot I_J\ne0\). In that case a nonzero
  \(\dot I_L\) gives \(\dot I_J/\dot I_L=D/(D-P_*)\), outside
  \([0,1]\). There is no division by \(D-P_*\) in the actual test.
* For **every** fixed \(\beta>0\) replace (1) by comparing
  \(g_i^\beta |W_i|\), and replace \(S+X_*\) by \(\beta S+X_*\)
  in \(\mathcal E\). The proof is unchanged and \(\mathcal D\)
  is independent of \(\beta\). Even a single successful choice suffices.
* These are two weighted moment conditions. In [the original moments](support.md)
  put \(A=\dot k_L,\ B=\dot\ell,\ C=\sqrt3 k_L\dot\tau_L\).
  Then \(A,B\) are linear in \(M_0,M_1\), and
  \[
   3\mathcal D=D(2B-A-2C)+P_*(2B+2A+C),\quad
   3\mathcal E=-6DA+(S+X_*+D)(2B+2A+C).
  \]
  This removes the need to exclude the unweighted cancellations
  which [actually occur on the attached sheet](moment_obstruction.md).

## 2. Relation to selecting the larger slope

The orderings by \(g_i|W_i|\) and by inverse slope need not agree.
There is a uniform comparison. For **each** \(K_{\min}>0\), on
\(K\ge K_{\min}\) the ratio
\[
                   \frac{\sqrt{k_L}|W_L|}{\sqrt{k_R}|W_R|}
\]
is bounded above and away from zero independently of order.
Consequently (1) implies \(k_R/k_L\ge c_*>0\) there. In fact
\(g_i\) is bounded below on this range by \(K=2g_i p_iD_i\)
and the upper jet bounds. The same conclusion holds for fixed
\(\beta>0\). Thus if one slope becomes negligible at such levels,
the test starts the response at the larger one.

Here is a direct proof. On each unit inward end put \(s\) equal to
proper distance, \(q=\sqrt Q\), and \(Y=Q^{7/4} W\). On
\(0<s\le1/8\), \(q''=(3G-1)q,\ q'(0)=1/2\) give
\(s/3<q<s\) by comparison with sine and hyperbolic sine.
Both such end intervals exist and are disjoint by the lower
comparison up to the first zero at distance at least \(\pi\).
Consequently the volume distance \(x\le1/128\) on either.
Here \(x(1-x)\le Q\le x(1+2x)\), and
\[
 (Q^3 W)'=-10Q^2G'',\qquad (G'')'=GW
\]
in volume distance. Divide \(W,G''\) by the initial \(W_i\).
As long as the first quotient has absolute value at most 2,
the second is within \(2/128\) of \(-3/10\). Integration of
the first equation bounds the first quotient strictly between
\(1/2\) and \(3/2\), closing the estimate. At \(s=1/8\),
\(Y_s=q^{5/2}(-5Q_xW/4-10G'')\). Hence the norm of
\((Y_s,\omega Y)\) is comparable to \(|W_i|\) in this normalization.
Returning to a common volume coordinate multiplies both entries
by \(\sqrt{k_i}\), since \(Q\) gains \(k_i^2\) and the third
derivative loses \(k_i^3\).

Between these cuts the oscillator has [potential \(V\)](phase.md#3-the-phase-estimate).
The absolute logarithmic norm derivative is at most
\(|V-\omega^2|/(2\omega)\) by the symmetric part of the generator.
On the central interval \(I\) in that calculation the integral is
uniformly bounded. The [omitted length estimate](phase.md#6-total-proper-length-and-a-global-bound-on-slope-ratios)
bounds the remaining length in terms of \(K_{\min}\) only, and
\(|Q_x/q|<19\) there by comparison with
\(2\sqrt2\coth(\sqrt2\,s)\) from each end. This proves the comparison.

**Consequence near the upper limit.** The [upper-strip result](adaptive_limits.md)
for a fixed positive lower bound on \(k_R/k_L\) applies to (1).
Thus for all orders sufficiently close in \(K\) to \(32/729\),
\(W_R\mathcal D<0\). The width is existential. Near any individual
affine resonance the [local sign theorem](jacobi_sign.md) proves
the same assertion in both orientations.

**Consequence in a long central passage.** Keep \(K\) in a compact
interior band, \(n\to\infty\) and
\(\pi n\gamma/\omega-|\log(k_R/k_L)|\to+\infty\).
On (1) eventually \(W_R\mathcal D<0\). To check the ordering in the
[central derivative proof](limit_sign.md#5-a-positive-sign-after-selecting-the-larger-slope-axis),
use its \(b,d,z\) from §5.2. Both warps tend to \(1-2m>0\)
and the mode amplitudes satisfy
\[
 \frac{W_L^2}{W_R^2}=(1+o(1))\frac{1+b}{z(1-b)}
\]
by the same transfer as in [the modified moment argument](moment_obstruction.md#3-the-adaptive-obstruction-at-high-orders).
Thus \(z/(1+z)\le(1+b)/2+o(1)\). In (13) there, the parentheses
divided by \(d\) are at most \(1/\pi-1+11/18+o(1)<0\).
This is the only strict comparison needed in place of \(z\le1+o(1)\).
The estimates with \(E_L\asymp\varepsilon^2\) still hold, as do the
tangent orientation and the limiting ratio \(2m/(1+m)\) in §5.4.
The two pure components therefore have the required common sign.
This argument also works for fixed \(\beta>0\).

These estimates do not establish (2) on all remaining finite profiles.

## 3. What is needed if one selects by slope alone

There is a separate sufficient criterion. Write
\(r=\log(k_R/k_L),\ T=\log K,\ q=D/(p+D),\ w=p+D\).
Assume \(\dot I_L\ne0\) when \(r\ge0\), allowing both
presentations at a tie. Then a detached component must contain
an **equal-slope** profile at which \((T,r)\) has rank below two
on the matching surface. A sufficient second test is therefore
regularity of \((T,r)\) at equal slopes below the upper collar.
In a shooting chart this is the nonvanishing of the determinant
of the three rows \(d\tau_R,dT,dr\). Use the analytic cap
continuation for the slope, or any smooth extension from the sheet.

Indeed on the selected side the nonzero derivative is exactly
transversality in \(w\) by [the ray identity](README.md#proof-of-the-equivalence).
There \((g,q)\) are local coordinates. If no tie occurs, one
orientation works everywhere and \(g\) attains its maximum by
the same boundary argument as before, a contradiction. The
tie subset is closed, and \(T\) has a maximum on it by compactness
above positive cutoffs. Full rank would allow \(T\) to increase
on that subset. This proves the criterion without assuming
regularity of the tie set.

There is additional information. A strict selected point on a
detached component must be bracketed at the same \(g\) by **two**
ties of that component, one at smaller and one at larger \(q\).
In fact the set at this \(g\) with \(r\ge0\) is compact by
the boundary exclusion, and its extrema in \(q\) cannot have
\(r>0\), by the local coordinates. Moreover \(g\) itself attains
a maximum on the tie set, and at that point \((g,r)\) has rank
below two. The two rank failures can occur at different points.
This explains why changing the starting axis across \(r=0\)
requires an argument. The objective in §1 already makes its
own selection at a maximum.

At a tie one can express the \((T,r)\) test by a single moment.
Use common volume on \([-1,1]\). A nonzero regular linearized
variation preserving \(T\) and \(r\) must satisfy
\[
                     \int_{-1}^1 x\,\delta G(x)\,dx=0.
\]
Conversely that moment suffices to preserve \(r\) for a regular
fixed-\(T\) variation there. Integrating \(Q''=6G-2\) gives
\(k_L-k_R=6\int xG\,dx\). In this calculation the coordinate
is **fixed to both axes**. The moments in §1 instead use a
possibly singular variation on a moving interval.

## 4. An interval test at a switch of order four

The [verifier](equal_switch.py) proves the existence of an
equal-slope order-four match at \(K=3/125\), with
\[
 .16120<g_L<.16122,\quad .08775<g_R<.08777,\quad
 .30553<k_L=k_R<.30554
\]
on \([-1,1]\), with \(W_L<0<W_R\). It is regular in both
\((T,r)\) and \((g_i,r)\). Both endpoints pass the strict test
\(W_{\rm start}\dot I_L<0,\ 0<\dot I_J/\dot I_L<1\), including
the endpoint selected by (1). In unit starting slope the bounds are

| Starting axis | \(\dot I_L\) | \(\dot I_J\) |
|---|---:|---:|
| Right | \((-97,-96)\) | \((-61,-60)\) |
| Left | \((93,94)\) | \((54,55)\) |

This gives a local result at a switch. It neither enumerates all
equal-slope solutions nor proves order-four connectivity.

**Verification.** Use the [two regular halves](../../../ODD_PEAKS.md#1-matching-at-a-regular-interior-point)
with four unknowns per end, \((g,G',k,e)\) where \(e\) is the
inward mode in the common scale. Impose all six midpoint equations
and append \(k_R-k_L=0,\ K_L=3/125\). Continuation at the regular
midpoint gives the same conserved \(K\) on both halves. The
[Taylor enclosure](../../../verify_odd_peaks.py) uses degree 84
and 19 steps on each half. With the rounded centre recorded in
the script, the radius \(10^{-21}\) in max norm, midpoint inverse
\(P\) and interval Jacobian \(M\), the residual divided by the
radius after applying \(P\), plus \(\|1-PM\|_\infty\), is below
\(3\cdot10^{-8}\). This proves existence, local uniqueness and
invertibility by contraction. The [node calculation](../../../nodal_shoot.py)
also certifies positive \(Q,G\) in the interior and four zeros
of \(W\) across both halves. Positivity of \(P_i\) and of the
conserved quantity gives positivity of the pressure throughout by
the same conservation law as in the two-half proof.

The last two rows of the invertible system, rescaled at the zero,
give \(dr,dT\), so the script solves for the two tangent vectors.
On each side \(U_i=\log(g_i^2 p_i),\ h_i=-\tfrac12\log p_i\).
It checks \(g_{i,T}|_r>0,\ U_{i,r}|_T\ne0\), and solves
\(dh_i=a_i\,dU_i+b_i\,dT\). To determine the signed multiplier
use the [interior two-form](variation.md#derivation) on
\((\chi_R,\chi_L)\), where each \(\chi\) varies \(h_i\) at
fixed \(U_i,T,k_i\) from its own axis. Compute the interior
pressure from
\[
 P=Q'G'+QG''-Q(G')^2/G+2G(1-G).
\]
Differentiate in the inward coordinate on each half, reversing
the three velocities on the right at the midpoint.
The common multiplier is
\(\Omega=2\sqrt3 k_R\partial_{h_L}\tau_R
       =2\sqrt3 k_L\partial_{h_R}\tau_L\in(-2.547,-2.546)\).
Hence for the response from the end opposite \(i\), with common
slope \(k\), the two unit-slope derivatives are
\(-\Omega(a_i+2b_i+1/2)/k,\ -\Omega b_i/k\).
This also checks the sign separately from the local inversion.

### A distinct switch for the modified moment coordinate

At the same \(K=3/125\), the verifier proves a second order-four
match with
\[
 -.012387<\log(k_R/k_L)<-.012386,\qquad
 .09781<-c_L=c_R<.09783,
\]
using [the modified coordinate](moment_obstruction.md#1-two-necessary-equations-with-an-adaptive-choice-of-axis).
There \(0.26<\partial_r\log|c_L|<0.28\) and
\(-0.28<\partial_r\log|c_R|<-0.26\) at fixed \(K\). Hence the
[selected maximum of the two magnitudes](selected_shape.md) has a
strict local minimum here. Both pure derivative signs hold in both
orientations. The test (1) strictly selects the left jets here even
though \(k_L>k_R\). At the earlier equal-slope solution,
\(.09814<-c_L<.09816,\ .09749<c_R<.09750\), so the two switches
are distinct. The enclosures do not assert that they belong to
the same arc.

For the second contraction replace \(k_R-k_L\) by \(c_L+c_R\),
using the target \(K\) throughout this row. The other seven
equations are unchanged, so this extension agrees on the roots.
The script brackets the upper homogeneous \(m\) and the two
affine comparison warps by bisection of strictly decreasing
functions. For differentiation of this row at fixed \(K\) use
\[
 V\,dc=\left(\frac{2e^U-\widehat g^3}{D_0}+c\right)dU-d\log g,
 \qquad D_0=3e^U+\widehat g(e^U-\widehat g^3)/(1-\widehat g).
\]
The same degree, steps and radius give a contraction sum below
\(10^{-6}\). At either solution replace this row by \(dr\)
and solve the resulting interval system separately to obtain the
tangents in \(r,T\). In the response formula the denominator is
now the starting slope. The factor in the comparison (1) is
\(g_i k_i^3|e_i|\) in the common volume gauge.

Run with python-flint and assertions enabled from the project root.

~~~sh
python3 -B research/detached/general/equal_switch.py
~~~

All analytical arguments and interval checks here are outside Lean.
