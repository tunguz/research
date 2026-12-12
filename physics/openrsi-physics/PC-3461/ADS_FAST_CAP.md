# Fast variation of a moving simple cap

This gives a test for the compact components in
[the band theorem](ADS_BAND_TOPOLOGY.md) by a single regular stable
half-line. It also describes how to interpolate the
[asymptotically matched pairs](ADS_STABLE_PAIRS.md) through the
larger space of simple caps, allowing singular axes.

Keep the notation of the pair theorem. Normalize \(q_\infty=1\), so
the leading oscillator is \(\rho e^{-\gamma s/2}\cos(\omega s+\theta)\)
in the \(h\) coordinate. Fix any one nonconstant stable trajectory
with this normalization as a reference. Allow \(Q\) to have a simple
left zero at \(x_0\) with slope \(\kappa>0\), both free. Keep
\(K,\rho,\theta\) fixed and require
\[
              x(s)-x_{\rm ref}(s)\longrightarrow0 .
\]
Write \(\epsilon=e^{-\gamma s/2}\).

**Theorem.** All these trajectories form one real analytic family
parametrized by the full real line
\[
         c=\lim_{s\to\infty}\epsilon^{-4}(r-r_{\rm ref}) .
\]
The cap functions \(x_0,\kappa,\tau\) are analytic in \(c\). Here
\(\tau\) is the exponent angle of the
[simple-cap construction](ADS_SPHERE.md#2-singular-cap-coordinates).
For an asymptotically matched pair as in (1) of the pair theorem,
the two parameters in this family have identical
\((x_0,\kappa,\tau)\). In particular \(x_0'(c)=0\) somewhere
between them, possibly at a singular axis.

More directly, **either** source of closed high-order surfaces
over a compact angular band forces a nonconstant stable shot with
a **regular** simple left cap at which \(x_0'(c)=0\). In fact for
every nonzero triple \((v_1,v_2,v_3)\) there must be a nonconstant
regular stable shot with
\[
                    (x_0',\kappa',\tau')
                    \ \text{parallel to }(v_1,v_2,v_3),           \tag{1}
\]
allowing the zero vector. The shots here are in the band, with
unit slope at their axes, and can depend on the direction. The
derivative uses the one-parameter family above, keeping the normalized
asymptotic data fixed. This also gives one way to test a change in
the fixed-level circle counts. At a nonconstant regular stable shot,
vanishing of the stable gradient in the two initial profile variables
is equivalent to \(\kappa'=\tau'=0\). Vanishing of the full gradient
is equivalent to \(x_0'=\kappa'=\tau'=0\).

Here is a formula for \(x_0'\) alone, applying to regular and singular
simple caps. Use the unit-slope inward variable
\(\xi=(x-x_0)/\kappa\) and let
\[
          G\sim g\,\xi^\alpha,\quad P\sim P_0\,\xi^\beta,\quad
 \alpha=1-\cos\tau+\sin\tau/\sqrt3,\qquad
 \beta=-2\sin\tau/\sqrt3 .
\]
Let \(\delta\) be the variation shot **from the cap** with
\(x_0,\kappa,\tau\) fixed and
\[
 \delta\log K=1,\qquad
 \delta\log g=(1+\alpha)/6,\qquad
 \delta\log P_0=(2+\beta)/6 .
\]
Then
\[
            \boxed{\displaystyle
               x_0'(c)=\frac{3}{2\gamma}
                 \lim_{s\to\infty}e^{-\gamma s}\delta p(s).}   \tag{2}
\]
At a regular cap this variation increases \(g,L(x_0),J(x_0)\)
by the same logarithmic increment. In particular it holds the
two ratios \(L(x_0)/g,J(x_0)/g\) fixed. This gives an equivalent
one-dimensional radial test for \(x_0'\), without choosing a
backward initial condition at infinity.

No universal sign of (2) is assumed or obtained here. Its strict
positivity on the regular locus would exclude the compact components
from both sources, but would not alone show that every fixed-\(K\)
fiber consists of a single circle.
The [symbolic checks](verify_ads_fast_cap.py) verify the radial
pairing and the derivative transformation.

## 1. The entire parameter line

In the [energy coordinates](FIXED_K_TAIL.md#one-long-side-or-two)
\(r,p,\Gamma\) near \(E_+\) use differences
\(X=(u,v,w)\) from the reference trajectory. The system reads
\[
 u_s+2\gamma u=f_1,\qquad v_s-\gamma v=f_2,\qquad
 w_s-M_+ w=f_3 ,
\]
where \(M_+\) has eigenvalues \(-\gamma/2\pm i\omega\).
On \(|X|\le\epsilon\) with \(s\) sufficiently large, each \(f_i\)
is analytic, vanishes at zero, and satisfies the Lipschitz bound
\[
 \begin{aligned}
    |\Delta f_1|&\le A(\epsilon|\Delta u|+|\Delta v|+|\Delta w|),\\
    |\Delta f_2|&\le A(\epsilon^2|\Delta u|+
                           \epsilon(|\Delta v|+|\Delta w|)),\\
    |\Delta f_3|&\le A\epsilon|\Delta X| .
 \end{aligned}
\]
For the second bound restrict also \(|v|\le\epsilon^2\).
These are exactly the bounds from the
[fast variation](ADS_JACOBI.md#2-stable-and-fast-fields-at-infinity)
using \(p_s=rp/2-p^2/4-3y^2\), with \(y_r=O(\epsilon)\).
They also hold on small complex neighborhoods with a larger constant.

On a sufficiently late interval \(s\ge s_0\) use the sup norm of
\[
           |u|/\epsilon^4+(|v|+|w|)/\epsilon^{9/2}.
\]
Prescribe \(c\) in any fixed bounded disk and update by
\[
 \begin{aligned}
 u(s)&=c\epsilon(s)^4-\int_s^\infty
                                e^{2\gamma(\sigma-s)} f_1(\sigma)\,d\sigma,\\
 v(s)&=-\int_s^\infty e^{\gamma(s-\sigma)} f_2(\sigma)\,d\sigma,\\
 w(s)&=-\int_s^\infty e^{M_+(s-\sigma)} f_3(\sigma)\,d\sigma .
 \end{aligned}
\]
The Lipschitz constants in this norm are \(O(\epsilon(s_0)^{1/2})\).
Indeed \(f_1\) gains at least the half-power beyond \(\epsilon^4\),
while the remaining equations gain at least the half-power beyond
\(\epsilon^{9/2}\). The map is a contraction on a closed ball with
radius twice the disk radius plus one after increasing \(s_0\).
It gives the analytic solution, with
\[
        u=c\epsilon^4+O(\epsilon^5),\qquad
        v=O(\epsilon^6),\qquad w=O(\epsilon^5)
\]
by substitution. Conversely every normalized solution with the
given limits satisfies these estimates by the finite difference
argument in [the pair theorem](ADS_STABLE_PAIRS.md#2-the-remaining-constant-at-infinity).
It satisfies the integral equations and belongs to the contraction
ball on a sufficiently late interval.

Obtain \(q,x\) uniquely by integrating
\((\log(q/q_{\rm ref}))_s=u/2,\ (x-x_{\rm ref})_s=q-q_{\rm ref}\)
from infinity. In particular their differences have the expansions
of that same argument. For each real \(c\) this trajectory has a
simple past end by [the sphere theorem](ADS_SPHERE.md#1-every-past-end),
as its leading oscillator is nonzero. The local analytic inverse at
the simple cap recovers the three normalized cap coordinates and
also the slope and position, by rescaling and translating \(q,x\).
These are analytic functions on the full parameter line.
Two matched solutions have the same position, slope and angle
since their original axes were regular, at zero and of unit slope.
The interpolation claim now follows from Rolle's theorem.

## 2. The variation identity at the cap

With \(t=\log K\), write \(U_0=2\log g+\log P_0\),
\(H_0=2\sqrt3\,h_0+4\tau\), \(h_0=-\frac12\log P_0\).
Use the conserved extended one-form
\[
 \overline{\mathcal F}=q[2\,dp+6y\,dh-(r-p/2)dU]-\mathcal A\,dt,\qquad
 \mathcal A=q(p/2-y-2r/3)+2x/3 .
\]
The cap limit, including variable position and slope, is
\[
 \overline{\mathcal F}=\kappa\zeta-\tfrac23 x_0\,dt,\qquad
 \zeta=-\cos\tau\,dU_0+\sin\tau\,dH_0
                 -(1/3-\cos\tau-\sin\tau/\sqrt3)\,dt .          \tag{3}
\]
This follows from the [simple-cap flux](ADS_LAGRANGIAN.md#1-a-variation-on-both-sides-of-the-regular-surface).
Translation adds \(2x_0/3\) in the primitive \(\mathcal A\)
and scaling by \(\kappa\) multiplies the unit-slope expression.
Changing either with the normalized orbit fixed has no contribution
from \(dp,dh,dU\) at a fixed proper-time cut.

Let \(v=\partial_c\) and let \(z\) be any first variation from
the cap. By section 1 and the estimates of the pair theorem,
\[
 \begin{aligned}
   dr(v)&=\epsilon^4+O(\epsilon^5),&
      dp(v),dU(v)&=O(\epsilon^6),\\
   d\Gamma(v),dh(v),dy(v)&=O(\epsilon^5),&
      d\log q(v)&=O(\epsilon^4),& dx(v)&=O(\epsilon^2).
 \end{aligned}
\]
These follow with derivatives by the complex contraction estimates.
In particular \(\mathcal F(v)=0\), where \(\mathcal F\) omits the
term with \(dt\). For the general variation \(z\), the limiting
unstable coefficient
\[
        C(z)=\lim_{s\to\infty}\epsilon^2 dp(z)
\]
exists. It is a positive multiple of the differential of the
signed stable test, by [its scalar difference equation](ADS_JACOBI.md#3-necessity-and-sufficiency-of-the-two-tests),
including the [parameter variation](ADS_JACOBI.md#5-a-second-moment-for-the-full-gradient).
Only estimates near infinity enter here, so the argument applies
also when the initial simple cap is singular. The state variations
and \(d\log q(z)\) are \(O(\epsilon^{-2})\), and
\(\epsilon^2 dU(z)\to C(z)/\gamma\). Using
\(\mathcal F(z)=O(\epsilon^{-2})\) by the conserved form, evaluate
the exterior derivative
\[
 d\overline{\mathcal F}=d\log q\wedge\mathcal F+
       q[6\,dy\wedge dh-(dr-dp/2)\wedge dU]-d\mathcal A\wedge dt
\]
on \(v,z\) at infinity. The only surviving term is
\(-q\,dr(v)\,dU(z)\), giving
\[
                d\overline{\mathcal F}(v,z)=-C(z)/\gamma .
                                                                 \tag{4}
\]
Here \(\mathcal A\) has variation tending to zero on \(v\) because
the position at infinity is aligned. The term with \(dx\) is
essential for this conclusion.

For the radial variation \(\delta\) in the theorem,
\[
  dU_0(\delta)=1-\cos\tau/3,\qquad
  dH_0(\delta)=-1/\sqrt3+\sin\tau/3.
\]
Consequently \(\zeta(\delta)=0\) and
\(d\zeta(\cdot,\delta)=0\). Substituting in (3)–(4) proves (2).
Equivalently, allow the scalar constant \(c_{\rm curv}\) of
\(Q_{xx}=6G-2c_{\rm curv}\) to vary, with the corresponding log
equation \((Q(\log G)_x)_x=2G-2c_{\rm curv}+L\). Keep the unscaled
cap constants \(g,P_0,K,\kappa,\tau\) fixed and vary
\(d\log c_{\rm curv}=-1/6\). Indeed normalizing the scalar constant
back to one multiplies \(x,Q\) by \(c_{\rm curv}\) and divides
\(G,P,K\) by \(c_{\rm curv},c_{\rm curv}^2,c_{\rm curv}^6\)
respectively, with \(\kappa\) unchanged. Thus the normalized
leading terms have the stated increments. One can always translate
the axis back to its prescribed position.

## 3. The regular test in every direction

At a regular base cap, take \(z\) tangent to the initial regular
family with fixed position and slope. Formula (3)–(4) becomes
\[
  \frac{C(z)}{\gamma}
      =\kappa'\big(dU_L(z)-\tfrac23 dt(z)\big)
       -\kappa\tau'\big(2\sqrt3\,dh_L(z)+dt(z)/\sqrt3\big)
       +\tfrac23 x_0' dt(z) .                                  \tag{5}
\]
In particular the claims about both gradients follow. In the unit
initial normalization (5) is a fixed invertible linear transformation
of the three derivatives in (1), up to multiplication by the positive
\(\gamma\).

To see the compact-component obstruction, first take any compact
regular stable component in the open angular range. Neither pole
is on it. If the full gradient vanishes at a point, (1) follows
for every direction there. Otherwise this component is a compact
smooth closed surface in \((t,U_L,h_L)\). Every nonzero covector
occurs as a normal direction on this surface by maximizing its
linear function. Thus the differential of the stable test is
parallel to that covector at the maximizing point. Equation (5)
gives (1).

For the two sources in [the band theorem](ADS_BAND_TOPOLOGY.md),
use the last paragraph of
[the pair obstruction](ADS_STABLE_PAIRS.md#3-moment-conditions-and-high-orders).
A bounded complementary component yields such a compact stable
component. A component of the open recollapse domain missing both
faces supplies either a point with vanishing full gradient on its
boundary or a compact stable component in its closure. These
arguments use closedness and allow the latter closure to touch
a face of the original band. This proves the asserted test.
