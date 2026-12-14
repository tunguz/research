# The slope sum and the large angular gaps

Fix a closed band \(J\subset(0,32/729)\) and order the axes on
the unit volume interval. Use the [small-gap notation](SMALL_ANGULAR_GAP.md)
\[
 \begin{gathered}
 N=n+1,\quad \tau=\log K,\quad
 K=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2,\\
 s_0=\gamma^2=3m-1,\qquad \omega=\tfrac12\sqrt{25-35m},\qquad
 k=\omega/\gamma,\qquad d=\pi/k,\qquad \varepsilon=e^{-Nd},\\
 r=\log(k_R/k_L),\qquad s=k_L+k_R,\qquad
 z=\tanh^2(r/2),\qquad M=(2-s)/6,\\
 P(s,z)=8M(M^2-s^2z/4)(1-2M)((1-M)^2-s^2z/4),\\
 D(s,z)=1-K/P(s,z),\qquad \delta=D(s,z),\qquad
 \delta_0(r)=D(s_0,\tanh^2(r/2)).
 \end{gathered}
\]
Thus \(P(s,z)\) here denotes the angular constant of the affine
comparison. It is distinct from the field denoted by \(P\) in
the differential equations.

**Theorem.** Uniformly for \(K\in J\) at sufficiently high order,
for each sign of \(W(0)\) separately:

* The gap \(\delta\) on the **entire** fiber of that sign has
  a unique global maximum. It is a nondegenerate maximum on
  the component reaching Kerr. It occurs at \(r=O(N\varepsilon)\),
  exactly zero at odd orders. Its value is
  \(\delta_{\max}=\delta_0(0)+O(N\varepsilon)\).
* There is a uniform \(B>0\) such that **every** prescribed
  gap \(B N\varepsilon\le g<\delta_{\max}\) occurs exactly
  twice, on opposite sides of this maximum along the attached
  arc. These hits are transverse. The two signs have the same
  maximum at even orders by reflection.
* On every profile, including the resonances,
  \(s=s_0+O(N\varepsilon)\). On any detached component,
  \[
        s_0-s\asymp\delta\asymp N\varepsilon,\qquad
                       |r|=Nd+O(1).
  \]
  This is a **signed** deficit in the sum of slopes. No such
  component is known.

Together with [the small-gap count](SMALL_ANGULAR_GAP.md), this
gives exhaustive counts except for the window
\(b N\varepsilon<g<B N\varepsilon\) with two fixed positive
constants. Even on the attached arc there are
[logarithmically many folds](GAP_OSCILLATIONS.md) in this
window, for a suitable choice of its constants. The maximum
here is of the gap at **fixed** \(K,n\). This gives no value
for the maximum of \(K\) over an order.

## 1. A derivative that measures the slope sum

Let \(U_i=\log(G_i^2 P_i)\) be the two endpoint values, using
the field \(P_i\) here, and put
\[
 h=(1+e^r)^{-1},\qquad
 U_d=2\log((1-2m)(1-m)),\qquad
 V=h U_L+(1-h)U_R-U_d .
\]
On the regular central arc take coordinates \(\tau,r\).
The [first variation](ADS_VARIATION.md) gives the exact identity
\[
 \left.\partial_\tau V\right|_r
      =\frac23\left(\frac1s-\frac1{s_0}\right).                  \tag{1}
\]
Indeed \(h=k_L/s\), and direct differentiation gives
\(\partial_\tau U_d=2m/(3m-1)=2(1+1/s_0)/3\).
We will use (1) even for \(r\) growing linearly in the order.
Keeping \(r\) fixed in this derivative matters.

Consider sequences with \(n\to\infty\) and \(Nd-|r|\to\infty\).
Both lengths \(T_i\) of the [outward passages](FIXED_K_TAIL.md)
then diverge. Use the angle, signs and constants of
[the endpoint calculation](ADS_ENDPOINTS.md#2-the-two-endpoints),
in particular
\[
 E_i=e^{-\gamma T_i},\qquad b=\rho\sin(2t),\qquad
 |\rho|=\operatorname{sech}(\pi k),\qquad
 C=A_0 e^{-c_e}>0 .
\]
Here \(b\) is an angular function only in the proof, unrelated
to the small-gap cutoff. The angle \(t\) is the increasing
column-length reparametrization of \(\theta\). For lifted
integers \(j_L+j_R=N\), write
\[
 \Psi(\theta)=\psi(\theta)+\psi(-\theta),\qquad
 \Xi(\theta)=\psi(\theta)-\psi(-\theta).
\]
The two angle equations and the slope ratio give
\[
 E_LE_R=\varepsilon e^{\Psi(\theta)/k}(1+o(1)),\qquad
        k r+\Xi(\theta)=(j_R-j_L)\pi+o(1).                      \tag{2}
\]
Also \(h=E_R/(E_L+E_R)(1+o(1))\) and
\(1-h=E_L/(E_L+E_R)(1+o(1))\), with **relative** errors
for both. The endpoint formulas give
\[
 \begin{aligned}
 U_L-U_d&=C E_L[E_R+b(E_L+E_R)+o(E_L+E_R)],\\
 U_R-U_d&=C E_R[E_L-b(E_L+E_R)+o(E_L+E_R)] .
 \end{aligned}
\]
Their weighted sum cancels the two \(b\) terms. In particular
\[
                   V=C\varepsilon e^{\Psi(\theta)/k}
                                         +o(\varepsilon).       \tag{3}
\]

## 2. Why the error can be differentiated

We detail the extra angular-constant control needed for (3).
At a sequence of real base profiles put
\[
            \tau=\tau_*+\zeta/N,\qquad r=r_*+v .
\]
Equations (2)–(3) hold locally with errors \(o(1)\) through
any fixed number of derivatives in \((\zeta,v)\), after
dividing (3) by the **base** \(\varepsilon_*\). In differentiating
we can freeze \(C,\psi\) and the central change of angle at the
base value of \(K\). Keep \(k,\varepsilon\) variable in (2)–(3).

Here is a proof. Change the angle lift at the base to keep
\(\theta\) bounded, changing \(j_i\) accordingly. Then
\(T_i=O(N)\). Use unknowns \(T_i-T_{i,*}\) and the central mode
amplitude divided by
\(a_*=(E_{L,*}+E_{R,*})^{1/2}\). It is bounded above and below
away from zero in these units. The holomorphic contraction of
[the central boundary problem](FIXED_K_TAIL.md#the-central-boundary-problem)
applies on fixed small complex neighborhoods of these unknowns,
the angle and \(\zeta\). In fact \(\gamma,\omega\) differ from
their real base values by \(O(|\zeta|/N)\) by the simple upper
root. On the linearly rescaled integration segments this changes
the complex exponential arguments by a uniformly bounded amount.
The scalar kernels and the free rotation with damping thus obey
the same bounds up to fixed factors. The reference hyperbolic
tangent has no pole on these segments, and its difference from
one at the outward end still has exponential decay in base
time. Conjugating the matrix perturbation by the free propagator
therefore gives the same integrable majorant. The convolution
and contraction proof using the real base weights is unchanged,
taking the complex neighborhoods sufficiently small. This also
bounds the normalized mode transfer, the log slope with
\(\gamma T_i\) subtracted and the normalized initial velocity
\(p_i(0)/a_*^2\) on these neighborhoods.

Use the two lifted phase equations, the summed initial velocity
equation divided by \(a_*^2\), and the log ratio equation.
On the real boxes the matching expansions hold uniformly by
the sequential results for varying \(K\) in the band, enlarged
slightly. For the angle equations subtract the fixed lifted
multiples of \(\pi\) on the local branches. The remaining
functions are bounded on smaller complex boxes by the preceding
bounds, using the nonzero divided mode for the phase. One can
use the end transfer \(D_e\) at the real base and the local
holomorphic square root of the bilinear squared norm near the
divided vector. In the real leading terms all continuous coefficients can be frozen
at base \(K\) with \(o(1)\) error, except in arguments multiplied
by unbounded lengths or integers. Cauchy bounds and real
difference quotients now give convergence of every fixed finite
number of derivatives on smaller real boxes. This uses only
uniform smallness in value and uniform bounds one or more
derivatives higher.

The scaled implicit equations have a uniformly bounded inverse
linearization. Indeed first solve the phases for the lengths,
with diagonal coefficient \(\omega\), then the ratio for the
angle, with coefficient \(-\Xi'(\theta)/k\), and finally the
velocity equation for the scaled amplitude, with nonzero
derivative by the positive sum of the two quadratic terms.
These diagonal entries are separated from zero on the band.
The small errors preserve invertibility. Uniform higher
derivative bounds then give a common real box for the implicit
solutions, with bounded derivatives of every fixed order.
For example the factor \(k r\) has bounded derivatives in
these parameters since \(r=O(N)\).

For the endpoint expansion one needs smallness after division
by \(E_{i,*}a_*^2\), which may be much smaller than \(a_*^4\).
Use [the single-wing flux argument](ADS_ENDPOINTS.md#1-flux-on-an-outward-segment)
at fixed \(\zeta\). With central normalization \(q(0)=1\)
and phase solved, the reciprocal outer slope and its parameter
derivatives are \(O(E_{i,*})\). The central velocity \(p\) and
its derivatives are \(O(a_*^2)\), while \(y\) and \(h_{\rm field}-h_0\)
are \(O(a_*)\), using \(h_{\rm field}=-\tfrac12\log P\).
These estimates apply also down to zero scaled amplitude,
by the single phase equation with divided mode. The flux
expression with the amplitude derivative therefore gives
\(O(E_{i,*}a_*^2)\) for that derivative of \(U_i\), with all
fixed numbers of further local derivatives. This controls the
change from zero amplitude.

At zero amplitude use the affine solution in unit inward slope.
It has \(G=g+c x,\ Q=x+(3g-1)x^2+c x^3\). At the central
stationary point \(x_c\) of \(Q\) near the limiting double root,
\(Q(x_c)\) is the reciprocal squared outer slope in the central
normalization. The affine parameters are regular in
\((K,Q(x_c))\). Indeed \(Q_{xx}\ne0\) and
\(\partial_c Q(x_c)=x_c^3\ne0\) there, and along the double-root
curve \(K=K_{\rm hom}(m)\) has nonzero derivative.
Thus \(U_i-U_d=O(E_{i,*}^2)\) there with the same derivative
control. This argument keeps the actual \(U_d(K)\) throughout.
Together the two estimates bound the normalized endpoint
differences with all needed derivatives. Apply real difference
quotients to the endpoint formulas as above, and multiply the
errors by the respective slope fractions. This proves the
claimed differentiated (3), even for unbounded length difference.

## 3. The leading term in the sum

Define \(\theta_0\) by the second equation of (2) with its
error removed. This is possible since \(\Xi'>0\) is bounded
away from zero. Shifting \(j_R-j_L\) by two shifts \(\theta_0\)
by \(\pi\), without changing the following functions:
\[
 A(r)=e^{\Psi(\theta_0)/k},\qquad
 b(r)=\rho\sin(2t(\theta_0)),\qquad \eta=r/(Nd).
\]
The parity in these functions is that of \(N\).
The [central scattering calculation](ADS_FOLDS.md#2-shape-of-the-limiting-periodic-factor)
gives \(\Psi'/\Xi'=b\). Thus at fixed \(r\), at the base
\[
 \partial_\zeta\log(\varepsilon A)
       =-d_\tau-\frac{k_\tau}{k}\frac rN b+O(1/N)
       =-d_\tau(1-\eta b)+O(1/N).                               \tag{4}
\]
Indeed differentiation of the phase difference contributes
\(\partial_\zeta\theta_0=-k_\tau r/(N\Xi')\) with the frozen
coefficients. The second term cannot generally be discarded.
Here \(d_\tau<0\), since \(m\) decreases with \(K\) and
\(\gamma/\omega\) increases with \(m\).

Combining (1)–(4) yields, with any fixed number of \(r\)
derivatives along sequences with \(Nd-|r|\to\infty\),
\[
 \boxed{\displaystyle
 \frac{s_0-s}{N\varepsilon}
     =L(K) A(r)(1-\eta b(r))+o(1),\qquad
       L(K)=-\tfrac32 s_0^2 C d_\tau>0 .}                        \tag{5}
\]
One can freeze the coefficients separately at the base of
each sequence element, so these are the actual real
coefficients at its \(K\). The two functions \(A,b\) are
\(2d\)-periodic in \(r\). Reflection interchanges the two
ends, sends \(b\) to \(-b\) and leaves \(A\) unchanged.
On the band the leading term of (5) is uniformly bounded above
and below by positive constants in this regime.

## 4. The extremes and the maximum

In either remaining regime \(Nd-|r|=O(1)\), the
[one-sided gap bound](ANGULAR_GAP.md) gives
\(\delta=O(N\varepsilon)\), including the resonances by
continuity. The smaller slope is \(O(\varepsilon)\) and
\(s\to s_0\) in the sense of differences by the limiting
affine cap, as in [the leading coefficient proof](GAP_COEFFICIENT.md#1-the-quadratic-term).
At \(z=1\) one has
\[
 P(s,1)=K_{\rm hom}((1+s)/3),\qquad
 P_s(s_0,1)=K_{\rm hom}'(m)/3<0 .
\]
Also \(1-z=O(\varepsilon)\). It follows by a Taylor expansion
and inversion that
\[
       s-s_0=O(N\varepsilon),\qquad
       \delta=D_s(s_0,1)(s-s_0)+O(\varepsilon).
\]
The [uniform slope range](FIXED_K_TAIL.md) bounds \(|r|-Nd\)
above, so the bound on \(s-s_0\) is global by the two cases.
On detached components at high orders the
[localization theorem](INTERIOR_SEPARATION.md) places every
point in these extremes and \(\delta\asymp N\varepsilon\).
This proves the signed assertion.

In the central regime we have the stronger expansion from (5)
\[
 \delta=\delta_0(r)-N\varepsilon D_s(s_0,z)
               L(K) A(r)(1-\eta b(r))+o(N\varepsilon),          \tag{6}
\]
again with any fixed number of \(r\) derivatives. In particular
on \(|r|\le Nd-H\), for some sufficiently large constant \(H\),
\(\|\delta-\delta_0\|_{C^2}\le C_1 N\varepsilon\).
Here and below the passage from sequence estimates to one
large fixed cut follows by contradiction, taking \(H,n\to\infty\).
The regular arc and its attachment on this range are given by
[the central rectangle](DETACHED_LEVELS.md#1-identifying-the-closed-surfaces).

Since \(s_0<1/2\), the two factors depending on \(z\) in
\(P(s_0,z)\) are strictly positive on \([0,1]\) and decrease
with \(z\). Thus \(\delta_0\) is even, strictly decreasing
for \(r>0\), with \(\delta_0''(0)<0\). Uniformly on the band
\[
 \delta_0(r)=a(K)e^{-|r|}+O(e^{-2|r|}),\qquad
 a(K)=-4D_z(s_0,1)>0,
\]
with the same expansion differentiated on each end. In
particular \(|\delta_0'|\gtrsim e^{-|r|}\) outside any fixed
neighborhood of zero. These facts show that on
\[
                   |r|\le Nd-\log N-H_1
\]
for large fixed \(H_1\), the gap has exactly one critical
point, a nondegenerate maximum at \(O(N\varepsilon)\).
Indeed one uses strict concavity near zero and strict derivative
sign elsewhere. Reflection fixes the maximum at odd orders
and exchanges the two maxima at even orders.

Everywhere outside this last interval, including its two
boundary points, \(\delta\le C_2 N\varepsilon\) by the global
bound on \(s-s_0\) and the decay of \(\delta_0\). Choose
\(B>C_2\). Strict monotonicity on either side of the maximum
now gives the claimed exhaustive large-gap counts. The value
of the maximum also follows from (6). All constants and order
cutoffs in the theorem are existential. The
[symbolic checks](verify_slope_sum.py) supplement the analytic
argument, which is outside Lean.
