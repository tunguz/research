# Compactness of the maximum critical set

Fix \(0<K<32/729\). Use the regular recollapse domain
\(\mathcal U\), the function \(\mathcal M=\max U\), and the
outward wing data of [the maximum test](ADS_MAXIMUM.md).
Write \(m,\gamma,\omega\) for the upper root, decay parameter
and frequency of [the long wings](FIXED_K_TAIL.md), and use
\(k=\omega/\gamma\).

**Theorem.** In the open three-dimensional starting section
\[
 p=0,\qquad D(U,h)+3y^2=0,\qquad (y,D_h)\ne(0,0),\qquad r\in\mathbb R
\]
with \(q=1\), the locus
\[
                        \tau=\tau_r=\kappa_r=0                 \tag{1}
\]
is compact. In particular the critical points of \(\mathcal M\)
off the lower homogeneous shot belong to a compact analytic test
on finite wings bounded away from either homogeneous pole. There
are only finitely many critical **values** in \((U_-,U_+)\).

Every sufficiently low level in this interval is a single circle.
Every sufficiently high level is a disjoint union of
\[
                         1+m_+(K)+m_-(K)
\]
circles. One circle contains two affine points, and on the others
the sign of minus the initial \(G_{xx}\) distinguishes the
\(m_+\) and \(m_-\) circles.

Thus a critical-level analysis at fixed \(K\) can be confined
to a compact part of the finite-wing problem. The theorem gives
neither effective cutoffs nor a uniform bound in \(K\) at possible
changes of these counts. It does not assert that (1) is empty.
The [symbolic checks](verify_ads_critical.py) treat in particular
the oscillator identity in section 3 below.

## 1. Large slopes and regular perturbations

At the wing start put \(r=2a\). Recall
\[
 \begin{gathered}
 q=\sqrt Q,\quad x_s=q,\quad r=Q_x/q,\quad
 p=U_s,\quad y=h_s,\quad Z=p^2/4+3y^2,\quad rp=D+Z,\\
 q_s=rq/2,\qquad r_s=6G-2-r^2/2,\qquad
 (p/q)_s=-Z/q,\qquad y_s=-ry/2-D_h/6 .
 \end{gathered}
\]
Use \(D\) for the potential here, and \(D_*\) for the affine
double-end cap denoted by \(D\) in the sphere theorem.
A multiplication of \(q\) by \(c>0\) rescales lengths and
slopes by \(c\), and leaves \(r,p,y,U,h\) unchanged.

### A large negative \(r\)

As \(r\to-\infty\), uniformly on the entire compact sphere of
\((U,h,y)\), the wing is close to a simple cap. More precisely
\[
                     \kappa_r=-1+o(1).
\]
To see this, reverse orientation and put \(N=-r\). On the inward
cut \(r=N\), the three observables \(U,h,h_s/r\) in
[the cap construction](ADS_SPHERE.md#existence-uniqueness-and-local-coordinates)
are \(U,h,-y/N\). In terms of unit-slope cap parameters
\(U_i,h_i,\tau\) they equal
\[
 U_i-4(1-\cos\tau)\log N,\qquad
 h_i-2\sin\tau\log N/\sqrt3,\qquad \sin\tau/\sqrt3
\]
up to \(O(N^{-\eta})\), for some \(\eta>0\), including first
parameter derivatives and derivatives in \(\log N\).
For the last derivative use the differential equations at the cut,
inward distance \(N^{-2}(1+O(N^{-\eta}))\), and the strict exponent
gaps near regular data. For example the log-distance derivatives of
the flux remainders are \(O(N^{-\eta})\) by their source bounds.
The explicit leading map inverts with at most logarithmic loss,
so the perturbed inverse exists on the required data, by contraction
after applying that leading inverse. In particular \(\tau=o(1)\)
and \(U_i,h_i\) stay close to \(U,h\), with bounded derivatives in
\(\log N\). This recovers the given cut state since the small root
for \(p\) in the energy is unique. The unit-cap \(q\) at the cut is
\(N^{-1}(1+O(N^{-\eta}))\) with the same derivative bounds on the
relative error, decreasing \(\eta\) if necessary. Its reciprocal
is \(\kappa\), proving the assertion.

### A large positive \(r\)

Put \(\epsilon=1/r\) and rescale \(q\) by \(\epsilon\).
In this normalization the initial conditions at \(x=0\) are
\[
 Q=\epsilon^2,\qquad Q_x=1,\qquad Q U_x=0,\qquad Q h_x=\epsilon y .
\]
At a fixed small positive \(x_0\) the state converges to that
from the regular axis \(U,h\) of slope one. The errors are
\(O(\epsilon|\log\epsilon|)\), including for differentiation by
\(\epsilon\partial_\epsilon\) and in the remaining bounded data.
Here and below the derivative acts only on the error when the
leading term is independent of \(\epsilon\).

For a proof integrate \(Q_{xx}=6G-2,\ (QU_x)_x=D,\ (Qh_x)_x=-D_h/6\).
For bounded trial functions \(U,h\), \(Q=\epsilon^2+x+O(x^2)\).
In updating \(U,h\), the integrated source terms are \(O(x_0)\)
and the initial flux term is \(O(\epsilon|\log\epsilon|)\).
Differences of trial functions acquire the same small bounds,
since differences of \(Q\) are at most \(C x^2\) times the
sup distance. This gives a contraction on a fixed small ball.
Comparing the update with \(\epsilon=0\), the extra error from
the source denominators is bounded by
\(C\epsilon^2\int_0^{x_0}(\epsilon^2+x)^{-1}\,dx\).
These estimates apply also on small complex neighborhoods of
the remaining data and a disk of radius \(c\epsilon\) about
positive \(\epsilon\) with \(c\) fixed small, giving the
differentiated estimates by Cauchy's inequalities. The fluxes
and state at \(x_0\) then satisfy the same estimates. This proof
also works when \(U,h,y\) vary analytically on the starting sphere.

Away from the upper pole \(A\), the limiting regular initial
data lie in the region \(D\le0\) and reach an opposite simple
cap by [the reflection theorem](ADS_REFLECTION.md).
Thus \(\epsilon\kappa\) tends to a strictly positive limit,
with \(\epsilon\partial_\epsilon(\epsilon\kappa)=o(1)\), by the
analytic cap map and finite transport. This excludes (1).

For approach to \(A\) at the same time, write
\[
   \lambda=6-8m,\qquad h=h_A+d H,\quad y=d Y,\qquad
   \lambda H^2+Y^2=1,\qquad d>0 .
\]
Here \(U\) is determined analytically by the maximum equation,
with \(U=U_++O(d^2)\) since \(D_U=2\gamma^2\) and \(D_h=0\)
at \(A\). Take a fixed later cut of the limiting homogeneous
solution sufficiently close to \(E_+\), using a fixed finite
advance in proper time from \(x_0\) also for nearby data. At this
cut put
\[
             \Phi=p_i-P_s(r_i,\Gamma_i),\qquad
      \Gamma=(q^2 G_{xx}/G,q^3G_{xxx}/G),
\]
using [the analytic stable graph](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
Then
\[
 \Phi=-d^2(c(H,Y)+o(1)),\qquad c(H,Y)>0,\qquad
               \epsilon\partial_\epsilon(\Phi/d^2)=o(1).      \tag{2}
\]
In fact for all small \(\epsilon\ge0\) the order-zero trajectory
is homogeneous and the linear variation of \(p\) in \(d\) vanishes
by \((p/q)_s=-Z/q\). The stable graph is quadratic in \(\Gamma\)
and nonnegative by integration of that equation towards infinity.
At \(\epsilon=0\) the initial \(U_x=D=-3d^2Y^2\), so the quadratic
coefficient of \(p_i\) is strictly negative if \(Y\ne0\).
For \(Y=0\) the first variation of \(h\) starts at \(H\ne0\)
and its derivative is not identically zero before the cut since
\(D_{hh}/6=\lambda>0\) at \(A\). Thus the integral of \(3h_x^2\)
again gives a strictly negative quadratic coefficient. Compactness
of the ellipse and the analytic error bounds just proved give (2).

For clarity, the exit estimate used here and below is the
[finite stable passage](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n)
to the terminal section \(p=-p_0\) of the affine trajectory from
\(E_+\) to cap \(D_*\). In any sufficiently small state neighborhood
of \(E_+\), writing \(S\) for the length in proper time to this
section, the matching equation and the resulting slope are
\[
 \Phi=-e^{-\gamma S}c_1(r_i,\Gamma_i,S),\qquad
 \kappa_{\rm out}=q_i e^{\gamma S}c_2(r_i,\Gamma_i,S),          \tag{3}
\]
where both coefficients tend in \(C^1\) in the displayed variables
to positive limits independent of \(S\). Indeed the difference
from the stable graph satisfies a scalar homogeneous equation
and the log scale is an integral of \(r/2\), as in
[(4) and (7) of that passage](TAIL_STABILIZATION.md#length-and-slope).
Neither step requires a regular terminal cap. For the second use
the analytic slope factor from the local inverse at the terminal
section, allowing all singular caps near \(D_*\).
The first equation has a unique large solution for small negative
\(\Phi\) by its length derivative. The actual wing is the resulting
one by uniqueness of the initial value problem.
From (2)–(3), \(\epsilon\partial_\epsilon S=o(1)\), so
\(\epsilon\partial_\epsilon\log\kappa=-1+o(1)\), since in (3)
the normalization here gives \(\kappa_{\rm out}=\epsilon\kappa\).
This excludes (1) at large positive slopes even near \(A\).

## 2. The lower pole and short upper wings

Henceforth \(a=r/2\) remains bounded. At the lower pole, put
\(\mu^2=1-3G(H)>0\). The limiting homogeneous solution has
\(q=\cos(\mu s)+(a/\mu)\sin(\mu s)\) to its first positive zero
and \(\kappa=2\sqrt{a^2+\mu^2}\). The cap map is analytic there,
so \(\kappa_r=0\) along an approaching sequence requires \(a\to0\).

Linearize with respect to \(h-h_H,y\) on the maximum sphere.
The initial first variations of \(U,p\) vanish, as does \(p\)'s
variation along the wing. The first variation \(\eta\) of \(h\)
satisfies
\[
             (q\eta_s)_s+\lambda_- q\eta=0,\qquad
                         \lambda_-=6-8G(H)>0 .
\]
The linearization of \(\tau\) in these two starting variables is
a nonzero covector, whose kernel is the line of solutions regular
at the zero of \(q\). Indeed the limit of \(q\eta_s\) there is
\(-\kappa\,\delta\tau/\sqrt3\) by the cap asymptotics, with no
moving-end correction on the constant background. The regular
line is one-dimensional by the regular germ equation or the
Wronskian, and an independent solution has a nonzero log coefficient
by reduction of order. In centered time, \(q\) is proportional
to \(\cos(\mu t)\), the terminal zero is at \(t=\pi/(2\mu)\),
and the initial point is \(t_0=-\arctan(a/\mu)/\mu\).
For any nonzero regular solution \(\eta(t)\) the determinant
of its data vector \((\eta,\eta_t)\) and its time derivative at
zero equals \(-\lambda_-\eta(0)^2-\eta_t(0)^2<0\).
Since \(dt_0/da\ne0\), the kernel line moves with nonzero speed
at \(a=0\). Thus the linearizations of \(\tau,\tau_r\) are
independent there. They cannot vanish simultaneously nearby off
the homogeneous locus, proving exclusion at the lower pole.

At the upper pole, if \(a\) approaches a value strictly below
\(-\gamma\), the limiting
\(q=\cosh(\gamma s)+(a/\gamma)\sinh(\gamma s)\) has a finite
simple end and \(\kappa=2\sqrt{a^2-\gamma^2}\). Again the derivative
of the slope excludes (1). Two long-wing cases remain.

## 3. A strict phase derivative for \(a>-\gamma\)

Suppose \(d\to0\) as in section 1, with \(a\) in a compact
subinterval of \((-\gamma,\infty)\). Write
\[
 Q_0(s)=\cosh(\gamma s)+(a/\gamma)\sinh(\gamma s),\qquad
 c_+=(1+a/\gamma)/2 .
\]
Here \(Q_0\) denotes the reference **\(q\)** in proper time.
Put \(\eta(0)=H,\ \eta_s(0)=Y\) and solve
\[
             (Q_0\eta_s)_s+\lambda Q_0\eta=0 .
\]
This is the first variation of \(h\) in \(d\), again because
\(U,p\) have zero first variation. Define
\[
 I=3\int_0^\infty \eta_s^2/Q_0\,ds,\qquad
       \sqrt{Q_0}\eta=R\cos(\omega s+\varphi)+o(1).
\]
Both \(I,R\) are strictly positive. Indeed
\(z=\sqrt{Q_0}\eta\) satisfies
\[
 z_{ss}+\left(\omega^2+\frac{b}{4Q_0^2}\right)z=0,\qquad
                   b=a^2-\gamma^2,\quad \lambda=\omega^2+\gamma^2/4.
\]
Conjugation by the free oscillator gives an integrable perturbation,
also with its first \(a\)-derivatives. Hence the asymptotic formula
holds with first derivatives in \(s,a\), with an invertible limiting
linear map of the data and a local lift of the phase.

### The finite exit and the limiting phase

Let \(T\) denote the proper time to the terminal section \(p=-p_0\).
The analogues of (3) here are
\[
 d^2 I c_+ e^{\gamma T}=C_1(1+o(1)),\qquad
 \kappa=C_2 c_+ e^{\gamma T}(1+o(1)),\qquad
                 C_1,C_2>0 .                                 \tag{4}
\]
The constants do not depend on \(a,H,Y\). The phase condition
for \(\tau=0\) is locally
\[
            \omega T+\varphi+\mathrm{constant}+o(1)\in\pi\mathbb Z .
                                                                  \tag{5}
\]
All errors in (4)–(5) tend to zero with first \(a\)-derivatives
at fixed \(d,H,Y\). At a root, \(\tau_r=0\) implies zero derivative
of the exact phase on the left of (5).

Here are details justifying these applications of the wing estimates.
Use a fixed sufficiently late incoming time \(s_0\), then (3)
with \(S=T-s_0\). By the quadratic integral for \(p/q\),
\[
     \Phi=-d^2 Q_0(s_0)I+O(d^3).
\]
The trajectory before \(s_0\) contributes the integral from \(0\)
to \(s_0\). The stable graph solution starting there contributes
the remaining integral since its linearized \(p,U\) vanish and
its linearized \(h\) is the same oscillator. This expansion also
follows by differentiating the exponentially convergent graph
integral. On the limiting incoming homogeneous trajectory the
difference from the graph grows to first order at rate \(r/2\),
by the equation for \(p\). Thus
\[
 \int_{s_0}^{\infty} (Q_0'/Q_0-\gamma)\,ds
             =\log(c_+ e^{\gamma s_0}/Q_0(s_0))
\]
is the incoming part of the exponent correcting **both** the
growth of the difference and the scale. The remaining factors
are fixed end factors. This proves (4) by (3), including the
derivatives since the implicit length derivative after taking
logs tends to \(\gamma\).

For (5) use [the rotating transfer](FIXED_K_TAIL.md#the-two-finite-ends-and-the-rotating-transfer)
on \(\Gamma/d\). The incoming free vector is a fixed invertible
linear image, intertwining the two free oscillator flows, of
the asymptotic data of \(\eta\) at infinity. Indeed the linear
map from \((\eta,\eta_s)\) to \(\delta\Gamma\) at \(p=0\)
has a nonsingular limit at \(r=2\gamma\) by
[the energy coordinates](FIXED_K_TAIL.md#one-long-side-or-two).
Thus after removing \(e^{-\gamma s/2}\), this vector has phase
\(\omega s+\varphi\) in fixed clockwise rotation coordinates,
up to a constant angle, and positive amplitude proportional to
\(R/\sqrt{c_+}\). The end transfer is a fixed invertible matrix.
The regular terminal set at fixed \(r(T)\) is an analytic curve
through \(\Gamma=0\) with nonzero tangent, and \(\tau\) is a
defining function with nonzero \(\Gamma\)-gradient there by
[the end surface](FIXED_K_TAIL.md#the-end-surface)
and the cap inverse. Applying the inverse end matrix, its angle
is constant modulo \(\pi\) up to a smooth error vanishing with
\(|\Gamma(T)|+|r(T)-r_e(0)|\), on each of the two radial branches.
This yields (5), with \(C^1\) errors by
[the divided transfer estimates](TAIL_STABILIZATION.md#length-and-slope).
In particular on the small nonzero terminal vectors the angle
condition and \(\tau\) are local defining functions differing by
a nonzero factor. This proves the derivative assertion.

### The sign

From (4), at a point with \(\kappa_r=0\) we have
\(\gamma T_a=-(\log c_+)_a+o(1)\).
We claim
\[
 \boxed{\displaystyle
   \partial_a(\varphi-k\log c_+)
       =-\frac{E(0)-2aI/3}{\gamma^2\omega R^2}<0,\qquad
             E=\eta_s^2+\lambda\eta^2 .}                       \tag{6}
\]
This excludes \(\tau=\tau_r=0\) there by (5) and compactness.

First,
\[
 E'=-2Q_0'\eta_s^2/Q_0,\qquad
       (Q_0'E+\gamma^2 Q_0\eta\eta_s)'=-2b\,\eta_s^2/Q_0 .
\]
The first gives \(E(0)>2a I/3\) since \(Q_0'>a\) for positive
time. The second gives
\[
           \gamma\omega^2 R^2=a E(0)+\gamma^2 H Y-2b I/3 .    \tag{7}
\]
For \(b\ne0\) the coefficient \(b/Q_0^2\) is a translate
of a fixed potential. In fact \(Q_0'/Q_0\) solves the autonomous
Riccati equation with initial value \(a\), derivative \(-b\),
and \(b/Q_0^2=(Q_0'/Q_0)^2-\gamma^2\). Use translated time
\(t=s+t_0\) and vary \(t_0\), so \(da/dt_0=-b\).
At the moving initial time the data for \(z\) are \(H,Y+aH/2\).
Writing a dot for differentiation by \(t_0\) at fixed \(t\),
the data of \(\dot z\) evaluated there are
\[
                -Y-aH/2,\qquad (\omega^2-b/4)H .
\]
Thus the constant Wronskian \(z\dot z_t-z_t\dot z\) is
\(E(0)+a H Y\). Evaluating it at infinity with the phase
\(\omega t+\varphi-\omega t_0\) gives
\[
       E(0)+a H Y=\omega R^2(\omega+b\,\varphi_a).
\]
Using (7) and \((\log c_+)_a=1/(a+\gamma)\) proves (6).
The identity extends to \(a=\gamma\) by continuity.

## 4. A long approach to the maximum

The last possible noncompact sequence of (1) has
\(a\to-\gamma,\ \mathcal M\to U_+\).
Reverse the wing, so it now starts at a regular axis and reaches
the maximum with \(r\to2\gamma\). We give the relevant estimate
for a mixed boundary problem ending at this maximum.

### A terminal cut \(p(S)=0\)

Use the coordinates \(r,p,\Gamma\) as in (3) near \(E_+\), or
along the reference \(r_c(s)=2\gamma\tanh(\gamma s)\) from
\(r=0\). Prescribe \(r_i,\Gamma_i\) at the initial cut and
\(p(S)=0\) after a large length \(S\). In the first case \(r_i\)
is near \(2\gamma\), in the second \(r_i=0\). Write
\[
 d_0=|\Gamma_i|,\qquad
 P_0=P_0(r_i,\Gamma_i,S)=p(0),\qquad U_0^*=U(S)
\]
for this boundary problem. Use \(P_s\) also for the stable graph
extended to \(r_i=0\) by the infinite central problem.
Uniformly for sufficiently small data,
\[
 \begin{aligned}
 P_s-P_0&\asymp d_0^2 e^{-2\gamma S},\\
 |U_0^*-U_+|&\lesssim d_0^2 e^{-\gamma S}.                     \tag{8}
 \end{aligned}
\]
The upper bounds persist for derivatives in \(r_i\) (near \(E_+\))
and for variations of \(\Gamma_i\) of size \(O(d_0)\). For a
variation of \(\Gamma_i\) of size one they hold with one power
of \(d_0\) removed. On the same orbit the **initial value** problem
at fixed length, varying \(p_i\) only, has
\[
                       \partial_{p_i} U(S)\asymp e^{\gamma S}
                           \quad\text{with positive sign}.     \tag{9}
\]

For (8) use [the weighted contraction](FIXED_K_TAIL.md#the-central-boundary-problem)
with zero terminal condition. It gives
\[
 |\Gamma(s)|\lesssim d_0e^{-\gamma s/2},\qquad
 |p(s)|\lesssim d_0^2e^{-\gamma s},
\]
and \(r\) differs from the corresponding homogeneous reference
by \(O(d_0 e^{-\gamma s/2})\). The homogeneous references near
\(2\gamma\) start at \(r_i\). The reverse inequality for
\(|\Gamma(S)|\) follows from the bounded inverse after removing
the free rotation and exponential, since \(M-M_+\) in the mode
system is integrable uniformly. With \(p(S)=0\), the energy
expresses \(U(S)-U_+=O(|\Gamma(S)|^2)\), giving the second bound.

On the stable graph \(P_s(r,\Gamma)\asymp|\Gamma|^2\) near
\(E_+\) by the positive definite quadratic integral for \(p/q\).
Indeed its first variation in the oscillator direction is zero,
and at second order it integrates the square of the linear
variation of \(y\), which cannot vanish identically on any
time interval for a nonzero \(\Gamma\).
The signed difference from the graph grows by \(e^{\gamma S}\)
times a bounded positive factor, as in (3), so the terminal
difference \(-P_s(r(S),\Gamma(S))\) proves the first line of (8).
For the central reference this argument applies after any fixed
sufficiently long initial piece. Over the fixed piece the stable
graph extends by the implicit theorem since at the homogeneous
solution \(p\) variations propagate by \(q(s)/q(0)>0\), and
\(P_s\) has zero differential in \(r,\Gamma\) there.
The bounded-factor estimates also hold on small complex
neighborhoods by the same integral bounds. Cauchy estimates
give the indicated derivatives, taking radius proportional to
\(d_0\) in \(\Gamma_i\).

For (9), the linearized system near \(E_+\) has constant limiting
propagator bounded by \(C e^{\gamma s}\) in forward time. Its
perturbation has small \(L^1\) norm by the estimates for \(p,\Gamma,r\),
choosing the initial neighborhood small. Variation of constants
bounds the normalized propagator difference by a constant times
this norm. The linearized \(p\) at the constant reference grows
exactly by \(e^{\gamma s}\), and \(\partial_p U=1/\gamma\)
there by energy, with the other two partial derivatives of \(U\)
zero. This proves (9) near \(E_+\). For the central reference
first use a fixed long initial piece. The \(p\) derivative there
is \(\cosh(\gamma s)\) at zero amplitude, and the full variation
is \(O(e^{\gamma s})\) by the integrable perturbation estimate.
Choose the fixed piece long enough that the remaining perturbation
is small relative to this nonzero normalized \(p\) derivative,
then use continuity on the fixed piece.

Consequently at any critical point of \(\mathcal M\), with
the indicated passage to its maximum, each regular shooting
variation \(\delta\) satisfies
\[
       |\delta(p_i-P_s)|\lesssim
        (d_0^2|\delta r_i|+d_0|\delta\Gamma_i|)e^{-2\gamma S}.
                                                                  \tag{10}
\]
In fact at fixed \(S\) the variation of the terminal \(U\) equals
\(\delta U_0^*+\partial_{p_i}U(S)\,\delta(p_i-P_0)\)
by the chain rule. It must be zero by the envelope formula for
the maximum. Now use (8) and (9). This argument does not
differentiate the maximizing time.


### Application to a limiting regular axis

The initial regular parameters have a subsequential limit on the
stable sphere by boundedness, continuity and the strict upper
bound for \(\mathcal M\) inside \(\mathcal U\). If this limit
is different from \(D_*\), its trajectory tends to \(E_+\).
Take a fixed late incoming cut near \(E_+\). If the limit is
\(D_*\), the limiting \(r\) instead tends to \(-2\gamma\).
In that case take the upwards crossing \(r=0\) on the approaching
trajectories as the initial cut for (8)–(10).

We check the passages asserted in these choices. The maximizing
times measured from the regular axis tend to infinity. Indeed
the terminal state tends to \(E_+\), which cannot be reached in
finite time from a regular cap. On any segment from a fixed
sufficiently late point on the limiting trajectory to the maximum
of a nearby shot, \(p\ge0\) and the variation of \(U\) can be
made arbitrarily small by taking that point late. The state is
uniformly near the homogeneous segment
\[
            U=U_+,\quad h=h_A,\quad p=y=0,\quad
                               -2\gamma\le r\le 2\gamma .
\]
Here one first bounds \(r\). If \(r<-3\) then \(p\ge0\) and
energy give \(D\le0\), so \(r_s\le2-r^2/2<0\) and \(r\)
could not return to its terminal value. Up to a possible first
crossing of \(3\), energy and \(|r|\le3\) bound the state in
a compact set. In the limit of successively later starting
points followed by sufficiently close shots, \(p\) therefore
tends uniformly to zero by its bounded derivative and vanishing
integral. Then \(D+3y^2\to0\) with \(U\to U_+\) gives
\(h\to h_A,\ y\to0\) by strict convexity. Hence
\(r_s=2\gamma^2-r^2/2+o(1)\), which excludes the crossing of
\(3\) and confines \(r\) to the indicated segment up to a
vanishing error, by the initial and terminal values.
This argument gives the claimed closeness on all such sufficiently
late segments by contradiction.

For the limit different from \(D_*\), \(r\) stays near \(2\gamma\)
on that segment by the scalar equation. For \(D_*\), there is
a unique upward crossing of zero on it. Its distance to either
end of the long passage tends to infinity. From the axis this
follows by convergence on every fixed segment of the limiting
trajectory after the chosen late point. From the maximum it follows
because every fixed interval backwards there tends to \(E_+\).
Around the crossing the limiting solution is the central hyperbolic
tangent. On the forward side it remains uniformly close to that
reference by the scalar equation, using compact convergence first
and then stability near \(2\gamma\). The corresponding statement
holds backwards with reversed orientation. This verifies the
small-neighborhood requirements for (8)–(10), with \(S\to\infty\)
in both cases.

When the limit is different from \(D_*\), apply (10) in the two
regular shooting variables to the fixed late cut. Then
\[
  |\nabla\Phi|\lesssim d_0 e^{-2\gamma S},\qquad
                  |\Phi|\asymp d_0^2 e^{-2\gamma S}.
\]
At a nonconstant limiting shot \(d_0\) stays bounded away from
zero, since an affine bounded half-line in this orientation
must be constant. This contradicts
[the analytic gradient estimate](TAIL_STABILIZATION.md#4-regularity-and-stabilization)
on the nonzero levels of the fixed analytic \(\Phi\).
At the constant limit \(A\), \(\nabla\Phi\ne0\) by the initial
\(U\) variation on the homogeneous solution, again a contradiction.

### Application at \(D_*\)

Now let \(r_i=0,\ \Gamma_i=d_0 e_\theta\) in the orientation
towards the maximum, \(e_\theta=(\cos\theta,-\sin\theta)\).
Here \(d_0\to0\) and \(d_0>0\). Otherwise the mode would vanish
at the maximum, which with \(p=0\) forces homogeneity near
\(E_+\) by the energy coordinates.

In the reversed orientation from the crossing let \(T\) be the
length to the terminal section \(p=-p_0\) near the regular cap
\(D_*\). The entire wing from the crossing to that section
uses [the central boundary problem](FIXED_K_TAIL.md#the-central-boundary-problem).
Indeed the limiting profile from the cap is the specified affine
end and crosses the section transversely. The preceding segment
bounds give the required closeness by taking \(p_0\) sufficiently
small, using also finite convergence on the cap side.
By the [wing expansions](FIXED_K_TAIL.md#3-the-three-asymptotic-matching-quantities)
and [the terminal phase equation](FIXED_K_TAIL.md#4-phase-and-scale-at-the-outer-axis),
\[
 \begin{aligned}
 p_i-P_s(0,\Gamma_i)
       &= A_0 e^{-\gamma T}
          -d_0^2[I_c(-\theta)+I_c(\theta)]
                  +o(e^{-\gamma T}+d_0^2),\\
       \omega T+\psi(-\theta)+o(1)&\in\pi\mathbb Z,
                      \qquad \psi'>0 .
 \end{aligned}
\]
Here \(I_c\) denotes the positive central quadratic form, \(A_0>0\).
The sign reversal of \(p_i\) is included, and the term from
\(P_s\) uses its infinite-wing quadratic coefficient. The errors
have the corresponding bounds under \(\partial_{\log d_0}\)
and \(\partial_\theta\) by those estimates. By (8),
\(e^{-\gamma T}\asymp d_0^2\). Holding \(T\) fixed, vary
\(\log d_0\) at unit speed and enforce the regular phase equation,
which requires \(\delta\theta=o(1)\). This yields a regular
shooting variation at the crossing since the reversed wing
reaches a regular cap and its parameters are analytic at each
finite passage. In (10) the right side is \(O(d_0^2e^{-2\gamma S})\).
But the left side is
\[
             2d_0^2[I_c(-\theta)+I_c(\theta)]+o(d_0^2),
\]
a contradiction. This excludes the final possible sequence.

## 5. Compact tests and high levels

The conditions (1) are analytic on the starting section by finite
flow and the simple-cap inverse. Sections 1–4 exclude all escapes
from compact subsets of this section for their common zero set.
Cover it by finitely many closed coordinate boxes in analytic
domains. In each such box the common zeros are definable by
restricted analytic functions and admit a finite \(C^1\) cell
decomposition, as in
[the topology argument](BRANCH_TOPOLOGY.md) using
[analytic definability](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf#page=2)
and [cell decomposition](https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf#page=6).
Along each cell the initial regular cap varies differentiably,
so the value of \(U=\mathcal M\) at the maximum has zero
differential along that cell by (1) and
[the critical point test](ADS_MAXIMUM.md#2-rank-at-the-maximum-cut).
Thus the values form a finite set, allowing positive-dimensional
critical sets.

At regular values in \((U_-,U_+)\) the closed sublevel is a
compact planar domain with \(C^1\) boundary. All sufficiently low
sublevels are connected and have trivial first homology.
Indeed any two sufficiently low sublevels deform to the smaller
one by descending along a smooth vector field strictly decreasing
\(\mathcal M\) on the intervening compact strip. One may stop
the flow at first arrival, with continuous arrival time by the
strict derivative. The smaller sublevel can be chosen inside
a ball about \(H\) in the interior of the larger one by properness
and the unique minimum. Thus the larger is contractible and
has one boundary circle. Every sufficiently high sublevel is a
deformation retract of the whole domain by the same construction
on the open upper strip, using a locally finite cover. Each
starting point descends through a compact strip of regular values.
Hence [the sphere formula](ADS_SPHERE.md#6-planar-topology-including-nongeneric-sections)
gives the asserted high-level count.

For the signs, the affine curve in \(\mathcal U\) is the open
segment between \(A\) and \(D_*\) of the sphere proof. On any
nonconstant regular affine profile \(G^2P=G^3+cG\) for a constant
\(c\) by the log equation, and \(3G^2+c>0\) by positivity of
\(G,P\). Thus the maximum is at one endpoint. Near \(A\) on
this segment it is the initial endpoint, since the initial
\(G_x\) is negative there, as follows for example by reversing
the \(D_*\) branch, whose initial \(G_x\) is positive.
Indeed reflection preserves the affine segment, fixes only
\(H\) on it by strict monotonicity of \(G\) off \(H\), and
therefore exchanges the two ends. At \(A\) the initial \(U\)
varies with nonzero derivative on the affine curve by
[the affine intersection](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber).
Consequently a sufficiently high level has just two transverse
affine crossings by reflection and compactness of the remaining
closed subsegment. The high sublevel meets the affine curve in
one segment. Its endpoints belong to the same boundary circle
since the initial \(G_{xx}\) changes sign at each transverse
crossing and there are just two. One may choose the descent
field tangent to the affine curve by those transverse crossings.
Cutting along the segment thus gives the same signed topology
as in [the sphere proof](ADS_SPHERE.md#6-planar-topology-including-nongeneric-sections),
which yields the individual counts.
