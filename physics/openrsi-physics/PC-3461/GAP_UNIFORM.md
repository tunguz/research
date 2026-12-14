# A uniform bound for angular-gap counts at either extreme

Keep the notation of [the regular-target count](GAP_EXTREMES.md),
including fixed \(K\in(0,32/729)\), \(N=n+1\), \(\varepsilon=e^{-Nd}\),
\(r=\log(k_R/k_L)\) and \(F_n=(1-K/K_0)/(N\varepsilon)\).
The axes are ordered.

**Theorem.** For each sufficiently large fixed \(H\) there is a
bound independent of all sufficiently large orders on the number
of stationary points of \(F_n\) in \(r\ge Nd-H\) on the entire
order fiber. There is also a bound there for the number of
profiles at **any** one prescribed value of \(F_n\), independent
of both the order and the target. The same holds in \(r\le -Nd+H\).
These bounds allow the resonances and any additional circles.
Eventual exact counts at regular targets are given separately
in the cited proof.

The idea is to take a product of derivatives over complex sheets
of the exact matching equation. Only convergence away from the
center of a local disk is needed for the derivative estimate.
We prove this convergence also for sheets that do not approach
any real arc.

## 1. The complex matching family

Fix a point \(A_*\) of the compact accessible set \(\mathcal Z\)
of [the cut construction](GAP_EXTREMES.md#1-the-accessible-limit-and-the-cut).
Use the centered coordinates
\[
       u=U_L-U_L(A_*),\qquad h=h_L-h_L(A_*),
       \qquad U=\log(G^2P),\qquad h_{\rm field}=-\tfrac12\log P .
\]
These are invertible linear changes of the log data followed by
translation. In a small fixed complex polydisk write the exact
equation as
\[
       g_n(u,h)=y_n,\qquad g_n=\Phi/c_n,\quad y_n=-\varepsilon,
       \qquad g_n\longrightarrow g=\Phi/c_\infty .                \tag{1}
\]
Here the convergence is holomorphic locally uniformly, with
\(c_n,c_\infty\) nonvanishing. Use the
[analytic passage and phase estimates](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
as in [the endpoint discriminant proof](ADS_ENDPOINTS.md#4-bounded-counts-in-the-two-extreme-regions).
In particular the proper length \(T=N\pi/\omega+O(1)\) of the
passage and the slope correction \(R_n\to R\) are holomorphic
with bounded corrections on common neighborhoods. Real
convergence and normal families give holomorphic convergence
after shrinking. All these statements are at fixed real \(K\).

Both normalized slopes and \(F_n\) are holomorphic on the
polydisk for each large \(n\). To see this, concatenate the
initial piece in unit left slope, the passage with its prescribed
initial \(q,r_f,\Gamma\), and the regular right piece, using
\[
 q=\sqrt Q,\quad x_t=q,\quad r_f=Q_x/q,\quad
 \Gamma=(q^2G_{xx}/G,q^3G'''/G)^{\mathsf T}.
\]
Here \(t\) denotes proper distance. The matching phase is solved
throughout the polydisk and the remaining initial velocity
matches exactly on (1). Off (1) use the sum of the same three
volume integrals and the same right scale. We compare fields
only on roots of (1). The terminal radius and
phase matching identities extend holomorphically by using the
divided mode, as in [the lifted angle test](TAIL_STABILIZATION.md#3-the-exact-tests-near-the-extreme).
Consequently on every complex root of (1) the pieces solve the
same equations with matching fields and regular axes.

In detail, parametrize the middle by \(t=zT,\ 0\le z\le1\)
from the initial cut. The weighted estimates give, with
\(T_0=N\pi/\omega,\ t_0=zT_0\),
\[
 \begin{aligned}
 |\Gamma|&\lesssim e^{-\gamma t_0/2},\\
 |r_f-2\gamma|+|G-m|+|(\log G)_t|
    &\lesssim E(t_0)=e^{-\gamma t_0/2}+e^{-\gamma(T_0-t_0)} .
 \end{aligned}                                                    \tag{2}
\]
Integration of \(q_t=r_f q/2\) gives \(q e^{-\gamma t_0}\)
bounded and bounded away from zero in unit left slope. The
terminal unit-slope piece is multiplied in volume by a scale
of order \(\varepsilon^{-1}\). Thus the total volume length
\(\ell\) satisfies \(|\varepsilon\ell|\lesssim1\), and for real
inputs \(\varepsilon\ell\) is positive and bounded below.
By the uniform holomorphic bounds and Cauchy estimates, this
lower bound in modulus persists on a smaller polydisk. Divide
volume by \(\ell\). The normalized slopes are
\[
       \kappa=k_L=1/\ell,\qquad k_R=(\kappa/\varepsilon)e^{R_n}.
\]
They have bounded holomorphic extensions, as does
\(\kappa/\varepsilon\). We can keep \(k_R\) as close to
\(\gamma^2\) as desired by shrinking and taking large orders.
Indeed \(A_*\) is approached by exact real data for all large
orders by the cut argument, \(k_R\to\gamma^2\) there by
[the coefficient proof](GAP_COEFFICIENT.md#1-the-quadratic-term),
and the first derivatives of \(k_R\) are bounded. In particular
the slope polynomial \(K_0\) stays away from zero. This gives
the asserted holomorphy of \(F_n\). No uniform bound on \(F_n\)
off (1) is needed.

## 2. Convergence on complex roots

We claim, uniformly on the roots of (1) in a smaller polydisk,
\[
        F_n(A)=F(A)+o(1),\qquad
        F=\frac{15\pi\gamma^2}{2\omega}\,I e^{-R},                \tag{3}
\]
using the holomorphic extension of \(I\) in
[the analytic observable](GAP_EXTREMES.md#2-the-analytic-observable-and-exceptional-values).
We detail the estimates allowing complex data in the
[real coefficient calculation](GAP_COEFFICIENT.md).
In identities, all squares and dot products are bilinear.
Absolute values in estimates denote moduli or Hermitian norms.

### The angular comparison on contours

Use the normalized \(x\) contour from 0 to 1. Put
\(y=\varepsilon+\int_0^x|dx|\) along it. On each end piece use
a fixed fraction of its volume distance to the axis. By (2)
and the scale estimates, \(y\asymp\varepsilon\) on the left,
\(y\asymp|q|\asymp\varepsilon e^{\gamma t_0}\) in the middle
and \(y\asymp1\) on the right. In particular the total length
of the contour is bounded. Its points stay close to the real
unit interval by shrinking the polydisk. Indeed the holomorphic
density on each piece divided by its real scale has bounded
derivatives by Cauchy's estimates, using scale \(\varepsilon\)
on the left, \(T_0\varepsilon e^{\gamma t_0}\) in \(z\) and
one on the right. Their integrals are bounded. Likewise \(G,P\)
stay in a small neighborhood of a common compact positive
interval, by the analytic finite pieces and the middle estimates.
This holds for the affine reference too by the slope bounds
in §1 and its formula. We use the corresponding branches of
logarithms and powers.

Write \(\Delta\) for the difference at equal \(x\) from the
affine reference. Then
\[
 |\Delta G|+|\Delta P|+y|\Delta G_x|+y|\Delta P_x|
       +y^2|G_{xx}|+y^3|G_{xxx}|
                         \lesssim\sqrt{\varepsilon/y}.           \tag{4}
\]
Indeed the two highest derivatives of \(G\) follow from (2)
and the two regular pieces. On the right the mode is
\(O(\sqrt\varepsilon)\) by the regular terminal inverse, and
the zero-mode germ is affine. Integrate twice from the right
tangent using \(|x_2-x_1|\le y_2-y_1\) in contour order. The
two affine moments still match by \(Q_{xx}=6G-2\) and the
boundary data, and the projection coefficients of the tangent
remainder are \(O(\sqrt\varepsilon)\). Integrate from the left
to get
\[
     |\Delta Q_x|+|\Delta Q|/y\lesssim\sqrt{\varepsilon y}.
\]
The formula \(P=2G(1-G)+Q_xG_x+QG_{xx}-QG_x^2/G\) and its
derivative give the remaining terms of (4) exactly as on the
real interval.

Let \(H_1=\log(G/G_0)\). From (4) and
\(U_{xx}=-U_x^2/4-3(h_{\rm field})_x^2\), integration from
the right gives
\[
 |\Delta U|\lesssim\sqrt\varepsilon+\varepsilon/y,\qquad
 \int\left(|H_1|^3+|H_1\Delta U|+|\Delta U|^2\right)|dx|
                  =O(\varepsilon).
\]
For the density comparison use \(v=\int_0^x L,\ L=P/G,\ f=6G/L\)
and \(j=K/P^3\). Integration gives
\(|v-v_0(x)|+|K-K_0|=O(\sqrt\varepsilon)\), using
\(\int K/(GP^2)\,dx=2-4\int G\,dx\).
For the affine comparison the map \(x\mapsto v_0(x)\) has a
holomorphic inverse on a tube about the real limiting interval.
Indeed at the limiting slopes its derivative is positive on
\([0,1]\), so local inverses fit together along that interval
and persist on a common smaller tube for nearby slopes. The
actual \(v\) path stays there by the estimate just proved and
the closeness of the \(x\) path to \([0,1]\). Thus at equal \(v\) the
relative differences of \(f,j\) are respectively
\[
            4H_1+O(\sqrt\varepsilon+\varepsilon/y),\qquad
            6H_1+O(\sqrt\varepsilon+\varepsilon/y).
\]
The actual and reference \(v\) endpoints agree, and all six
[fixed integrals](ADS_ANGULAR.md#1-the-six-fixed-integrals)
hold along the contour. Their proof integrates polynomial
differential identities with prescribed endpoint values.
The holomorphic reference integrals may be taken on the actual
\(v\) path by path independence on a simply connected narrow
tube, including successive primitives. Hence the
[bilinear cancellation](ANGULAR_GAP.md#1-two-comparisons-for-the-angular-gap)
is unchanged. The integrated linear term in the Taylor comparison
of \(\int(f^3j/216)^{1/6}dv\) is \(O(\varepsilon)\), since the
two differences have integrated absolute bounds \(O(\sqrt\varepsilon)\).
The quadratic coefficient at relative differences \(4H_1,6H_1\)
is \(-5H_1^2/2\). The errors in the quadratic and higher terms
integrate to \(O(\varepsilon)\) by (4) and the preceding bounds,
using \(|dv|\lesssim|dx|\) and
\(L(x)/L_0(x_0(v))=1+O(\sqrt{\varepsilon/y})\) with \(x_0=v_0^{-1}\).
These Taylor bounds are uniform on a small complex thickening
of the positive density rectangle. Taking the sixth power gives
\[
       \delta=15\int (\Delta G/G_0)^2 dx+O(\varepsilon).
\]
In particular \(\delta=O(N\varepsilon)\). Since
\(K_0=K_{\rm hom}((1+k_R)/3)+O(\varepsilon)\), the simple upper
root and §1 give \(k_R=\gamma^2+O(N\varepsilon)\).
Now \(|G_0-m|\lesssim y+N\varepsilon\), so \(G_0\) in the
denominator can be replaced by \(m\) at cost \(O(\varepsilon)\).

### Rotation on the passage

Use \(C,D,M\) from [the local coefficient calculation](GAP_COEFFICIENT.md#2-local-evaluation-of-the-coefficient)
and put \(B=\sqrt{q/\kappa}\,\Gamma\),
\(Y=\sqrt{q/\kappa}\,(b,b_t)^{\mathsf T}\), \(b=\Delta G/m\).
Both are bounded by (2), (4). The same differential identities give
\[
 \begin{aligned}
 B_t&=(M+\gamma\,{\rm Id}/2)B+O(E),\\
 Y_t&=\begin{pmatrix}\gamma/2&1\\0&3\gamma/2\end{pmatrix}Y
                                   +\binom{0}{B_1}+O(E).
 \end{aligned}
\]
The vector with entries \(DB,DMB\) satisfies the second equation
with the same error bound. Backward integration therefore gives
\(\int |Y_1-DB|\,|dt|=O(1)\). Free rotations have bounded norms
on all subsegments since \(\operatorname{Im}T\) is bounded.
Replacing \(CB\) by the free rotation of its midpoint value costs
\(O(1)\) in \(L^1(|dt|)\), since the integrals of \(E\) weighted
by distance to the nearer end are bounded. Integrating the squared
first coordinate of this rotation gives, with
\(I_n=(CB)^{\mathsf T}(CB)\) at \(t=T/2\),
\[
        \int b^2 dx=\kappa T I_n/2+O(\varepsilon).
\]
Here the middle uses \(b^2dx=\kappa Y_1^2dt\) and the two end
pieces contribute \(O(\varepsilon)\) by (4).

Finally \(I_n\to I\) locally uniformly. Indeed at fixed
\(t_0=S\), the passage converges to the stable half-line with
the prescribed initial \(r_f,\Gamma\) and unit-left scale
\(q/\kappa\). This follows from the real convergence of the
mixed boundary problem and normal families on the same complex
boxes, where \(t=ST/T_0\to S\). The change of
\((CB)^{\mathsf T}(CB)\) from there to the midpoint is
\(O(e^{-\gamma S/2}+e^{-\gamma T_0/2})\) by skew symmetry
and (2). Let \(S\to\infty\) to obtain the asserted convergence.
Together with \(\kappa/\varepsilon=k_R e^{-R_n}\) this proves (3).

## 3. The derivative on every complex branch

Use the stable half-line from the initial cut. The limiting
divided rotating vector is nonzero and its bilinear square
in the \(C\) coordinates is nonzero on a small polydisk,
by the real nonzero value at the center and continuity. Its
undivided version is multiplied by the unit left \(G_{xx}(0)\).
Thus away from vanishing of that scalar the oscillator has
local complex amplitude and phase \(\rho,\varphi\), with
\(I=q_\infty\rho^2\). We measure both time and phase from
the same initial cut throughout, so \(q_\infty=\lim q e^{-\gamma t}\)
in unit left slope. On \(\Phi=0\) a vanishing mode forces
an affine \(G\) along the full complex half-line. Since
\(q(t)\sim q_\infty e^{\gamma t}\) with \(q_\infty\ne0\), its
volume coordinate tends to infinity in modulus. Boundedness
then forces \(G=m\) and the constant upper input. This one
point can be excluded by using \(0<|u|\ll1\) if it is the center,
or by shrinking otherwise.

On any holomorphic graph of \(\Phi=0\) over such \(u\) one has
\[
                 \frac{dF}{du}=-\frac{5\pi\gamma^3}{2\omega^3}
                                      e^{-R}\ne0.                \tag{5}
\]
This follows from the [half-line variation](ADS_VARIATION.md#a-half-line-formula).
We explain why it applies even to branches without real arcs.
The relation \(R=\log q_\infty-\gamma\varphi/\omega+\mathrm{const}\)
uses only the angle of the limiting divided rotating vector
and the initial scale in [the length and slope formula](TAIL_STABILIZATION.md#length-and-slope).
Those quantities are computed on the stable graph for **all**
nearby cut inputs, replacing the remaining velocity by its
stable value. In particular the formula with the divided phase
holds locally on the full real neighborhood by the rotation
conjugacy there, and extends holomorphically. Removing the
division changes the phase only by a locally constant multiple
of \(\pi\).

For the flux identity itself take a variation along the complex
graph. The pointwise identity is differential algebra and holds
with complex coefficients on the joined stable shot. At infinity
the leading mode of \(h_{\rm field}\) is
\(H_2=\rho e^{-\gamma t/2}\cos(\omega t+\varphi)\) about its
equilibrium. The same exponentially converging stable transfer
gives errors \(O(e^{-\gamma t})\) with first derivatives on
smaller graph charts by Cauchy estimates. In particular the
calculation of the limiting flux uses
\[
 (H_2)_t\,d(H_2)_t-(H_2)_{tt}\,dH_2
    =\omega^2\rho^2e^{-\gamma t}
                        (d\log\rho+\gamma\,d\varphi/(2\omega)).
\]
No conjugation occurs. Equating that flux to \(-dU_L\) gives
\(du=-(3\omega^2/\gamma)(dI-I\,dR)\), proving (5) by (3).

## 4. Bounding stationary points by a product on a disk

The restriction \(\Phi(0,h)\) has finite order \(l\ge1\) at
zero by [absence of horizontal intervals](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines).
As in [the endpoint discriminant argument](ADS_ENDPOINTS.md#4-bounded-counts-in-the-two-extreme-regions),
prepare \(g_n-y\), \(g-y\) in \(h\) with monic degree \(l\)
polynomials on common small disks in \(u,y\). The coefficients
converge holomorphically by the contour formula for the power
sums of roots. At \(y=0\) all these polynomials coincide by
the common numerator \(\Phi\). Write \(\Delta_n(u,y),\Delta(u,y)\)
for their discriminants. On a sufficiently small punctured
\(u\) disk the common polynomial at \(y=0\) has distinct local
root graphs with fixed multiplicities \(l_i\), by taking its
square-free part over meromorphic germs. Put \(J=\sum_i(l_i-1)\).
Then
\[
 y_n^{-J}\Delta_n(u,y_n)\longrightarrow
                 \left.(y^{-J}\Delta(u,y))\right|_{y=0}
\]
holomorphically on a smaller disk, with limit nonzero on the
punctured disk. Indeed, at any punctured point the \(i\)-th
cluster splits with distinct leading coefficients at order
\(y^{1/l_i}\), by taking an \(l_i\)-th root of a local unit.
Its discriminant contribution has order \(l_i-1\). Divisibility
by \(y^J\) extends to \(u=0\) by the identity theorem and
convergence after division follows by Cauchy's formula in \(y\).

Write \(P_n(u,h)\) for the polynomial at \(y_n\). On the whole
disk form the holomorphic function
\[
 \mathcal N_n(u)= y_n^{-J}\!
        \prod_{P_n(u,h)=0}
         \left(F_{n,u} P_{n,h}-F_{n,h}P_{n,u}\right)(u,h) ,
                                                                    \tag{6}
\]
with multiplicities. Holomorphy follows for instance by taking
power sums of the evaluated factors by the same contour integral
and applying Newton's identities. For a fixed small circle about
zero there is a closed surrounding annulus in the punctured disk
where \(\Delta_n(u,y_n)\ne0\) for all sufficiently large \(n\).
There the product is
\[
 (-1)^{l(l-1)/2} y_n^{-J}\Delta_n(u,y_n)
       \prod_{i=1}^{l}\frac{d}{du}F_n(u,h_{n,i}(u))
\]
in local root graphs. On small simply connected charts in the
annulus the roots cluster uniformly at the limiting graphs,
since those distinct graphs stay separated. By (3) the composed
values converge locally uniformly to the respective limiting
values, so their derivatives converge by Cauchy's formula.
By (5) every limiting factor is nonzero, also for repeated
limiting graphs. Thus (6) converges uniformly on the circle to
a nonvanishing function there. The winding numbers are eventually
constant. The argument principle bounds the number of zeros
inside, independently of \(n\).

At real solutions the exact curve is regular for large \(n\)
by the [gradient estimate](TAIL_STABILIZATION.md#4-regularity-and-stabilization).
Hence a stationary point of \(F_n\) forces a vanishing factor
in (6), and each \(u\) gives at most \(l\) points. A finite
cover of \(\mathcal Z\) by these neighborhoods covers all the
extreme profiles for large orders by compactness. This proves
the stationary bound.

Finally the fixed-order fibers here are smooth compact circles
in finite union by [fixed-level stabilization](TAIL_STABILIZATION.md).
The ratio cut meets them in just two points by the interior
theorem. On each remaining arc Rolle's theorem bounds the count
at any level by one plus the stationary count. On a whole
circle it bounds the count by the stationary count, using
cyclic order. Constant arcs are already excluded by finiteness
of the latter. This gives the all-target bound. Reflection
proves both conclusions at the opposite extreme. These are
analytic proofs outside Lean.
