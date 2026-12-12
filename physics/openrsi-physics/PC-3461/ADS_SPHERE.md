# A compact sphere and the extra-circle problem

Fix \(0<K<32/729\) and keep the axes ordered. Throughout, use the
normalized equations with \(\Lambda=-1,\ c=1\). There is a description
of the high-order integers \(m_\pm(K)\) in
[the fixed-level theorem](TAIL_STABILIZATION.md) by one bounded open
set in a plane. This uses the **whole** stable manifold of the upper
state \(E_+\), allowing singular past ends. It gives an embedding and
a topological test, without deciding that the test always gives zero.

**Theorem.** In coordinates \((u,h_0,\tau)\in\mathbb R^2\times
(-\pi/6,\pi/6)\) specified below, the nonconstant stable trajectories
modulo translation in proper time form a real analytic embedded
sphere minus two points. The two missing points have regular
past data
\[
 \begin{array}{c|ccc}
    &G&P&\tau\\ \hline
 A&m&2m(1-m)&0\\
 D&1-2m&(1-m)^2&0 .
 \end{array}
\]
Here \(m\in(1/3,1/2)\) is the upper homogeneous root as in
[the tail analysis](FIXED_K_TAIL.md). Adding \(A,D\) gives a compact
embedded sphere \(\mathcal S\), analytic at \(A\) and \(C^{1,1}\)
at \(D\). Its section \(\tau=0\) is exactly the regular stable
half-lines together with \(D\).

Let \(\mathcal B\) be the bounded complementary region of the
sphere in \(\mathbb R^3\), and set
\[
 \mathcal U=\{(u,h_0):(u,h_0,0)\in\mathcal B\},\qquad
 g=e^{u/2+h_0},\quad P_L=e^{-2h_0},\quad
 \lambda=\frac{K}{2gP_L}-2(1-g)(P_L-g) .
\]
Define \(\mathcal U_+=\mathcal U\cap\{\lambda<0\}\) and
\(\mathcal U_-=\mathcal U\cap\{\lambda>0\}\).
Then
\[
 \boxed{\begin{aligned}
 m_++m_- &= b_0(\mathcal U)+b_1(\mathcal U)-1,\\
 m_\pm  &= b_0(\mathcal U_\pm)+b_1(\mathcal U_\pm)-1 .
 \end{aligned}} \tag{1}
\]
These are ordinary Betti numbers, for example over \(\mathbb Q\).
Both signed sets are nonempty. In particular the extra circles are
absent exactly when \(\mathcal U\) is connected and has no holes.
The formulas include singular sections of the sphere. They use
the **open** bounded side, which matters at a tangent contact.

The [algebra checks](verify_ads_sphere.py) address the local formulas
below. Sections 1–4 construct the sphere, and sections 5–6 relate
the planar section to the exact counts.

## 1. Every past end

Use \(s\) increasing towards \(E_+\). Put \(dx/ds=q=\sqrt Q,\ r=Q_x/q\),
\(U=2F+B,\ F=\log G,\ B=\log P,\ h=-B/2\), and
\[
   L=P/G,\quad J=K/(GP^2),\qquad D_{\rm pot}=6G+L+J-4 .
\]
Consider any trajectory of the energy equations tending to \(E_+\)
with \(G,P\) not both constant. The volume coordinate is determined
up to a positive affine transformation since \(q_s=rq/2\).
It goes to infinity in the future. As in
[the stable estimates](ADS_JACOBI.md#1-reduction-at-fixed-u),
\[
 U_{xx}=-U_x^2/4-3h_x^2,\qquad U_x>0 .
\]
Indeed \(U_x\to0\) in the future and equality at any finite time
would force constancy there and hence throughout. In particular
\(e^{U/4}\) is strictly increasing and concave. Its tangent at
any interior point bounds it from above, so the past endpoint
in volume coordinate is finite. Translate it to \(x=0\).

Write
\[
  R=Q_x,\qquad a_1=Q F_x,\qquad a_2=Q(F+B)_x .
\]
Here \(R\) is a volume derivative. Later we use \(R_{\rm off}\)
for the limiting slope offset. We have
\[
 \begin{aligned}
 R_x&=6G-2,\qquad (a_1)_x=2G-2+L,\qquad (a_2)_x=4G-2+J,\\
 R(a_1+a_2)-a_1^2+a_1a_2-a_2^2&=Q D_{\rm pot}.
 \end{aligned} \tag{2}
\]
Thus \(R+2x\) is increasing. If \(R\to-\infty\) at zero then
\(D_{\rm pot}<0\) near zero by \(a_1+a_2>0\), forcing bounded \(G\)
and contradicting the equation for \(R\). So \(R\) has a finite
limit and \(Q\) has a finite nonnegative limit. If \(Q(0)>0\),
completing the square in (2) gives
\[
 (a_1-R)^2-(a_1-R)(a_2-R)+(a_2-R)^2=R^2-QD_{\rm pot}.
 \tag{3}
\]
It bounds \(a_1,a_2,G,L,J\), and \(G^3L^2J=K>0\) bounds the
positive factors away from zero. Ordinary continuation contradicts
maximality of the past interval. Hence \(Q(0)=0,\ R(0)\ge0\).
Equations (2)–(3) give finite limits of \(a_1,a_2\) and integrability
of \(G,L,J\) near zero.

In fact \(R(0)>0\). Otherwise (3) gives \(a_1(0)=a_2(0)=0\).
Then \(G\le1\) everywhere. On any open component where \(G>1\)
the derivative \((a_1)_x\) is positive. Such a component ends at
a finite right endpoint since \(G\to m<1\). At its left endpoint
\(a_1\ge0\), including if that endpoint is zero. Thus \(G\) would
be increasing throughout that component, a contradiction.
It follows that \(-2\le Q_{xx}\le4\), so \(Q\le2x^2\) and
\(R^2\le8Q\). For the latter inequality use Taylor's upper bound
for \(Q\) at \(x-R/4\), a point in the closed domain since
\(R\le4x\). Hence \(s\to-\infty\) in the past and \(r\) is bounded.
Dividing (3) by \(Q\) now bounds all state coordinates in a compact
set, using the same positive product identity. This is a bounded
full-line trajectory, necessarily constant in \(G,P\) by
[the full-line classification](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile).
This contradiction proves the strict slope.

## 2. Singular cap coordinates

Normalize the past slope to one, rescaling \(Q\) by the square of
the scale of \(x\). Put \(a=a_1(0),\ b=a_2(0)-a_1(0)\).
Then
\[
 Q\sim x,\quad F=(a+o(1))\log x,\quad B=(b+o(1))\log x .
\]
The three logarithmic exponents of \(G,L,J\) are \(a,b-a,-a-2b\).
All are at least \(-1\) by integrability. Equation (2) shows
\(Q D_{\rm pot}\) has a limit, necessarily zero by the same
integrability and \(Q\sim x\). Thus
\[
                 (a-1)^2+(a-1)b+b^2=1. \tag{4}
\]
The ellipse gives \(a\ge1-2/\sqrt3>-1\).
The other inequalities on the exponents are also strict. Indeed
\(1+b-a\) and \(1-a-2b\) cannot both vanish by (4). If the first
vanishes, \(L\) dominates both \(G\) and \(J\) near zero in the
sense that \(G+J=o(L)\). But
\[
 M=Q(\log(QL))_x=R+a_2-2a_1,\qquad M_x=6G+J-2L
\]
would have \(M(0)=0,\ M_x<0\), forcing \(QL\) strictly decreasing
out of zero, impossible since \(QL\to0\). If the second vanishes,
use instead \(Q(\log(QJ))_x=R+a_1-2a_2\), with derivative
\(L-2J\), to obtain the same contradiction.

Consequently we have a unique angle \(|\tau|<\pi/6\) with
\[
 a=1-\cos\tau+\frac{\sin\tau}{\sqrt3},\qquad
 b=-\frac{2\sin\tau}{\sqrt3} .
\]
Indeed \(1+b-a=\cos\tau-\sqrt3\sin\tau\) and
\(1-a-2b=\cos\tau+\sqrt3\sin\tau\).
The strict gaps in the exponents give, for some \(\eta>0\),
\[
 \begin{aligned}
 R&=1+O(x^\eta),\quad Q=x(1+O(x^\eta)),\quad
 a_1=a+O(x^\eta),\quad a_2=a+b+O(x^\eta),\\
 U&=u+2(1-\cos\tau)\log x+O(x^\eta),\\
 h&=h_0+\frac{\sin\tau}{\sqrt3}\log x+O(x^\eta).
 \end{aligned} \tag{5}
\]
In fact the sources in (2) are \(O(x^{-1+\eta})\), giving the
first row by integration and hence the two constants \(u,h_0\).
The end is regular exactly when \(\tau=0\), as also follows from
the germ construction next.

### Existence, uniqueness and local coordinates

Conversely every triple \((u,h_0,\tau)\) in the indicated strip
determines a unique local solution with (5).
Write \(F=f+a\log x+F_1,\ B=B_0+b\log x+B_1\) with
\(f=u/2+h_0,\ B_0=-2h_0\). For small continuous trial corrections
\(F_1,B_1\) vanishing at zero, integrate the first row of (2)
from the given constants and set \(Q(x)=\int_0^x R\).
Map the corrections to
\[
 \int_0^x(a_1/Q-a/\xi)\,d\xi,\qquad
 \int_0^x((a_2-a_1)/Q-b/\xi)\,d\xi ,
\]
where the terms \(a_i,Q\) in the integrals are evaluated at \(\xi\).
On \(0\le x\le x_0\) the sup norms of the new corrections and
their Lipschitz constant on a fixed small ball are \(O(x_0^\eta)\).
Indeed each source and its differences are bounded by
\(C x^{-1+\eta}\) times respectively one and the distance between
the trial pairs, with \(Q/x\) uniformly close to one.
These estimates persist on small complex parameter neighborhoods
by choosing a smaller positive \(\eta\) and using the real
\(\log x\) in all powers. Thus the contraction gives analytic
parameter dependence at every positive \(x\) and the same
remainder estimates with parameter derivatives, shrinking the
neighborhoods as necessary. The energy in (2) is preserved,
since its two sides have equal derivatives by the other equations,
and the limits agree by (4). At \(\tau=0\) this is exactly the
regular analytic germ by uniqueness.

These parameters give analytic coordinates for orbits in the
energy shell near the cap. To check this, take a transverse cut
\(r=N\) large. It is unique near the cap since
\(r_s=6G-2-r^2/2<0\) there, by \(G=O(x^{-1+\eta})\)
and \(r\sim x^{-1/2}\). The cut is at
\(x=N^{-2}(1+O(N^{-2\eta}))\). This relative error has the
same parameter derivative bound by implicit differentiation,
using \(x r_x/r=-1/2+O(x^\eta)\).
On this cut the three observables \(U,h,h_s/r\) have expansions
\[
  u-4(1-\cos\tau)\log N,\qquad
  h_0-\frac{2\sin\tau}{\sqrt3}\log N,\qquad
  \frac{\sin\tau}{\sqrt3}
\]
up to \(O(N^{-2\eta})\) with first parameter derivatives.
The determinant tends to \(\cos\tau/\sqrt3>0\).
The energy shell on the cut is smooth of dimension three,
since with \(p=U_s,\ y=h_s\) the energy is
\(rp=p^2/4+3y^2+D_{\rm pot}\) and \(r-p/2\sim N\cos\tau\).
Analytic inverse coordinates and ordinary flow between transverse
cuts prove the claim. This construction applies near every
cap, including the regular ones.

### The flux at a singular cap

Let \(\mathcal F=q[2\,dp+6y\,dh-(r-p/2)dU]\) be the conserved
[variation form](ADS_VARIATION.md#pointwise-first-variation).
On the space of cap parameters with unit inward slope, (5) gives
\[
              \mathcal F
       =-\cos\tau\,du+\sin\tau\,d(2\sqrt3\,h_0+4\tau). \tag{6}
\]
For instance use the fixed-\(x\) form
\(U_x\,dQ+2Q\,dU_x-(R-Q U_x/2)dU+6Q h_x\,dh\).
The terms in \(\log x\) cancel by (4), and the errors tend to
zero even after multiplication by powers of \(\log x\).

On the punctured stable sphere the same form equals
\[
       \frac{6\omega^2}{\gamma}\,q_\infty\rho_*^2
                 (d\log\rho_*+\gamma d\varphi_*/(2\omega)), \tag{7}
\]
using the outgoing oscillator amplitude and phase of
[the stable calculation](ADS_VARIATION.md#a-half-line-formula).
Their combination in brackets is insensitive to the time origin.
The proof of that evaluation uses only the future stable tail.
For a variation of the scale of \(q\) the form scales as \(q\),
since it has no \(dq\) term. In (7) use \(q_\infty\) in the same
unit cap normalization as in (6).

## 3. The sphere of stable orbits

Use the analytic energy coordinates \((r,p,\Gamma)\) of
[the fixed-\(K\) calculation](FIXED_K_TAIL.md#one-long-side-or-two).
Near \(E_+\) the analytic stable graph has coordinates
\((r-2\gamma,\Gamma)\) with all three linear eigenvalues of strictly
negative real part. There is a small ellipsoid about zero in these
coordinates on whose boundary the graph flow is strictly inward,
and whose defining positive quadratic form decreases strictly
throughout its punctured interior. For instance for linear part
\(M\) take \(\int_0^\infty |e^{Ms}z|^2\,ds\) as quadratic form.
Its derivative under the linear flow is \(-|z|^2\), and the
nonlinear correction is \(O(|z|^3)\).

Every nonstationary orbit tending to \(E_+\) crosses that boundary
exactly once on the graph. Once sufficiently close it is on the
graph by the stable test. Backwards within the small ellipsoid the
quadratic form increases at least exponentially up to the boundary.
Uniqueness follows from the strictly inward flow there. In fact
on the energy shell the set of orbits on the graph near this cut
is a regular analytic hypersurface in a three-dimensional transverse
section, using the same ellipsoid equation independently of \(p\).
The signed test is \(p-P_s(r,\Gamma)\).
On overlaps with other sufficiently late stable tests its normal
orientation agrees, since the difference from the graph evolves
by a scalar linear equation with positive multiplier as in
[the stable difference formula](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).

There are two poles with \(\Gamma=0\) on this orbit sphere.
There \(p=0,\ G=m,\ P=2m(1-m)\).
The one with \(r>2\gamma\) has the regular past cap \(A\), with
\(Q=x+\gamma^2 x^2\). The other has
\(r=2\gamma\tanh(\gamma s)\) after translation and no finite cap.
Away from the second pole, sections 1 and 2 and ordinary finite
transport between transverse cuts give an analytic immersion of the
orbit sphere into the cap coordinates. It is injective by cap
uniqueness. Its image is locally defined by a signed test of
nonzero **three-dimensional** gradient as just described,
for the local sheet from the given orbit. Section 4 verifies
compactness after adjoining the missing point, which also rules
out intrusion of any other local sheets.

## 4. The missing pole

Use the upward crossing \(r=0\) near the center of the hyperbolic
tangent trajectory. The transported orbit sphere is locally a
graph over the central vector \(\Gamma\). Indeed the small forward
trajectory for prescribed \(r=0,\Gamma\) uses the infinite
central boundary problem of
[the endpoint calculation](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines).
It gives an analytic graph in \(p\) by contraction and hence this
parametrization by transversality to the central crossing.
Write \(\Gamma=\delta e_\theta\), \(e_\theta=(\cos\theta,-\sin\theta)\),
with \(\delta>0\) small. Set \(q=1\) at the crossing temporarily.

### A freely varying terminal direction

In the reversed orientation on the other wing, prescribe
\(r(0)=0,\ \Gamma(0)=\delta e_{-\theta}\), and terminal
\(p(T)=-p_0\) at the fixed small cut on the affine end with data
\(D\). We impose **no phase condition** at that cut, allowing
all cap data of section 2. By the two central boundary problems
[(9)–(10) in the wing proof](FIXED_K_TAIL.md#the-central-boundary-problem)
and the infinite version in the endpoint proof, the sole central
matching condition, reversal of \(p\), is
\[
        -A_0 E+\delta^2 I_\Sigma(\theta)+o(E+\delta^2)=0,
 \quad E=e^{-\gamma T},\qquad
 I_\Sigma(\theta)=I(\theta)+I(-\theta)>0 . \tag{8}
\]
Here \(A_0>0,\ I\) are the constants and quadratic form of
[the scalar matching amplitude](FIXED_K_TAIL.md#the-scalar-matching-amplitude).
Equivalently take \(T\) large and solve for \(\delta/\sqrt E\).
The limiting equation has a unique simple positive root
\(\sqrt{A_0/I_\Sigma(\theta)}\), giving
\[
 \delta=\sqrt E\big(\sqrt{A_0/I_\Sigma(\theta)}+o(1)\big).
 \tag{9}
\]
The errors after scaling in (8) and (9) tend to zero with every
fixed number of derivatives in \(\log E,\theta\), by the fixed
complex neighborhood estimates for bounded changes of the length,
as in [the endpoint proof](ADS_ENDPOINTS.md#1-flux-on-an-outward-segment).
Thus \(\delta\) increases strictly with \(E\) for each angle at
small \(E\), covering all sufficiently small nonzero central vectors.
The actual past trajectory is the matched one by uniqueness from
the crossing, so no compactness assumption about its past limit is
needed.

Denote the terminal section data by \((r(T),\Gamma(T))\), and the
affine reference there by \((r_e(0),0)\). We have
\[
              |r(T)-r_e(0)|+|\Gamma(T)|=O(E). \tag{10}
\]
This also holds after any fixed number of derivatives in
\(\log E,\theta\). Indeed the
[terminal comparison with the affine trajectory](ADS_FOLDS.md#size-at-the-left-terminal-section)
uses just the common terminal \(p\), with
\(\epsilon=O(e^{-\gamma T/2})\) here by (9). Its bound at \(T\)
is \(O(e^{-3\gamma T/2}+\epsilon e^{-\gamma T/2})=O(E)\),
including on fixed smaller complex disks of the local variables.
The same estimate for \(\Gamma\) follows directly from the wing
bound. In particular the cap coordinates are \(D+O(E)\)
with these derivative bounds by the local inverse of section 2
continued to the terminal cut. The reversal back to the incoming
orientation is understood in taking that inverse. This proves
continuous extension to the missing pole. The affine cap \(D\)
has forward limit \(E_-\), so it was not among the preceding
cap images. Thus the extended map from the orbit sphere is
injective and, by compactness, a topological embedding.

### Improved bound for \(u\)

In the unit cap normalization, \(q\) at the center is
\(O(E)\) and comparable to \(E\). Indeed with \(q=1\) at the center,
the terminal \(q\) is asymptotic to \(B_0/E,\ B_0>0\), by
[the wing estimates](FIXED_K_TAIL.md#3-the-three-asymptotic-matching-quantities).
The unit cap instead has terminal \(q\) bounded above and away
from zero by the finite cap map. On the infinite outgoing wing
take the center as time origin. Then \(q_\infty\asymp E\),
\(\rho_*\asymp\delta\), and the first derivatives of their logs
and of the phase are bounded in the variables of (9), as are
higher derivatives of each fixed order. For \(q_\infty\) this
uses integration of \(r-r_c\) on the infinite wing and the
preceding terminal scale with its complex bounds. For the
oscillator coefficients divide the incoming vector by \(\delta\)
and use the nonvanishing limiting rotation transfer, with analytic
dependence on the small data, as in
[the stable calculation](ADS_VARIATION.md#a-half-line-formula).
The bracket in (7) therefore has bounded coefficients in these
variables, so the coefficients of the form are \(O(E^2)\).
By (10), \(\tau,d\tau,dh_0\) are \(O(E)\) there.
Equation (6) proves \(du=O(E^2)\), and integration from the pole
in \(\log E\) gives
\[
             u-U_d=O(E^2),\qquad U_d=2\log((1-2m)(1-m)).
 \tag{11}
\]
The same bounds hold through two derivatives, by differentiating
the forms with the estimates just established.

### Nonsingular angular projection

Let \(\Xi=D_e^{-1}\Gamma(T)\) where \(D_e\) is the fixed end
transfer from [the rotating calculation](FIXED_K_TAIL.md#the-two-finite-ends-and-the-rotating-transfer).
Write \(t=t(\theta)\), \(\rho\), \(b=\rho\sin 2t\),
\(k=\omega/\gamma\), and \(a_*=\sqrt{1-\rho^2}\)
as in [the angular formulas](ADS_ENDPOINTS.md#2-the-two-endpoints).
We have \(|\rho|=\operatorname{sech}(\pi k)\), and \(a_*>k|\rho|\).
Then for \(C_*>0\) and an additive constant in the angle,
\[
 |\Xi|= C_* E(\sqrt{1+b}+o(1)),\qquad
 \arg_{\rm cw}\Xi=-k\log E+\psi(-\theta)+\mathrm{constant}+o(1).
 \tag{12}
\]
Indeed the transfer gives
\(\Xi=\delta\sqrt E[\operatorname{Rot}_{\omega T}D_c e_{-\theta}+o(1)]\).
Use (9), the proportionality of \(I_\Sigma\) to
\(|D_c e_\theta|^2+|D_c e_{-\theta}|^2\), and the lift of the
central angle of \(D_c e_{-\theta}\), which differs from
\(\psi(-\theta)\) by a constant. The errors have the derivative
control in (9). The derivative of \(\psi(-\theta)\) with respect
to \(t\) is \(-a_* /(1+b)\).
Thus the determinant for \((\log|\Xi|,\arg_{\rm cw}\Xi)\)
in \((\log E,t)\) is
\[
            \frac{-a_*+k\rho\cos 2t}{1+b}+o(1)<0 .
 \tag{13}
\]

The differential of the terminal \(\Xi\) as a function of cap data
is invertible in \((h_0,\tau)\) at fixed \(u\) at \(D\).
Indeed its two components are part of the local terminal coordinates
\((r,\Xi)\). The line \(\Xi=0\) is the regular affine cap curve there.
To check this last statement, the regular affine curve
\(\tau=0,\lambda=0\) maps into that line, by the mode equations.
It is smooth with \(\partial_{h_0}\lambda\ne0\) at fixed \(u\)
by [the axis derivative](ADS_RAY_MULTIPLICITY.md#4-the-other-axis-coordinate-is-smaller-to-first-order).
Hence it fills the line locally by immersion, and its tangent has
nonzero \(u\) component. This proves the claimed invertibility.

Apply this fixed invertible linear change to
\((h_0-h_0(D),\tau)\), obtaining a plane vector \(Z\).
By Taylor expansion and (10)–(11), \(Z-\Xi=O(E^2)\) with the
same two derivative bounds. Thus (12)–(13) hold for \(Z\).
At each fixed \(t\), its radius increases strictly with small
\(E\) by the logarithmic derivative \(1+o(1)\).
For each sufficiently small fixed radius solve uniquely for
\(E\) at each \(t\). The angle then decreases strictly by
(13), with total change \(-2\pi\) over a period, by (12) and
the periodic radius solution. This gives a single graph over
a punctured disk in \(Z\). Its first derivatives in \(Z\)
are \(O(|Z|)\) and second derivatives are bounded.
Indeed the inverse derivative and the second derivatives of
the logarithmic polar coordinate change are bounded by
(12)–(13), while (11) is quadratic in the radius.
The graph therefore extends \(C^{1,1}\) across zero.
In particular the plane \(\tau=0\) is transverse to the sphere
near \(D\). Its section has exactly the regular completion found
in [the endpoint analysis](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines).

## 5. Which side, and how to cut off \(D\)

By separation for an embedded sphere, its complement has a bounded
and an unbounded component, with the sphere their common boundary.
The signed stable test of section 3 is negative on the bounded side.
To see this first near \(A\), vary \(u\) at fixed \(h_0,\tau=0\).
On the constant solution \(p=y=0\), the linearized equation
\((p/q)_s=-(p^2/4+3y^2)/q\) gives
\(\partial_u p=2\gamma^2 q\). Indeed at the axis
\(p/q=D_{\rm pot}\) and \(\partial_U D_{\rm pot}=2\gamma^2\).
The stable graph has zero first derivatives at \(\Gamma=0\) in
these variables since \(p=0\) there and any linear variation of
\(p\) on the constant background growing like \(q\) is unstable.
Thus the signed test increases strictly in \(u\). The ray \(u>U(A)\)
in that plane at the same \(h_0\) is exterior, since on every
regular nonconstant stable half-line \(U_L<U(A)\) by \(U_x>0\),
and also \(U_d<U(A)\) by the affine double-end formula.
The signed orientation continues over the sphere away from the
missing pole by connectedness and the positive overlap factors
of section 3. The same orientation extends continuously at \(D\).

Write \(\mathcal Z=\mathcal S\cap\{\tau=0\}\).
This set is compact, locally analytic away from \(D\), with one
regular \(C^{1,1}\) arc near \(D\). In particular
\(\partial\mathcal U\subseteq\mathcal Z\). We do not require equality.
On the plane near \(\mathcal Z\) choose a defining function \(\Psi\)
with negative side \(\mathcal U\). More precisely, off \(D\)
take local **ambient** analytic defining functions for the sphere
with the signed orientation just shown, restricting to the plane.
Use the stable tests where available. Near \(D\) use the graph of
section 4 with the same orientation. For precision write its plane
restriction in centered coordinates \(v=u-U_d,\ z=h_0-h_0(D)\)
as \(v=F_*(z)\), where \(F_*=O(z^2)\) and \(F_*'=O(z)\).
Use, up to the orientation sign,
\(v-\chi(v/z)F_*(z)\), taking the product term to be zero at
\(z=0\). Here the smooth cutoff \(\chi\) is one on \([-1,1]\)
and zero outside \([-2,2]\), with values in \([0,1]\).
This leaves the graph and signs unchanged nearby. It gives a
function smooth off the center with bounded second derivatives
there, since derivatives falling on the cutoff cost at most
\(O(1/|z|)\) each and \(|F_*''|\) is uniformly bounded for
\(0<|z|\ll1\). The gradient extends continuously
to the center. Glue by a smooth partition of unity using only
this defining function on a smaller neighborhood of \(D\).
Any two oriented ambient analytic defining functions have
nonvanishing gradients and differ by a positive analytic unit
locally on their common domain near the sphere. This follows by
using one function as a coordinate and factoring the other in it.
Thus off \(D\) the restriction \(\Psi\) is a positive smooth
multiple of any such local test, **including at a tangency of the
sphere to the plane**. Near \(D\) its planar gradient is nonzero
by the graph property. Extend \(\Psi\) off this neighborhood of
\(\mathcal Z\) with the appropriate strict signs, for instance by
interpolating with constants \(\pm1\) away from the zero set.
It is \(C^{1,1}\) locally and smooth off \(D\).

There is \(\epsilon_0>0\) such that on
\(-\epsilon_0\le\Psi<0\) the planar gradient never vanishes and
\[
              \frac{|\nabla\Psi|}{|\Psi|}\ \longrightarrow\infty
                          \quad\text{as }\Psi\uparrow0 . \tag{14}
\]
Near \(D\) use the nonzero gradient directly. Elsewhere this
follows by the [analytic gradient estimate](TAIL_STABILIZATION.md#4-regularity-and-stabilization)
for the local planar test, since the positive smooth factor and its
reciprocal have bounded first derivatives on smaller compact boxes.
Compactness supplies the uniform statement.

### The offset tends monotonically to minus infinity on each tail

Use \(R_{\rm off}\) for the limiting slope offset of
[the fixed-level proof](TAIL_STABILIZATION.md#length-and-slope)
on \(\mathcal Z\setminus\{D\}\).
This is continuous there, analytic in each fixed cut chart
including the divided mode at \(A\). One can define it on every
such stable shot by taking a sufficiently late incoming time in
the stable passage. The lifted divided angle from the regular
initial axis makes these definitions agree. Indeed on the true
stable trajectory an increase of the cut time advances the free
phase by \(\omega\) times that increment and increases the log
scale by \(\gamma\) times the same increment. These cancel in
the offset formula. The ending section and lifted angle convention
are the same throughout.

As the regular branches approach \(D\), take the regular left
phase charts of [the endpoint calculation](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
with \(E=e^{-\gamma T}\). On either branch
\[
             \frac{dR_{\rm off}}{dt}
                      =-\frac{2d_*}{1-b^2}+o(1),
       \qquad d_*=\sqrt{1-\rho^2}/k . \tag{15}
\]
To verify this, at the center as time origin the outgoing
\(q_\infty\) is a positive constant times \(E(1+o(1))\):
the terminal unit normalization tends to a fixed scale at
the affine end and the infinite wing tends to the central
reference. Its log derivative along the charts is
\(-d_* /(1+b)+o(1)\) by
[(6) in the endpoint calculation](ADS_ENDPOINTS.md#2-the-two-endpoints).
The phase at positive infinity, up to constant and a vanishing
error, is the free direction of \(D_c e_\theta\), with derivative
\(a_* /(1-b)+o(1)\) by the same angular transfer.
These errors have derivative control from the finite and infinite
wing passages in section 4. Scalar division of the mode by the
nonzero axis value \(\lambda\) does not change the phase derivative.
Now use \(dR_{\rm off}=d\log q_\infty-k^{-1}d\varphi_*\)
from [the offset variation](ADS_VARIATION.md#relation-to-the-slope-offset).
This proves (15), without needing an additive lift constant.
Each branch runs through infinitely many consecutive \(t\)-charts
of length \(2\pi\) in the direction of increasing \(t\) towards
\(D\), by the lift convention in the endpoint proof. Thus
\(R_{\rm off}\to-\infty\) strictly monotonically near \(D\) on
both branches.

It follows that for any sufficiently negative \(w\) the cut
\(R_{\rm off}=w\) meets \(\mathcal Z\) in just two points, both
regular and transverse. All of the remainder outside a fixed
small neighborhood of \(D\) lies above the cut by compactness.
On the two omitted portions the only zero of \(\lambda\) after
adjoining the endpoint is \(D\).

### Matching the cut to the exact count

Fix \(H\) sufficiently large and take
\(-H<w<-H+1\) as in
[the fixed-level deformation](TAIL_STABILIZATION.md#deformation-to-a-fixed-negative-level),
with the transverse property just proved.
Use the analytic chart domain \(\mathcal O\) there for the
positive extreme, with test \(\Phi\) and offset \(R_{\rm off}\)
extended off the zero set as in that proof.
Every point of \(\mathcal Z\setminus\{D\}\) with
\(R_{\rm off}\ge w\) approached by \(\mathcal U\) lies inside
\(\mathcal O\). Here are details for using this assertion even
if the original boxes only covered limits of finite profiles.
At any such shot use the stable passage from a late incoming
time with the same terminal and lift conventions. It gives the
local test \(\Phi+e^{-\pi(n+1)/k}c_n=0\) with \(c_n\) tending
to a strictly positive function, and the exact slope offset
tending to \(R_{\rm off}\). This construction needs only the
stable half-line and the regular terminal surface. The signed
test is negative on the approaching points by the orientation
above. The exact test is positive at the limiting shot and
negative at each fixed sufficiently close negative point for
large orders. Interpolation on a short segment gives actual
profile roots converging to the shot by a diagonal sequence.
The strict margin \(w>-H\) puts those profiles in the positive
extreme. Hence the shot belongs to the compact set used to
choose \(\mathcal O\), proving the inclusion.

Consider the full small negative level
\(\Sigma_\epsilon=\{\Psi=-\epsilon\}\) for
\(0<\epsilon\ll\epsilon_0\).
Deleting the short arc through the neighborhood of \(D\) between
the two cut points on this level leaves a manifold diffeomorphic
to the test
\[
       \Phi=-\epsilon,\qquad R_{\rm off}\ge w,\qquad
                         (u,h_0)\in\mathcal O . \tag{16}
\]
Indeed near \(D\) the graph is a regular zero arc transverse to
the plane cut, giving a single nearby level arc, and at the
two crossings of the offset cut the implicit equations persist
transversely. One may take the two cut segments in disjoint
small boxes about the crossings, with all the deleted arc in
the graph neighborhood of \(D\). No other part of the level
can stay on the omitted side away from that graph as
\(\epsilon\downarrow0\), by compactness, (15), and the absence
of other zeros below the cut. Likewise the entire retained level
is in \(\mathcal O\) for small \(\epsilon\) by the preceding
inclusion and compactness. In particular it coincides with the
part of \(\Psi=-\epsilon\) in those charts with \(R_{\rm off}\ge w\).
For this last assertion the chart closures are compact away from
\(D\) and the tests extend to slightly larger neighborhoods, so
a hypothetical discrepancy could limit only to a zero above the
cut or to one of its two transverse crossing boxes.

Near the compact retained limiting set, \(\Psi=f\Phi\) with
\(f\) positive smooth. Interpolate between this unit and one,
keeping the same offset cut. The interpolated levels stay in
a compact subset of the charts for small \(\epsilon\), by the
same negative-side inclusion. They are regular by (14) and
transverse at the two boundary points. Lifting the interpolation
parameter along the levels, tangent to the cut boundary, gives
the claimed diffeomorphism. This argument uses only negative
levels, so it applies also at isolated zeros and multiple
branches of the planar restriction.

By [the fixed-level theorem](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber),
(16) consists of one interval and \(m_++m_-\) circles.
The interval contains the unique affine intersection on that
piece, near \(A\). The omitted arc near \(D\) restores exactly
one more circle by joining the interval ends. The circle signs
on the retained components are the signs of \(-\lambda\).
Indeed on the limiting zero set the only regular affine shots
are \(A,D\), since an affine \(G\) bounded on the whole positive
volume half-line is constant. At \(A\) and \(D\) the affine curve
is transverse to the regular section by the axis jet derivative
and the graph property there. At \(A\) use also
\(\partial_{h_0}\Phi=0\) by the constant background equation,
since \(D_h=0\) at \(A\). Thus the unique retained affine
intersection persists throughout the interpolation and is on
the interval. This proves that the restored circle contains the
two affine crossings, and the other circles keep their specified
signs. The orientation of these signs agrees with the definition
of \(m_\pm\) since \(3W_L+10\lambda=0\) at the unit inward axis.

## 6. Planar topology, including nongeneric sections

For small \(\epsilon>0\) put
\(\mathcal U_\epsilon=\{\Psi\le-\epsilon\}\).
This compact planar domain with smooth boundary is a deformation
retract of \(\mathcal U\). Indeed on the strip from (14) follow
a vector field satisfying \(d\Psi(V)=-1\) until the level
\(-\epsilon\) is reached, fixing the deeper part. For example use
the negative gradient divided by its squared norm. The flow is
defined for the required time for each starting point since it
stays in a compact substrip between two strictly negative values.
This gives a continuous deformation on the open domain, with
no extension across its boundary required.

Every connected compact planar domain with smooth boundary
has one more boundary circle than its first Betti number.
For example the disjoint simple boundaries give one outside
boundary and one around each bounded complementary component,
and cutting along disjoint arcs to the outside boundary yields
a disk. The same statement holds for transverse corners by
rounding them. Summing over components gives
\[
       b_0(\mathcal U)+b_1(\mathcal U)
            =\#\pi_0(\Sigma_\epsilon)=1+m_++m_- ,
\]
including the cases of singular zeros of \(\Psi\).

For the signs, \(\overline{\mathcal U}\) lies in \(g<1\) since
this holds strictly on \(\mathcal Z\) by the maximum principle
in [the compactness argument](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
and at \(D\), and \(\log g\) is linear. In this strip \(\lambda=0\)
is the simple open curve
\[
                 P_L=\tfrac12\big(g+\sqrt{g^2+K/[g(1-g)]}\big),
                     \qquad 0<g<1 .
\]
It leaves every compact subset at its two ends. Its crossings
with \(\mathcal Z\) are just \(A,D\), transverse by section 5.
Thus precisely the open segment between them lies in
\(\mathcal U\), and \(\mathcal U_\epsilon\) meets this curve in
a single closed segment between the two crossings on the
restored boundary circle.

In the preceding deformation choose the vector field tangent
to \(\lambda=0\) where it meets the strip. This is possible
by the transverse gradients near the two crossings, solving
\(d\Psi(V)=-1,\ d\lambda(V)=0\) locally and combining the local
choices with the original field by a partition of unity. By
uniqueness the flow then preserves each open sign. Cutting
\(\mathcal U_\epsilon\) along that segment gives the two compact
signed domains with transverse corners. These have the same
homotopy types as the corresponding strict sign subsets.
Indeed the added closed boundary segment can be pushed a small
distance inwards, using a vector field increasing the signed
defining function strictly along the segment and tangent to
the other boundary at its two ends, extended tangent to that
boundary nearby. The positive-time map and its flow homotopy
give a homotopy inverse to the inclusion of the strict subset.

For each sign the boundary now has one component made from the
corresponding part of the restored circle and the cut segment,
together with exactly the \(m_\pm\) retained circles of that sign.
Applying the same planar count proves the signed formulas in (1).
