# A uniform shooting result near the critical ray

Use ordered axes, \(\Lambda=-1,\ c=1\), and the order spaces \(S_n\)
including their own affine resonances as in [the ray theorem](ADS_RAYS.md).
A ray specifies the first-axis ratios \(L=P/G,\ J=K/(GP^2)\).
The free radial coordinate \(g=G\) there gives \(K=g^3L^2J\).
Put
\[
 l=n+3,\quad b=\frac{10}{3l(l+1)-8},\quad K_*=\frac{32}{729},
 \qquad \tau=b^{-2}\log(K_*/K),
\]
\[
 a=\log\frac{8/9}{LJ},\qquad c_*=\frac13\log\frac{32/27}{L^2J},
 \qquad A=\frac a b,\qquad B=\frac{c_*}{b\sqrt{2l+1}} .
\]
The critical ray \((4/3,2/3)\) is \((a,c_*)=(0,0)\).
This note allows the ray to **vary with the order**. A bad ray at
order \(n\) means that its intersection with \(S_n\) has multiple
points or that the projection to the ratios fails to be a local
analytic diffeomorphism at a hit.

## Results

1. For each finite \(C\), all sufficiently large orders have
   **exactly one** profile on each ray in \(|A|,|B|\le C\), with
   regular projection. These profiles lie on the component
   containing the affine resonances. Their \(\tau=\tau_n(A,B)\)
   converges with every fixed number of derivatives to the function
   in §2. In particular a single scalar initial value problem specifies
   the limiting level at every such ray.
2. At each fixed \(C\), for all sufficiently large \(n\) the
   **entire** order circle at any \(\tau\le C\) has exactly two
   nondegenerate critical points of
   \(U_L=\log(G^2P)|_{\rm left}\), its minimum and maximum.
   Thus at given \(K,U_L\) the count is two in the open range,
   one at each extreme and zero outside. The same holds with \(LJ\)
   prescribed. This statement concerns circles, with resonances
   included. At a singleton maximum level the count is direct.
   The result locates a regime before the many extrema of
   [the fixed-interior-level analysis](ADS_ENDPOINTS.md).
3. If \(n\to\infty\) and bad rays approach the critical ray, necessarily
   \[
    a<0\ \text{eventually},\qquad |a|/b\longrightarrow\infty,
       \qquad c_*=o(|a|^{3/4}).                                \tag{1}
   \]
   Consequently for **any** \(\epsilon>0,\ C<\infty\) there is a
   neighborhood of the critical ray and one order cutoff above
   which all rays in that neighborhood satisfying at least one of
   \[
       a\ge-Cb,\qquad |c_*|\ge\epsilon |a|^{3/4}
   \]
   have a single, regular, attached hit. Every hit on a sufficiently
   near ray at a sufficiently large order is attached even inside
   the exceptional region, by the near-extremal disk theorem as
   explained in §1.

These are analytic results with existential cutoffs. They strengthen
[pointwise stabilization](ADS_RAY_CRITICAL.md). An unrestricted
uniform neighborhood of regular one-hit rays would be false by
[the many-hit theorem](ADS_RAY_MULTIPLICITY.md). No conclusion about
detached components away from this region follows by continuation
on arbitrary rays.

## 1. Compactness with moving rays

Consider \(n\to\infty\) and ratios tending to \((4/3,2/3)\).
Every hit has \(K\to K_*\). Indeed the
[compactness on rays](ADS_RAY_LIMITS.md#1-compactness-on-rays-independently-of-the-order)
works on compact sets of ratios, excluding \(K\to0\). At a limit
inside the angular range the first end would give a positive
stable half-line or the affine double end. The latter requires
\(L>4/3\) strictly for the limiting \(K\). On the former
\(6g+L+J\ge4\), so \(g\ge1/3\) at these limiting ratios,
impossible below \(K_*\). This proves the assertion. In particular
[the disk theorem](NEAR_EXTREMAL.md) gives attachment uniformly
on some neighborhood at all sufficiently large orders, by contradiction
along such sequences.

Write \(m_+=(1+\gamma^2)/3\) for the upper homogeneous root at
the level of a hit. We have
\(\log(K_*/K)\sim15\gamma^4/4\). In the case of unbounded
\(\tau\), pass to a subsequence on which \(\tau\to\infty\).
Then \(n\gamma\to\infty\), and the scaled inward axis data
\[
 \mu=\gamma^{-2}\log\frac{g^3 L}{2m_+^3(1-m_+)},\qquad
 \nu=\gamma^{-3/2}\log(g/m_+)
\]
converge along a subsequence to the oval in
[the long limit](NEAR_EXTREMAL.md#1-the-remaining-regime),
\[
 \mathcal F(\mu,\nu)=\mu\sqrt{1+2\mu/15}+C_0\nu^2=0,\qquad
 -15/2\le\mu\le0,\quad C_0>0 .                                \tag{2}
\]
In these variables
\[
 a=\gamma^2(\mu+5/2)+O(\gamma^4),\qquad
 c_*=\gamma^{3/2}\nu+\gamma^2+O(\gamma^4).
\]
These are the analytic expansions of
[the radial calculation](ADS_RAY_CRITICAL.md#the-radial-direction-of-the-oval).
Bounded \(A,B\) would now give \((\mu,\nu)\to(-5/2,0)\)
as \(\sqrt b/\gamma\to0\), contradicting (2). Thus \(\tau\)
is bounded uniformly over each fixed box of scaled rays.

Conversely at any hits with bounded \(\tau\) the estimates of
[the bounded-deficit theorem](BOUNDED_DEFICIT.md#1-exact-equations-and-estimates-in-phase-coordinates)
give bounded \(A,B\), as detailed next. The limiting lower end
\(\tau=15/4\) is included by the same compactness as for
[the critical ray](ADS_RAY_LIMITS.md#5-the-critical-ray).

## 2. The limiting initial value problem

In this section \(x\) is the volume variable in \([-1,1]\),
\(m_b=(1-b)/3\), and \(F,U\) are the scaled log variables
\[
 F=\frac{\log(G/m_b)}{b},\qquad
 U=\frac1b\log\frac{G^2P}{2m_b^3(1-m_b)}.
\]
The exact axis equations at a specified \((A,B,\tau)\) are
\[
 \begin{aligned}
 U(-1)&=A-b\tau+\frac1b\log\frac{4/81}{2m_b^3(1-m_b)}
           =A+5/2+O(b),\\
 F(-1)&=\sqrt{2l+1}\,B-b\tau/3-\frac1b\log(1-b)
           =\sqrt{2l+1}\,B+1+O(b).
 \end{aligned}                                                   \tag{3}
\]
Indeed \(g=K^{1/3}(L^2J)^{-1/3}\) and \(g^3L=K/(LJ)\).
Use \(y=-\cos s,\ 0\le s\le\pi\) in the bounded-deficit phase
and \(j=dx/dy\). There \(\sqrt j F=h\sqrt{2l+1}\,P_l+W\).
The normalized bounds and compactness of
[the limiting equations](BOUNDED_DEFICIT.md#passage-to-the-limit)
give uniform bounds on \(U,j,1/j,h\), with
\(\|W\|_\infty=o(\sqrt l)\). Thus (3) implies bounded \(A,B\).
In a limit, taking fixed parity on a subsequence,
\[
               \mu_-=U(-1)=A+5/2,\qquad
               (-1)^l h=B\sqrt{j(-1)} .                         \tag{4}
\]

Write \(D(x)\) for the limiting \(Q/b\), denoted by \(B(x)\) in
[the oscillator proof](BOUNDED_DEFICIT.md#3-the-limiting-oscillator-and-its-jacobi-fields).
Take
\[
 z(s)=\sqrt{D(x(s))}=\sin s\,j(-\cos s),\qquad
 q(s)=D_{xx}(x(s))/2=-1+2U(s)/5 .
\]
We have \(dx/ds=z,\ \int_0^\pi z=2\).
The exact limiting initial value problem is
\[
 \boxed{\begin{aligned}
 q''&=(q^2-4\tau/15)/2,& q(0)&=2A/5,&q'(0)&=8B^2/\pi,\\
 z''&=q z,& z(0)&=0,&z'(0)&>0,\\
 z(\pi)&=0,&z(s)&>0\quad(0<s<\pi).
 \end{aligned}}                                                 \tag{5}
\]
Indeed \(D_{xxxx}=-\kappa D^{-3/2},\ \kappa=16h^2/\pi\),
and the first integral there is
\(D_x D_{xxx}-D_{xx}^2/2-2\kappa/\sqrt D=-8\tau/15\).
These give both differential equations also at \(h=0\) by
direct differentiation. In particular \(q\) and \(z\) are smooth
in \(s\) through the ends since they are bounded and the equations
give bounded second derivatives. The new initial condition follows
by evaluating
\[
 q'' z-q' z'=-\kappa/2
\]
at zero, using \(z'(0)=j(-1)\) and (4).

For **every** real \(A,B\) there is such a solution at some
\(\tau\). For each order prescribe exactly the ratios given by
these two scaled coordinates. A hit exists by
[the all-ray degree](ADS_RAYS.md), and §1 and the bounded-deficit
compactness give a limit as above.

### Comparison and the derivative

Suppose two solutions have \(\tau_2>\tau_1\). Write \(w=q_2-q_1\).
Then \(w(0)=w'(0)=0\) and
\[
 (z_2w'-z_2'w)'=-z_2\big(w^2/2+2(\tau_2-\tau_1)/15\big).
\]
Hence \(w/z_2\) is strictly decreasing from zero. But
\((z_2'z_1-z_2z_1')'=wz_2z_1\), impossible since the expression
in parentheses vanishes at both ends. Thus \(\tau\) is unique.
The same initial conditions determine \(q\), and the normalization
fixes \(z\). They determine \(x,j,U,W,\mu_\pm,h\) via (4) and the
limiting equations. In particular the limiting scaled level is
independent of the selected parity.

For the linearized calculation first use \(z'(0)=1\) instead
of integral normalization. Keep \(A\) fixed, put \(v=B^2\),
and vary \(v,\tau\). The initial value problem is analytic
on a neighborhood of the solution and
\[
 \dot q''=q\dot q-2\dot\tau/15,\quad
 \dot q(0)=0,\quad\dot q'(0)=8\dot v/\pi,\qquad
 \dot z''=q\dot z+\dot q z .
\]
For \(\dot v=0,\ \dot\tau=1\), the same Wronskian calculation
gives \(\dot q<0\) throughout the interior. Then
\[
 -z'(\pi)\dot z(\pi)=\int_0^\pi \dot q z^2<0 .
\]
For \(\dot v=1,\ \dot\tau=0\) we have \(\dot q=8z/\pi\) and the
right side is positive. As \(z'(\pi)<0\), the implicit equation
\(z(\pi)=0\) defines a real analytic function
\[
                \tau=\mathcal T(A,v),\qquad
                \mathcal T_v(A,v)>0\quad(v\ge0).                \tag{6}
\]
This includes analytic extension near \(v=0\). The adjacent solutions
retain positivity between the two simple zeros, and the integral
normalization can now be restored.


## 3. Uniform inversion at finite order

We give the lifting argument because endpoint evaluation is sensitive
to the fast Legendre amplitude. Fix any sequence of rays converging
in the scaled coordinates, and pass to one parity. Every hit converges
in the varying norms of
[the bounded-deficit equations](BOUNDED_DEFICIT.md#2-an-analytic-system-with-a-compact-limit)
to the same limiting data just found. In particular the auxiliary
frequency \(\xi\) in that proof tends to zero. Use that proof's
unknowns \(p=\log j,W,\mu_-,\mu_+,h,\xi\), adjoining \(\tau\) as
an unknown. Impose the two function equations and \(\mathcal L=0\)
of (13) there, the mode equation \(\rho=0\), and the level equation
\(\mathcal T_l-\tau=0\). Impose also (3), using **the exact expressions**
for both right sides before expansion. In place of the unscaled
\(F\) equation use
\[
 h+\frac{(-1)^l}{\sqrt{2l+1}}\left[
 W(-1)-\sqrt{j(-1)}
 \left(\sqrt{2l+1}\,B-b\tau/3-\frac{\log(1-b)}b\right)\right]=0 .
                                                                    \tag{7}
\]
These maps have uniform analytic bounds on a fixed smaller
neighborhood of the limit input, as in
[the analytic estimates](BOUNDED_DEFICIT.md#uniform-estimates-on-the-maps).
In particular \(W(-1)/\sqrt{2l+1}\) is bounded in the input norm.
For solutions and normalized variations with the first two residuals
and their variations tending to zero, that term and its variation
tend to zero by (15) and
[the compactness for variations](BOUNDED_DEFICIT.md#compactness-for-normalized-variations).
Varying \(\tau\) in the level residual causes no extra limiting term
in \(\mathcal T_l\), since it enters there only in the argument of
a quadratic remainder via \(-b^2\tau\).

### Nonzero limiting amplitude

At \(h\ne0\), the derivative at the limiting trial input has
uniformly bounded inverse for large \(l\). Indeed it is a compact
perturbation of the identity after identifying the five scalar rows
with the five scalar unknowns, as in
[the non-affine continuation](BOUNDED_DEFICIT.md#local-continuation-away-from-the-affine-vertices).
If no uniform lower bound held, a sequence of norm-one variations
with images tending to zero would have a limit in the varying norms.
This limit satisfies the linearized equations with
\(\dot A=\dot B=0\) by (3), (7). Also \(\dot\xi=0\) by the
linearized mode row, whose limit is \((10/3)h\dot\xi\).

The linearized limiting equations imply the linearization of (5).
To detail endpoint regularity, in the phase coordinate
\(z=\sin s\,e^p,\ q=-1+2U/5\) have continuous variations to both
ends. Differentiate on compact interior intervals, where the
equations are smooth. The differentiated first integral has
constant \(-8\dot\tau/15\) by the integration by parts of
[the linearized oscillator](BOUNDED_DEFICIT.md#linearized-limiting-equations),
valid also when the level varies. Thus the second derivatives of
the two variations in \(s\) are bounded, and the equations extend
to the endpoints. The linearized Wronskian giving \(q'(0)\) in (5)
therefore applies including at zero. If \(\dot\tau\ne0\) the
strict derivative calculation in §2 contradicts \(\dot z(\pi)=0\).
This calculation is unchanged with integral normalization since
varying the initial scale just adds a multiple of \(z\) to its
variation. Hence \(\dot\tau=0\). Initial value uniqueness gives
\(\dot q=0\) and normalization gives \(\dot z=0\), whence every
remaining variation vanishes. This contradicts norm one.

The residuals at the limiting trial input tend to zero, including
(7). The uniform inverse just proved and bounded second derivatives
give the analytic implicit chart on fixed smaller neighborhoods of
the scaled ray coordinates, by applying contraction with the inverse
at the center. All hits tending to these data are therefore unique
and regular for the ray projection.

### Zero limiting amplitude

At \(h=0\) the limiting cubic and the zero-kernel argument at
fixed endpoint difference from
[the affine chart](BOUNDED_DEFICIT.md#local-continuation-at-an-affine-vertex)
apply also at the homogeneous cubic. In that argument inversion of
the first three rows and division by the affine root use only
\(|\zeta|<1\) and nonsingularity of the tilt coordinate. We stop
before its final fixed-level inversion, which can degenerate at the
homogeneous vertex. This leaves the additional sheet parametrized by
\[
 e=(\mu_+-\mu_-)/15,\qquad z_*=h-h_{A,l}(e,\xi)
\]
with \(\xi\) already solved and the affine term \(h_{A,l}\to0\)
on uniform analytic neighborhoods. Affine resonances use this sheet
by approximation with non-affine profiles, as in that proof.

Impose (7), the first row of (3) and the level residual on
\((z_*,e,\tau)\). Here \(B\to0\) by (4). The derivative of
(7) tends to \((1,0,0)\). On the affine subchart \(z_*=0\),
the limiting \(\mu_-\) and \(e\) are
\[
 \mu_-=\tfrac52[1-D_1(1+3\zeta)],\qquad e=D_1\zeta,\qquad
 D_1=\left[\frac1\pi\int_0^\pi(1+\zeta\cos v)^{-1/2}\,dv\right]^2,
 \quad -1<\zeta<1 .
\]
They converge with derivatives in tilt by the analytic affine
formulas there. We have \(e'(\zeta)>0\) by evenness of \(D_1\)
and its strict increase with positive tilt. Also
\((D_1(1+3\zeta))'>0\). Indeed \(D_1'/D_1\) is the weighted
average of \(-\cos v/(1+\zeta\cos v)\) with positive normalized
weight proportional to \((1+\zeta\cos v)^{-1/2}\), and
\[
 3-(1+3\zeta)\frac{\cos v}{1+\zeta\cos v}
       =\frac{3-\cos v}{1+\zeta\cos v}>0 .
\]
Thus the second row has a nonzero limiting \(e\)-derivative and
a vanishing limiting \(\tau\)-derivative. The last row has limiting
\(\tau\)-derivative \(-1\). All other entries stay bounded.
The same uniform analytic inverse argument now applies.

This proves regularity and uniqueness on every fixed box, by
contradiction along sequences. Existence and attachment follow
from the ray degree. We have also proved local uniform analytic
bounds on \(\tau_n\), with uniformly positive neighborhood radii
on each compact box by a finite subcover. Since the limiting value
at every ray is \(\mathcal T(A,B^2)\), compact convergence with
any fixed number of derivatives follows by Cauchy bounds and real
difference quotients.

## 4. Exact counts for a prescribed first endpoint invariant

Fix a bounded upper cutoff on \(\tau\). At every sufficiently large
order all such hits lie in the interior of one fixed box in \(A,B\)
by §1. Use a slightly larger box and the single ray graph of §3.
The circles at levels below \(M_n\) are regular by
[the near-extremal theorem](NEAR_EXTREMAL.md). On a fixed level,
\(U_L=\log K-\log(LJ)\) equals a constant plus \(bA\).

By (6), \(\partial_B\mathcal T(A,B^2)\) has the strict sign of \(B\)
for \(B\ne0\), and its second derivative in \(B\) is strictly positive
along \(B=0\). By compactness the second derivative stays positive
on a common narrow strip about \(B=0\), and the first derivative
is bounded away from zero off that strip. These properties persist
for \(\tau_n\) by the derivative convergence. Thus for each fixed
\(A\) across the box there is one strict minimum in \(B\), with
strict monotonicity on both sides. In particular every vertical line
meets the given circle in at most two points. At each stationary
point of \(A\) on it, \(\partial_B\tau_n=0,\ \partial_A\tau_n\ne0\)
and \(\partial_B^2\tau_n>0\), giving a nondegenerate extremum.

There can be only one minimum and one maximum. Two disjoint
arcs from a chosen minimum to a chosen maximum, apart from their
common endpoints, already account for both hits at each intermediate
value. Another minimum or maximum would give more than two hits
near it by nondegeneracy. This proves the counts. If only non-affine
profiles are wanted, subtract the affine resonances with that
specified invariant. Their values are given by the ordinary affine
formulas.


## 5. Unbounded scaled deficit and the exceptional region

Consider bad moving rays with \(n\to\infty,\ (a,c_*)\to(0,0)\).
The scaled coordinates must leave every compact set by §3. Thus
\(\tau\to\infty\) at every choice of a hit, by §1.
Consider one such sequence, with limiting scaled axis pair in (2).

For two hits on the same ray the scales \(\gamma\) have ratio
tending to one and the scaled pairs differ by \(o(1)\).
Indeed the radial expansions after (2) show
\(\gamma\asymp |a|^{1/2}+|c_*|^{2/3}\), since
\((-5/2,0)\) is off the compact oval. Two subsequential limits
are on the same positive dilation orbit about that off-oval point,
with weights \(2,3/2\). Away from \(D=(-15/2,0)\),
\[
 2(\mu+5/2)\mathcal F_\mu+\tfrac32\nu\mathcal F_\nu
             =5/\sqrt{1+2\mu/15}>0                              \tag{8}
\]
on the oval. Such an orbit starts inside, and every crossing is
outwards. The only orbit meeting \(D\) is the negative horizontal
radius, on which \(D\) is the only hit. This is the
[limiting dilation argument](ADS_RAY_CRITICAL.md#the-radial-direction-of-the-oval)
used here on finite profiles.

Suppose the limiting **left** pair is away from \(D\). The right end
then tends to \(D\), and the exact
[one-long-side matching equations](NEAR_EXTREMAL.md#4-one-long-side)
apply. We verify that they still give a **simple radial test** when
the scale varies. This is necessary because the passage contains
unboundedly many oscillations.

### Varying the scale in the finite-profile test

Let \(d\) be the base \(\gamma\) of the first hit and vary
\(\gamma=d\chi\), keeping the prescribed ray and integer fixed.
On a fixed small neighborhood of \(\chi=1\), the two axis parameters
\(\mu,\nu\) at the left are bounded analytic functions with limiting
values
\[
      \mu(\chi)=(\mu(1)+5/2)\chi^{-2}-5/2,\qquad
      \nu(\chi)=\nu(1)\chi^{-3/2},                              \tag{9}
\]
where on this display the parameters denote the limits. This follows
from the expansions after (2) with their analytic remainders.

Use the [fixed-cut and phase-length argument](EXTREMAL_SLOPES.md#proof-of-monotonicity-in-the-long-regime),
keeping the two inward cuts at \(B_i/d,B_e/d\) in original proper
time, for sufficiently large fixed \(B_i,B_e\). We give the details
of its use on the whole regular portion of the oval. Only the
initial and terminal analytic bounds, the positive long passage,
and the terminal and phase inversions in that argument are needed.
The transverse left coordinate is prescribed by the ray here.

* The limiting incoming shot has \(q_*>0\) through the fixed
  cut and approaches the positive equilibrium. Thus after
  choosing \(B_i\) large, the cut data stay in the small
  neighborhood used in case 1 of
  [the long-passage estimates](NEAR_EXTREMAL.md#the-two-boundary-problems)
  for all \(\chi\) sufficiently near 1. The same fixed-cut
  analytic bounds as in the cited argument hold. Indeed the
  general-scale initial value calculation uses the scale \(d\)
  on each end, with leading rapid frequency \(\Omega/d\)
  independent of \(\chi\), where \(\Omega^2=10/3\).
  On the fixed end intervals away from the axis it needs only
  a uniform lower bound on \(q_*\), assured after shrinking the
  neighborhoods. Passing between normalizations at the cuts
  costs bounded powers of \(\chi\). At a nonzero limiting mode
  the cut mode can be divided by its signed initial amplitude
  on a small neighborhood. At its zero use the same divided
  mode as at the affine vertex in the cited argument. The
  terminal chart near \(D\) is unchanged.
* Write \(T\) for the duration of the long passage in
  \(\gamma\)-scaled time and \(\omega=\sqrt{25-35m_+}/2\).
  Use the phase length
  \[
   L_{\rm ph}=\omega T/\gamma
       =(n+1)\pi-\Omega(B_i+B_e)/d+v_0 .
  \]
  The base value of \(v_0\) is bounded by the exact phase test.
  With \(v_0\) near this value and \(\chi\) complex near 1,
  \(\Re T\asymp nd\to\infty,\ |T|\lesssim\Re T\).
  On the segment \(Tu,\ 0\le u\le1\), the angles
  \(L_{\rm ph}u\) have uniformly bounded imaginary parts.
  Thus the weighted contraction with rates measured in \(\Re T\)
  gives uniformly bounded analytic states and scaled mode
  transfer, exactly as in the fixed-cut argument.
* Invert the terminal scalar \(p_e\) condition and the lifted
  phase equation with integer \(n+1\). The first is contractive
  with derivative below \(1/2\) in modulus. For the second,
  after solving the first, the derivative in \(v_0\) is
  \(1+o(1)\) in the transformed angle equation, and bounded away
  from zero at matching in the direct angle equation by the
  uniformly invertible change of angle. The bounded holomorphic
  equations on the smaller neighborhoods therefore have a uniform
  implicit inverse. For real \(\chi\) near 1 the solved phases
  retain the prescribed integer by the continuous lift. Their
  uniqueness among all sufficiently long matches follows from
  [the phase test](NEAR_EXTREMAL.md#phase-transfer-and-the-actual-terminal-condition)
  and its strictly positive phase-length derivative. In that test
  the two real scaled cut times now vary as \(B_i\chi,B_e\chi\),
  in small compact intervals about the chosen constants. The
  same estimates hold uniformly there by the end bounds and
  uniform long-passage estimates.

The only remaining equation, in the notation of (13) of
[the one-sided construction](NEAR_EXTREMAL.md#4-one-long-side),
is
\[
                \mathscr R_n(\chi)=P_i-P(0)=0.
\]
It has the uniform analytic bounds just proved. After subselection
of the cut phase, its real limit is a positive nonvanishing smooth
factor times \(\mathcal F(\mu(\chi),\nu(\chi))\). Indeed (8)
of the long-passage estimates replaces \(P(0)\) by the stable
half-line value with error tending to zero, and the calculation
of [the limiting scalar equation](NEAR_EXTREMAL.md#the-limiting-scalar-equation)
applies at the incoming scaled time \(B_i\chi\). In that calculation
the positive factor comes from the positive derivative in (14)
and propagation of \(u_*'+\mathcal H(u_*)\). Shrink the interval
in \(\chi\) so the limiting incoming orbit stays strictly above
\(u_*=-15/2\) up to the cut, possible because the base pair avoids
\(D\). The unreduced incoming phase has the same large term
\(\Omega B_i/d\) for all these parameters, so subselection suffices
for convergence on the interval. Uniform holomorphic bounds imply
first derivative convergence there on smaller intervals.

By (8)–(9) the limiting derivative at 1 is strictly negative.
Thus the residual is simple and strictly monotone near 1 for all
late indices. Simplicity yields regular projection since \(g\)
and \(\gamma\) have nonzero derivative with respect to each other
at interior levels on the ray. The other data and matching equations
vary analytically with the two ratios for each fixed order.
Any second hit has \(\chi\to1\) with the same limiting left pair
and therefore uses the same matching equations by one-sided
coverage and uniqueness of the terminal and phase solves.
Strict monotonicity excludes it.

Consequently the limiting left pair at bad rays must be \(D\).
Then \(a/\gamma^2\to-5,\ c_*/\gamma^{3/2}\to0\) and
\(\gamma^2/b\to\infty\). This proves (1) and the asserted uniform
complementary regions by contradiction along sequences.

## Replay and scope

Run `python3 -B radial_oscillator.py` with SymPy for the
scaled identities, Wronskians and orientation tests. The compactness,
limiting, and implicit inversion arguments are analytic, outside Lean.
The bad-ray restriction (1) is necessary only. Counts inside that
region, and global connectivity at general angular levels, remain
separate problems.
