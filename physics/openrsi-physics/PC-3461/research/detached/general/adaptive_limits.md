# Adaptive sign throughout an upper angular strip

Use the ordered negative cosmological constant problem, with
\(K_*=32/729\). Choose the **larger inward slope** as the starting
axis of the integral response in [the sign test](README.md), and
allow either orientation at equality. Call this the right axis, so
\(k_R\ge k_L\). In the left data write \(g=G_L,\ p=P_L,\ D=K/(2gp)\).
Use logarithmic jet coordinates \((\log g,\log p,\log D)\), in which
\(d\log K=(1,1,1)\). As in [the opposite-end formula](variation.md#all-three-derivatives-from-one-opposite-end-field)
the right exponent angle for a shot from the left is \(\tau_R\).

**Theorem.** There is a \(K_b<K_*\) such that every regular
non-affine match of **any order** with \(K_b<K<K_*\) satisfies
\[
 W_R\dot I_L<0,\qquad 0<\dot I_J/\dot I_L<1.
\]
Uniformly for these selected orientations as \(K\uparrow K_*\),
\[
 \frac{-W_R d\tau_R}{|W_R d\tau_R|}
          \longrightarrow (1,1,1)/\sqrt3,\qquad
 \frac{\dot I_J}{\dot I_L}\longrightarrow\frac12.                 \tag{1}
\]
Here the covector norm is Euclidean in the three log jets.
The same normal limit holds with \(d\Phi\) on **all** regular stable
shots, for the orientation of [the extreme slope reduction](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).
In particular \((p\partial_p+D\partial_D)\Phi>0\) there after a
possible increase of \(K_b\).

**Corollary.** For every fixed \(c_*>0\), the finite assertions
remain true whenever \(k_R/k_L\ge c_*\), with a cutoff depending
on \(c_*\). Consequently any sequence of sign failures with
\(K\uparrow K_*\) must have starting slope negligible compared
with the opposite slope. The same restriction applies to a
sequence of simultaneous zeros of the two integral derivatives.

The cutoff is existential. No sign claim at arbitrary \(K\), no
global uniqueness of rays and no new connectivity claim follow
from this calculation. This is a written proof using the existing
near-extremal analysis. The [symbolic checks](adaptive_limits.py)
concern local identities only.

## 1. What a bad normal would require

It suffices first to exclude, along a sequence \(K\uparrow K_*\),
any sequence of vectors \(v\) in the left log jets with
\[
              |v|=O(1),\qquad d\log K(v)=1,\qquad
                              d\tau_R(v)=0 .                      \tag{2}
\]
Indeed this proves nonvanishing and convergence of the unoriented
normal lines. Otherwise take the projection of \((1,1,1)\) to the
kernels and normalize its evaluation to one. We fix the orientation
at the end.

Condition (2) gives a regular **linearized** match. By the
[analytic cap coordinates](../../../ADS_SPHERE.md#2-singular-cap-coordinates),
with the axis position and slope free on the right, the regular cap
hypersurface is cut out by its exponent angle, a coordinate. Its
tangent is exactly the space obtained by varying the regular germ.
Transport to any regular interior section preserves that statement.
No assumption that every tangent integrates to an exact family is
needed. At a non-affine match one can also differentiate the
phase condition after division by the initial mode, since this
divisor is nonzero.

Write \(m=(1+\gamma^2)/3,\ K=8m^3(1-m)^2(1-2m)\).
Freeze the real base scale \(d=\gamma\) at the profile under test.
In variations set \(a=\gamma^2/d^2\), with base value 1. Use
\[
 F=\log G,\quad U=\log(G^2P),\quad F_0=\log m,\quad
 U_0=\log(2m^3(1-m)),\quad
 \mu_i=(U_i-U_0)/d^2,\quad \nu_i=(F_i-F_0)/d^{3/2}.
\]
Multiply (2) by \(\partial_a\log K=-(15/2)d^4+O(d^6)\). The
resulting variation, denoted by \(\delta\), must have
\[
          \delta a=1,\qquad
          \delta\mu_L=-5/2+O(d^2),\qquad \delta\nu_L=O(\sqrt d).
                                                                  \tag{3}
\]
Indeed \(d^{-2}\partial_a U_0\to5/2\), and both unscaled left
coordinates vary by \(O(d^4)\).

Here are the common finite-time limits in inward time \(t=d s\),
\(ds=dx/\sqrt Q\), with unit inward slope at the respective axis.
Use \(q=d\sqrt Q,\ u=(U-U_0)/d^2\). For bounded axis data the
limits obey
\[
 \begin{aligned}
 u''&=a u+u^2/5,&u(0)&=\mu_i,&u'(0)&=C_0\nu_i^2,\\
 q''&=(a+2u/5)q,&q(0)&=0,& q'(0)&=1/2 ,
 \end{aligned}                                                    \tag{4}
\]
where \(C_0>0\). Values and first time derivatives converge with
parameter derivatives on compact positive time intervals before
any zero of the limiting \(q\). The divided mode has angle
\(\Omega t/d+\phi_1+o_{C^1}(1)\) there, \(\Omega=\sqrt{10/3}\),
and the signed mode size is a nonzero constant times
\(\nu_i/\sqrt q+o_{C^1}(1)\). The derivatives here are in
\((\mu_i,\nu_i,a)\) at fixed time. These are the
[general-scale limits and divided mode](../../../NEAR_EXTREMAL_LIMIT.md#2-the-inward-problem-at-a-general-small-scale)
and their [variable angular parameter extension](../../../EXTREMAL_SLOPES.md#proof-of-monotonicity-in-the-long-regime),
with \(\chi=\sqrt a\). The leading rotation is independent of \(a\)
precisely because the scale \(d\) has been frozen.

All sequences in question have \(n\to\infty\) by the order bounds.
Pass to a subsequence where \(n\gamma\) is bounded or tends to
infinity.

## 2. Bounded scaled lengths

Here we may take either orientation. In this regime the scaled
deficit of [the bounded strip](../../../BOUNDED_DEFICIT.md) is
bounded. Its coefficient \(b=10/(3(n+3)(n+4)-8)\) is comparable
to \(d^2\), by the lower bound on the scaled deficit there and
\(\log(K_*/K)\sim15d^4/4\). We recall why the two initial data
pairs in (4) are bounded and the limiting total \(t\)-length \(H\)
is finite and positive. In the phase norm of that proof,
\(U-U_0=O(b)\), \(F-F_0=O(b\sqrt{n+3})\) uniformly, including
the \(O(b)\) shift between the reference and upper homogeneous
states. The length in \(s\) is \((\pi+o(1))/\sqrt b\). In
volume normalization \([-1,1]\), \(Q/b\) is comparable to
\(1-x^2\) and the inward slopes are comparable to \(b\).
Hence after rescaling \(q\) at either axis by its slope, \(q\)
is comparable to the distance in \(t\) to the nearer end.
These estimates also hold for sequences tending to the smallest
circle, by the same bounds of that proof or the
[uniform phase chart](../../../PHASE_COORDINATES.md). Thus (4)
applies up to any interior cut from either side. In the left
normalization the limiting \(q\) vanishes simply at \(H\) and
is positive inside.

For clarity about the linearized matching, take a cut at fixed
left \(t\) strictly between 0 and \(H\). On the right vary the
remaining inward time \(t_R\), the two right axis inputs and the
slope ratio. First divide the whole variation by
\(1+|\delta\mu_R|+|\delta\nu_R|\). Matching the two divided
angles gives \(\delta t_R=o(d)\) in this normalization. Indeed
each parameter derivative at a fixed time is \(o(1)\), the two
inward angles add to a fixed multiple of \(\pi\), and the time
derivative of the angle is \(\Omega/d+O(1)\) by the mode matrix
on this compact interval. The slope ratio does not enter the
angles. Matching \(q\) gives a bounded logarithmic variation of
the slope ratio, since both normalized cut values stay positive.

These normalized variations pass to the matching of the
linearized slow data \(u,u',q,q'\) at fixed cut times, since
their time derivatives on compact interior pieces are bounded
by the exact scaled equations. The sign of each right time
derivative is reversed and its \(q\) is multiplied by the
slope ratio. The mode size also matches to first order, with
the prescribed relative sign, as its time derivative is
\(O(1/d)\). If the normalizing divisor tended to infinity,
the limiting left data and \(\delta a\) would all vanish.
Consequently the right variations of \(u,u'\) vanish at the
cut and by uniqueness back to the right axis. The right \(q\)
in common normalization then has zero variation as well, forcing
the slope variation to vanish by its initial derivative. The
mode size gives zero variation of \(\nu_R\), even at a zero
limiting amplitude. Together with \(\delta\mu_R=0\) this
contradicts the normalization. We can thus pass to a limit
using (3) itself, with the total time fixed to first order.

Put \(w=u+5a/2\), so \(w''=w^2/5-5a^2/4\). Let \(Y=\delta w\)
and \(Z=\delta q\), in the common unit-left normalization.
Equations (3) and (4) give on the entire limiting interval
\[
 Y''-\tfrac25 wY=-5/2,\qquad
 Z''-\tfrac25 wZ=\tfrac25 qY .
\]
All four initial data are zero. Also \(Z(H)=0\) by the regular
right match at fixed limiting time. But
\[
 (qY'-q'Y)'=-5q/2<0
\]
inside, so \(Y/q\) decreases strictly from zero. Then
\((qZ'-q'Z)'=2q^2Y/5<0\) inside, contradicting zero Wronskian
at both ends. This excludes (2).

## 3. One long side

For \(n\gamma\to\infty\) use the
[limiting alternatives](../../../NEAR_EXTREMAL_LIMIT.md#4-the-deep-interior).
Both limiting axis pairs are on
\(C_0\nu^2=-\mu\sqrt{1+2\mu/15}\), \(-15/2\le\mu\le0\).
Call \((-15/2,0)\) the double end. If only one pair tends there,
it is the right one by the
[slope asymptotic](../../../EXTREMAL_SLOPES.md#1-one-long-side)
and \(k_R\ge k_L\).

Away from the double end the limiting equation in the left data
is, up to a smooth nonvanishing factor,
\[
       C_0\nu_L^2+\mathcal H_a(\mu_L)=0,\qquad
       \mathcal H_a(u)=u\sqrt{a+2u/15}.                           \tag{5}
\]
Here convergence of the scalar matching test includes derivatives
in \(a\). In detail, use the
[one-sided reduction](../../../NEAR_EXTREMAL.md#4-one-long-side)
with fixed end cuts in scaled time \(t=d\,s\) and with the
long segment in time \(\gamma s\). Its terminal scalar
equation and phase equation have invertible derivatives in the
solved variables. Thus their linearizations must also be solved
by any regular linearized match. Keep the phase length as unknown
as in [the complex parameter estimate](../../../EXTREMAL_SLOPES.md#proof-of-monotonicity-in-the-long-regime).
The proof there uses only bounded end data and the small incoming
neighborhood at the fixed positive cut. Both hold around each
point off the double end by choosing that cut sufficiently late.
The normalized scalar residual is therefore bounded holomorphically
on fixed neighborhoods of \(a,\mu_L,\nu_L\), adjoining zero
amplitude by the divided mode. For real nearby \(a\), rescaling
the one-sided argument to \(\gamma=d\sqrt a\) gives (4) in
the frozen time and the decaying relation \(u'+\mathcal H_a(u)=0\)
near the incoming cut. Propagating to the initial axis multiplies
the residual by a positive factor since
\((u'+\mathcal H_a(u))'=\mathcal H_a'(u)(u'+\mathcal H_a(u))\).
The implicit scalar factor at the cut is bounded away from zero,
as in the proof of (14) there. This gives (5) with first derivatives
by the uniform holomorphic bounds and real differences. Equivalently
the limiting zero graph alone suffices here, with the uniform
transverse derivative from that proof.

Along (3) the limiting derivative of the left side of (5) is
\[
   \left.(\partial_a-\tfrac52\partial_\mu)
                    \mathcal H_a(\mu)\right|_{a=1}
            =-\frac{5}{2\sqrt{1+2\mu/15}} .
\]
It cannot vanish. This excludes (2) also in this case.

## 4. Two long sides and the derivative to be controlled

Both limiting ends now equal the double end. Use
[the two-wing construction](../../../NEAR_EXTREMAL.md#5-two-long-sides)
and [its derivative bounds](../../../EXTREMAL_SLOPES.md#3-first-derivatives-of-the-matching-data).
Time runs outwards from the deep crossing \(R=2q'/q=0\),
\(q=1\). In §§4–6 the base scale is \(d=\gamma\) and \(K\)
is fixed. In this part write \(P=u'\), distinct from the metric
function. The initial mode is
\(\Gamma(0)=z(\cos\eta,-\Omega\sin\eta)\), with
\(\eta_L=-\theta,\ \eta_R=\theta\). The lengths to the two
terminal cuts are \(T_i\to\infty\). Put
\[
 E_i=e^{-T_i},\quad \epsilon^2=\max(E_L,E_R),\quad
 z=\epsilon Z_0,\qquad \omega=\sqrt{25-35m}/2 .
\]
Here \(Z_0\asymp1\). For each side write \(T=T^0+d v\),
where \(T^0\) is the base length. The angle equations and
\(P_L(0)+P_R(0)=0\) are regular in the unknowns \(v_L,v_R,Z_0\)
after dividing the last equation by \(\epsilon^2\). In particular
every linearized match at fixed \(a\) is a multiple of the
\(\theta\) tangent. This follows directly by linearizing the
contractive boundary problems, terminal inverses and three
equations. The crossing is transverse, and the scale of \(q\)
is fixed there. By [the slope derivative proof](../../../EXTREMAL_SLOPES.md#4-monotonicity-on-the-two-sided-charts),
total derivatives along the match at fixed \(K\) satisfy
\[
 T_{L,\theta}=d/\omega+o(d),\qquad T_{R,\theta}=-d/\omega+o(d),
 \qquad z_\theta=O(dz).                                          \tag{6}
\]
The formula for the slope has \(\log k_i=T_i+C+o(1)\)
with the **same** constant on both sides, by the terminal limit
of \(q(T)e^{-T}\) and the same unit end at the cut.
Consequently \(E_R/E_L\le1+o(1)\), so \(E_L\asymp\epsilon^2\).

We will prove
\[
 \mu_{L,\theta}=O(d\epsilon^4),\qquad
                   |\nu_{L,\theta}|\asymp d\epsilon^2 .          \tag{7}
\]
For the first bound evaluate [the conserved flux](../../../ADS_ENDPOINTS.md#1-flux-on-an-outward-segment)
at the crossing in the outward direction. With \(f=(F-F_0)/d^2\)
and \(V=F_s/d^2\) this gives
\[
 k_L\mu_{L,\theta}
 =2P_\theta+6d(V-dP/2)(f-u/2)_\theta+\tfrac12 d^2 P u_\theta .
\]
Here \(P=O(\epsilon^2),\ P_\theta=O(d\epsilon^2)\) by
[the initial pressure bounds](../../../EXTREMAL_SLOPES.md#3-first-derivatives-of-the-matching-data)
and (6), and \(f,u,V\) and their derivatives are \(O(\epsilon)\)
by the analytic coordinate inverse. Thus \(k_L\asymp1/E_L\)
gives the first claim.

The second bound needs the leading terms at scale \(d\).
A bare \(o(1)\) estimate on differentiated transfer errors
would be insufficient. We supply the details in §§5–6.

## 5. The derivative of the central radius

On one wing, with the scalar terminal condition and signed radius
imposed, write
\[
 P(0)=S_d(0,z e_\eta)+e^{-T}c,\qquad
 e_\eta=(\cos\eta,-\Omega\sin\eta).
\]
Here \(P=S_d(R,\Gamma)\) is the stable graph in **scaled** variables
for incoming \(R\) along the central reference \(2\tanh t\) and
up to a neighborhood of 2. It exists by the same forward and
backward contraction on the half-line. In particular the
[weighted bounds](../../../NEAR_EXTREMAL.md#the-two-boundary-problems)
give \(S_d=O(|\Gamma|^2)\), uniformly with derivatives in \(R\).
We need
\[
 \begin{split}
 &c\to-A<0,\qquad c_\theta=o(d),\\
 &\left.\partial_\theta\right|_z
    \{S_d(0,z e_\theta)+S_d(0,z e_{-\theta})\}=o(dz^2).            \tag{8}
 \end{split}
\]
In the first line the derivative is total, as in (6). The same
\(A\) is used on both sides.

### Transport of the difference from the stable graph

We detail why the error coefficient can be differentiated at the
smaller scale in (8). Write \(B_R,B_\Gamma\) for the right sides
of the \(R,\Gamma\) equations and put
\(\mathcal Z=3V^2-3dPV+d^2P^2\). By graph invariance
\[
 (P-S_d)'=(R/2+\mathcal E)(P-S_d),\qquad
 \mathcal E=-\int_0^1\partial_P
  (\mathcal Z+S_{d,R} B_R+S_{d,\Gamma} B_\Gamma)
                   (R,S_d+b(P-S_d),\Gamma)\,db .
\]
The derivative removes the large rotation in \(B_\Gamma\).
With \(p_e=P(T)\) we have exactly
\[
 c=(p_e-S_d(R(T),\Gamma(T)))\,\frac{e^T}{\cosh T}
       \exp\left[-J_T-\int_0^T\mathcal E\,dt\right],\qquad
 J_T=\tfrac12\int_0^T(R-2\tanh t)\,dt .                           \tag{9}
\]

First keep \(p_e\) prescribed. We claim \(\partial_\eta c,\partial_v c
=O(d)\) on a small **fixed** disk in \(z\). To verify this, use
the [uniform averaging comparison](../../../EXTREMAL_SLOPES.md#2-averaging-with-uniform-errors-in-the-two-wing-problem).
Denote the averaged stable graph by \(\bar S(R,|\xi|^2)\) in
\(\xi=(\Gamma_1,\Gamma_2/\Omega)\). In analytic formulas the square
uses the sum of squares. On the indicated compact range of \(R\)
\[
 S_d(R,\Gamma)=\bar S(R,|\xi|^2)+O(d|\Gamma|^2).
\]
Indeed take the infinite-interval version of the comparison,
or prescribe \(p_e=0\) and take the limit of its initial \(P\).
For starting \(R\) in a small neighborhood of each reference
value the same proof uses
\(q_c(t)=\cosh t+(R/2)\sinh t,\ R_c(t)=2q_c'/q_c\).
The kernels have the same bounds, since
\(|q_c|\asymp e^t,\ |R_c-2|+|R_c'|\lesssim e^{-2t}\)
also for small complex neighborhoods. Thus the integration by
parts and contraction apply with unchanged orders of error.
The estimate is uniform on fixed small complex disks. Vanishing
to second order at zero supplies the factor \(|\Gamma|^2\)
by Cauchy bounds, also for one \(R\) derivative. The averaged
graph is rotationally invariant by its equations.

At \(d=0\) in the scaled coordinate inverse,
\[
 V=-\Gamma_2/\Omega^2,\quad
 u=\mathcal U(RP-\beta|\xi|^2),\quad
 f=2u/5-\Gamma_1/\Omega^2,\qquad
 2\mathcal U(x)+2\mathcal U(x)^2/5=x,\quad\beta=3/\Omega^2 .
\]
Use the small root for \(\mathcal U\). Hence
\(\partial_P\mathcal Z=O(d)(|P|+|\Gamma|)\),
\(\partial_P B_\Gamma=O(d|\Gamma|)\), and the leading
\(\partial_P B_R\) is the \(P\) derivative of
\(4\mathcal U(RP-\beta|\xi|^2)/5\). The linear term in
\(\Gamma_1\) disappears. Thus \(\mathcal E\) equals its
rotationally invariant averaged expression up to
\(O(d)(|P|+|\Gamma|)\), by the graph estimate and the
[analytic state equations](../../../NEAR_EXTREMAL.md#3-uniform-estimates-through-a-long-interval).
The averaged expression is \(O(|\xi|^2)\) with bounded analytic
coefficients.

Insert these estimates into (9). The integral of the error is
\(O(d)\) by the weighted bounds. Replacing \(R,P,|\xi|^2\)
in the averaged expression by the averaged trajectory costs
another \(O(d)\) in the integral by comparison (5) of the cited
averaging proof. The weights \(h_R,h_P,h_Y\) there have uniformly
bounded integrals. The same comparison at \(T\) and for \(J_T\)
now gives \(c=c_{\rm av}+O(d)\) on the complex neighborhoods of
\(z,\eta,p_e,v\), with \(c_{\rm av}\) independent of \(\eta\).
The averaged system allows a fixed complex additive length change,
so \(\partial_v c_{\rm av}=O(d)\). Cauchy estimates prove the claim.
All these comparisons involve the graph only near a real compact
interval in \(R\). The perturbed complex paths stay in this
neighborhood by contraction and the bounded imaginary length
shift \(O(d)\).

At \(z=0\) the scalar problem has no phase and allows a fixed
additive length change as well. Formula (9) has a length-independent
limit there as \(T\to\infty,\ d\to0\), with \(p_e\) converging.
Indeed \(\int\mathcal E=O(d)\) and \(J_T\) has the outgoing
scalar limit. The derivative in \(T\) tends to zero by differences
and the uniform second derivative bound. Consequently
\(\partial_v c=o(d)\) at zero. The fixed disk in \(z\) now gives
both derivatives \(o(d)\) as \(z\to0\) by Cauchy estimates.
In (6) the solved \(p_e\) has total derivative \(o(d)\) by
[the terminal contraction](../../../EXTREMAL_SLOPES.md#3-first-derivatives-of-the-matching-data),
and \(z_\theta=O(dz)\). Since \(c\) has uniformly bounded
\(z,p_e\) derivatives, (9) proves the first line of (8), with
the negative limiting coefficient from
[the scalar size estimate](../../../NEAR_EXTREMAL.md#the-scalar-size-estimate).

### The quadratic part of the stable graph

The fixed-disk estimate comparing \(S_d\) to the averaged graph
makes the angular derivative of its cubic and higher terms
\(O(dz^3)\). Its exact quadratic coefficient at \(R=0\) equals
\(I_d(\eta)\) of that scalar size estimate, by integrating
\((P/q)'=-\mathcal Z/q\) to infinity and using \(P=O(z^2)\).
The first-order angular terms cancel between the opposite
initial angles. Here is a direct calculation that will also
control the terminal amplitude.

Put \(C=\sqrt{10m},\ \lambda=C/d,\ (x,y)=(\Gamma_1,\Gamma_2/C)\)
for the linear mode starting with \(e_\eta\) on \(P=\Gamma=0\),
\(q=\cosh t,\ R=2\tanh t\). Then
\[
 x'=Rx+\lambda y,\qquad y'=-\lambda x-3Ry/2 .
\]
The corrected quadratic form satisfies
\[
 \big[q(x^2+y^2+5Rxy/(2\lambda))\big]'
                   =5qR'xy/(2\lambda).                           \tag{10}
\]
The integral of \(qR'xy\) up to any time is \(O(d)\).
For example differentiate \(q(x^2-y^2)\), whose derivative
is \(4\lambda qxy+(5R/2)q(x^2+y^2)\), and integrate by parts.
Use boundedness of \(q(x^2+y^2)\) from the propagator bound
and integrability of \(R',R''\). The initial corrected form is
\(1+O(d^2)\), since \(C=\Omega+O(d^2)\). The same integration
by parts bounds \(\int Rxy/q=O(d)\). Now
\[
 \int_0^\infty\frac{y^2}{q}\,dt
 =\tfrac12-\frac{x(0)y(0)}{2\lambda}+O(d^2),
\]
using \((xy)'=\lambda(y^2-x^2)-Rxy/2\), (10), and
\(\int_0^\infty q^{-2}=1\). The linear variation of \(V\) here
is \(-(Cy+2dRx)/(4-2m)\) by the
[state inverse](../../../EFFECTIVE_TRANSFER.md#2-uniform-coordinates-on-the-energy-shell).
We obtain
\[
 I_d(\eta)=\frac{3C^2}{2(4-2m)^2}
                (1-x(0)y(0)/\lambda)+O(d^2).
\]
All errors have the same bound after an angle derivative by
linearity and the quadratic expressions. The displayed correction
is odd in \(\eta\), proving the second line of (8).

Summing the two pressures and differentiating zero, (6) and (8)
therefore give
\[
 \frac{z_\theta}{z}=
 -\frac{d}{2\omega}\frac{E_L-E_R}{E_L+E_R}+o(d).                 \tag{11}
\]
Indeed the stable sum divided by \(z^2\) tends to a positive
constant, and its radial derivative times \(z\) is twice the
sum up to \(O(z^3)\).

## 6. Transmission to the left jet

Write \(A_T=e^{T/2}|\Gamma(T)/z|_\Omega\), where
\(|(x,w)|_\Omega^2=x^2+w^2/\Omega^2\). On the matched wing we
claim
\[
                         (A_T)_\theta=o(d).                       \tag{12}
\]
The existing [derivative bounds](../../../EXTREMAL_SLOPES.md#3-first-derivatives-of-the-matching-data)
give \(O(d)\) for the partials in \(\eta,v\) on a fixed disk
in \(z\), at prescribed \(p_e\). Hence one can compute these
two partials at \(z=0\) with error \(O(dz)\). The other terms in
the total derivative contribute \(o(d)\) by the bounded partials
in \(z,p_e\), (6) and the terminal contraction.

At \(z=0\) use (10) on the scalar trajectory ending at the
prescribed \(p_e\), writing \(x,y\) for its divided mode.
The equations for \(x',y'\) now have respectively the extra terms
\[
 -dVx,\qquad -10(G-m)x/(Cd).
\]
Here \(V=O(dP),\ G-m=O(d^2P)\) on this scalar trajectory
by the state inverse. Also \(P,P'=O(e^{t-T})\),
\(R'=O(e^{-2t}+e^{t-T})\) and the same bound holds for \(R''\),
by the scalar equations and the weighted estimates. Consequently
the integrated version of (10) still gives
\[
        q(T)(x^2+y^2+5Rxy/(2\lambda))(T)=1+O(d^2).
\]
In fact the only extra term of order \(d\) in its derivative
is \(-20(G-m)qxy/(Cd)\). Its integral is \(O(d^2)\) by the
same integration by parts since \((G-m)/d^2\) and its derivative
are \(O(e^{t-T})\). All estimates also hold for bounded complex
\(\eta,v\) near the real base by integrating on the rescaled
segment with imaginary rotation bounded. Thus the error is
\(O(d^2)\) in first partials in \(\eta,v\).

In the combination \(\eta_\theta\partial_\eta+v_\theta\partial_v\)
the outgoing divided angle has derivative \(o(1)\) by
[the leading transfer (8)](../../../EXTREMAL_SLOPES.md#3-first-derivatives-of-the-matching-data)
and \(\eta_\theta+\omega v_\theta=o(1)\) from (6). The signed
quadratic correction \(xy/(x^2+y^2)\) is a smooth function of
this angle, so its derivative is also \(o(1)\).
The scalar factors \(e^{-T}q(T)\) and \(R(T)\) have derivative
\(o(d)\) by the same cited estimates. Since \(C/\Omega=1+O(d^2)\)
we conclude (12).

Let \(z_e\) be the signed terminal radius on the left. Its modulus
is \(z e^{-T_L/2} A_{T_L}\asymp\epsilon^2\), so (6), (11), (12)
give
\[
 \partial_\theta\log |z_e|
       =-\frac{d}{\omega}\frac{E_L}{E_L+E_R}+o(d).                \tag{13}
\]
This is the step using selection of the axis. The coefficient in
(13) stays separated from zero for the left jet when \(k_R\ge k_L\).

At the fixed end cut, \(z_e\) is the signed size of the regular
mode in the left end data. It is analytic in \(\mu_L,\nu_L\),
up to a locally constant sign. Its derivatives are bounded, and
the \(\nu_L\) derivative is bounded away from zero by the
[regular end inverse](../../../NEAR_EXTREMAL.md#2-the-terminal-surface-at-fixed-time-from-an-axis).
Using the first estimate of (7) in the derivative of this relation
proves the second.

## 7. Moving the angular constant in the two-wing chart

In the chart with \(\theta\) fixed the remaining estimates needed
at \(a=1\) are
\[
       \partial_a\mu_L=-15/2+o(1),\qquad
       \partial_a\nu_L=o(1).                                     \tag{14}
\]
Here is the uniformity argument when the two lengths have
arbitrarily different growth rates.

Use the same frozen end cut times \(B/d\) in \(s\) on both sides,
and use time \(\gamma s\) with the actual varying \(\gamma\) on
the wings. At each end the state conversion uses powers of
\(\sqrt a\) as in §3. Take the phase lengths
\(L_i=\omega T_i/\gamma\) as solved variables, within fixed small
complex disks of their base values. Keep the real base \(\epsilon\)
and take \(Z_0=z/\epsilon\) as the other solved variable. Let
\(T_*=\min_i T_i^0\to\infty\), and restrict
\[
                       |a-1|\le c/(1+T_*)
\]
for a sufficiently small constant \(c\). Then
\(\Re T_i\ge (1-O(c/(1+T_*)))T_i^0-O(d)\), so
\(e^{-\Re T_i}\lesssim\epsilon^2\) on **both** wings.
No bound for \(|a-1|\max T_i^0\) is needed.

For detail, on each rescaled segment \(t=T_i y,\ 0\le y\le1\),
the imaginary part of \(L_i y\) stays bounded and
\(|T_i|/\Re T_i\) is bounded. Also \(|\cosh t|\asymp e^{\Re t}\)
since the imaginary part is small for bounded \(\Re t\), and
\(|2\tanh t-2|\lesssim e^{-2\Re t}\).
The [complex phase-length argument](../../../EXTREMAL_SLOPES.md#proof-of-monotonicity-in-the-long-regime)
therefore works for the central reference \(2\tanh t\) as well.
The mode kernel after removing the scalar decay has bounded
norm and inverse by the integrable perturbation of the constant
rotation. The scalar kernels use \(\cosh t\) with the indicated
bounds. Thus the contractions and weighted estimates of the
[two-wing problem](../../../NEAR_EXTREMAL.md#the-two-boundary-problems)
hold with the exponential weights at \(\Re t,\Re T_i\).
In particular the three residuals of §4, with the last one
divided by \(\epsilon^2\), are bounded holomorphically on
these neighborhoods. In the local phase residuals the scalar
exponential in the transfer is canceled before taking angles.
The scalar terminal inversions and the three-equation inverse
at the real base have uniformly bounded derivatives in the
solved variables by §4. The analytic implicit function theorem
in the scaled variables, shrinking \(c\) and the fixed disks
if necessary, preserves the estimates on the solved chart.

At the outer cut the difference in \(R(T_i)\) from the outgoing
affine trajectory with the same terminal \(p_e\) is
\(O(e^{-\Re T_i/2})\). This is the
[outgoing comparison](../../../EFFECTIVE_TRANSFER.md#5-the-outgoing-affine-comparison)
with the same real-part weights. Explicitly the affine solution
has deviations \(O(|p_e|e^{\Re(t-T_i)})\) and zero mode.
Subtracting it in the contraction gives the reference mismatch
\(O(|p_e|e^{-2\Re t+\Re(t-T_i)})\), the known mode bound
\(O(|z|e^{-\Re t/2})\) and exponentially damped initial \(R\)
mismatch. In the weight \(e^{-\Re t/2}\) both scalar convolution
kernels are integrable, so the small Lipschitz terms are absorbed
as in that comparison, taking \(B\) sufficiently large.
The signed terminal mode is \(O(|z|e^{-\Re T_i/2})\). By the
terminal scalar contraction and regular end inverse, the left
jets in frozen coordinates therefore differ by \(O(\epsilon)\)
from those of the exact affine double end at the varying \(a\).
This comparison end is the exact solution
\(g_D=1-2m,\ p_D=(1-m)^2\), which matches the outgoing affine
trajectory at the chosen cut. All estimates hold on the complex
disk above. Cauchy bounds give \(O((1+T_*)\epsilon)=o(1)\)
for the error in the two \(a\) derivatives. The double-end data
have
\[
 \frac{\log(g_D^2p_D)-U_0}{d^2}=-15a/2+O(d^2),\qquad
 \frac{\log g_D-F_0}{d^{3/2}}=O(\sqrt d)
\]
with the same derivative orders, proving (14).

Now subtract the \(a\) tangent at fixed \(\theta\) from a
putative linearized match (3). This gives a fixed-\(K\) match
with left variations \(5+o(1),o(1)\). It must be a multiple of
the \(\theta\) tangent. This contradicts (7), completing the
exclusion of (2).

## 8. Orienting the normal and passing to stable shots

We have proved convergence of the unoriented normal line to that
of \(d\log K\). In particular its evaluations on the pure log
\(p,D\) directions are nonzero with the same sign sufficiently
near \(K_*\). Their ratio tends uniformly to one. By the
[opposite-end identity](variation.md#all-three-derivatives-from-one-opposite-end-field)
the ratio of the \(D\) evaluation to their sum is
\(\dot I_J/\dot I_L\).

For bounded \(n\gamma\) the exclusion applied to both orientations.
Take a fixed sufficiently large bounded scaled deficit strip
containing the sequence. Its [disk theorem](../../../BOUNDED_DEFICIT.md#5-the-complete-family-on-a-bounded-strip)
connects each non-affine point to a first affine contact without
leaving the strip. Along that path the response cannot vanish
before contact, and the [local sign theorem](jacobi_sign.md)
fixes the desired sign.

For \(n\gamma\to\infty\), at the given level the
[two-extrema theorem](../../../EXTREMAL_SLOPES.md#5-all-orders-sufficiently-near-the-upper-bound)
makes \(k_R\ge k_L\) a closed connected arc of the fiber circle.
It contains the positive-ratio affine resonance, since \(K<K_n\)
and the two affine ratios are nonzero and opposite. From any
selected profile one can approach that resonance along the arc
with no intervening affine point. The same local sign theorem
therefore orients the whole selected arc. These sequential
arguments prove (1) and the existence of a single upper strip.

For the corollary one need only treat \(0<c_*<1\). In §3 a
double end on the left with an ordinary right limit still forces
\(k_R/k_L\to0\), so it is excluded. In §4 use
\(E_R/E_L\le (1+o(1))/c_*\). This retains \(E_L\asymp\epsilon^2\)
and the strict lower bound in (13). The orientation argument
works on the enlarged arc \(k_R/k_L\ge c_*\) since the negative
log-ratio affine intersection has \(k_R/k_L\to0\) in this long
regime by the same slope asymptotic. This proves the corollary.

Finally the [stable reduction](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
approximates each nonconstant stable shot by selected finite
profiles at its own fixed \(K\), with oriented unit normals
converging to its stable unit normal. Along any sequence
\(K\uparrow K_*\) choose the finite orders separately to make
these errors tend to zero. Equation (1) proves the same normal
limit on the stable section. At the constant shot this follows
directly from its derivative
\((6m-2)d\log(g^2p)+dK/(gp^2)\) up to a positive factor.
Thus the stable sign holds on the entire upper strip after
shrinking it if necessary. The remaining stable test concerns
levels bounded away from \(K_*\), including the small-\(K\) limit.

To replay the algebra checks, run from the project root with
SymPy and assertions enabled.

~~~sh
python3 -B research/detached/general/adaptive_limits.py
~~~
