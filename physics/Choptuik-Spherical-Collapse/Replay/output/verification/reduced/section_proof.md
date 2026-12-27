# Exact gauges and the signed physical section

[Checker](section_proof.py) · [Reconstructed jets](section_proof.json) ·
[Tests](../../../tests/test_reduced_section_proof.py) ·
[Operator argument](operator_transfer.md) · [Core graph](continuum_proof.md#4-linear-evolution-gauges-and-the-core-graph)

This proves the section transfer in §§4–6 of the operator argument. The
two gauge identities in §1 below require only a regular oriented echo and
its variational equation. The scalar overlap uses the dominant line. The
local graph also requires the three-dimensional exterior spectral count
and the sequence graph in moving labels. It gives a local characterization
by retention and convergence in the same physical \(C^2\) collar.
The neighbourhood size is existential. No inference about global
dispersion or trapping enters this argument.

We use equations (1)–(2) in [the operator argument](operator_transfer.md)
and their local existence and uniqueness on regular slabs. The
[RT geometry](rt_geometry.md) and [phase estimates](phase_source.md)
give the background. Write \(s\) for log radius, \(t\) for optical time,
\(L=2\pi,\ ds/dt=c,\ T=\int_0^L c\,dt,\ \rho=e^{-\nu L}\).
Label \(x=0\) is the generator, \(x=1\) the axis, \(y=Y(t,x)\) and
\(J=-Y_x\). On the background, \(t=0\) means the exact rising turn.
Let \(f=w_*(0,\cdot)\). The signed half-return includes **one**
scalar reversal, so \(-w_*(T,\cdot)=f\). Denote the signed fixed-duration
physical linear evolution by \(P_*\), conjugate to the anchored operator
\(A\) via \(\mathcal J u=J(0,\cdot)^2u(Y(0,\cdot))\).

## 1. Finite changes of generator and the linear section

Let \(r(s)\) be the position of another incoming ray in the current
generator unit. It satisfies \(r'=r-b(s,r)\). On the overlap where
\(r>0\), set \(B=b(s,r)>0\) and change coordinates by
\[
 \widehat s=s+\log(r(0)/r),\qquad
 \widehat y=y/r,\qquad \widehat w(\widehat s,\widehat y)=r w(s,y).
\]
This is the log radius of that ray relative to its own initial radius,
with \(d\widehat s/ds=B/r\). Direct substitution in the radial integrals
gives
\[
 \widehat n=rn,\quad \widehat g=g,\quad
 \widehat G=G/B,\quad \widehat b=b/B,\quad
 \widehat b_{\widehat y}=r b_y/B,\quad \widehat R=r^2 R/B .
\]
For example the new normalizing average is the old \(\bar g(r)\).
On any characteristic \(d\widehat y/d\widehat s=\widehat y-\widehat b\).
Writing \(D_s=\partial_s+(y-b)\partial_y\), one obtains
\[
 \frac rB(r'w+rD_sw)
   =(2\widehat b_{\widehat y}-1)\widehat w+\widehat R .
\]
These identities apply to **any** regular profile. They justify
identifying different launches at a common turn, including whole
characteristic intervals up to the outer ray of their overlap.
All radial integrals use the part inward from their evaluation point.
The two normalizing averages are precisely accounted for by the factor
\(B\). Scalar reversal commutes with the change.

Define
\[
 a(y)=\partial_s w_*(0,y),\qquad v_b(y)=f(y)+yf'(y).
\]
A time translation in the autonomous radius equation gives \(P_*a=a\).
For \(r(0)=1+\varepsilon\), the initial variation is \(v_b\).
At \(\varepsilon=0\), \(r\equiv1\). Its variation \(\lambda(s)\)
at the same \(s\) solves \(\lambda'=(1-b_y(s,1))\lambda,\ \lambda(0)=1\).
The background backward foot from \(T\) to zero is
\[
 B_*(y)=Y_0(\rho Y_0^{-1}(y)),\qquad Y_0=Y(0,\cdot).
\]
Here \(Y(L,\cdot)=Y_0\), with the signed wave restored. Because
\(Y_0(0)=1\), \(B_*'(1)=\rho\) and \(\lambda(T)=\rho^{-1}\).
The regular collar in §4 allows a two-sided change. Differentiating
\(\widehat s=T\) gives \(\delta s=\rho^{-1}-1\), and the shift of \(s\)
makes no further change in \(r\) since \(r'=0\) on the base. Thus
\[
 P_*v_b=\rho^{-1}v_b+(\rho^{-1}-1)a,\qquad
 P_*(v_b+a)=\rho^{-1}(v_b+a).
 \tag{1}
\]
Both calculations differentiate smooth families of actual solutions.
Uniqueness for the linear equation identifies their derivatives.

At a turn \(n(0)=w(0)/2=0\), \(b_y(0)=0\), so (1) of the operator
argument yields
\[
 a(0)=b(0)f'(0)>0,\qquad a'(0)=b(0)f''(0)-2f'(0),\qquad
 v_b(0)=0,\quad v_b'(0)=2f'(0).
\]
The sign follows from the rising turn and \(b(0)>0\). Consequently the
section \(w(0)=0,\ w'(0)=f'(0)\) has the following projection on
variations, along the independent gauge vectors,
\[
 P_t g=g-a\,g(0)/a(0),\qquad
 P_s g=P_t g-v_b\,(P_tg)'(0)/(2f'(0)).
 \tag{2}
\]
Indeed if \(g\) is the signed fixed endpoint variation, moving to the
zero costs \(\delta s=-g(0)/a(0)\). For the signed profile \(W\) at this
zero the unique nearby positive conversion to slope units is
\[
 l=\sqrt{f'(0)/W'(0)},\qquad W\mapsto l W(l\,\cdot).
 \tag{3}
\]
The physical derivative scales by \(l^2\), and \(l'_{\rm variation}
=-(P_tg)'(0)/(2f'(0))\). In a unit \(r\) times larger, \(W\) becomes
\(rW(r\,\cdot)\) and \(l\) becomes \(l/r\), so the resulting profile
is identical. The new log-length decrement is \(s-\log l\) when the
launch ray was in initial slope units. Formula (2) annihilates both
gauges, is the identity on section tangents and satisfies \(P_s^2=P_s\).
On the core the signed section derivative on smooth variations is
\(P_sP_*\). Section §5 below gives the derivative interpretation with
one derivative lost. The formulas make no assumption of a differentiable
nonlinear return from \(C^2\) to itself.

## 2. Reconstructing the section direction

For the [actual dyadic trial](../../../plan/centre_cone/results/bondi_stage4_refined_mode.json)
of the [physical family](../../../plan/centre_cone/bondi_stage4_smooth_family.md#initial-cone)
put \(W_1=2N_1+yN_1'\) and \(Z=P_s W_1=W_1-c_a a-c_b v_b\).
The checker reads the \(193\) signed integers \(n_j\) directly. The two
jets are exactly
\[
 W_1(0)=2^{1-160}\sum_j(-1)^j n_j,\qquad
 W_1'(0)=-6\cdot 2^{-160}\sum_j(-1)^j j^2 n_j.
\]
For the remaining jets the checker starts with the original RT dyadics,
the joint error \(\epsilon=2^{-277}\), and the enclosed optical phase
\(\phi\). It computes a separate radial integral without using
the polynomial trial pullback. Put
\[
 \widehat\omega_i(x)=\omega_i^-\left(\phi-\log(1+x)/\nu,(x-1)/(1+x)\right),
 \quad h(x)=\frac{\widehat\omega_2(x)}{\nu(1+x)},\quad I=\int_0^1 h(x)\,dx .
\]
The exact background formulas give \(Y_0=(1-x)\exp(-\int_0^x h)\),
\(J_0=J(0,0)=1+h(0),\ J_1=J(0,1)=e^{-I}\) and
\(D=J_x(0,1)/J_1=-2h(1)\). Here and below \(J_0,J_1\) denote
endpoint **values**. The clock is
\(c=\nu-\omega_2^-(\phi,+1)\), which uses the opposite reflection to
\(h(0)\). The axis normalization gives \(b(0)=\nu J_1/c\).

For \(u=\log(1+x)\), the radial argument is \(1-2e^{-u}\). In each
time mode \(m\), evaluate the integer polynomial
\(\sum_{n<256}c_n\,2^{650}v_{mn}T_n(1-2z)\) using exact Clenshaw
recursion, \(c_n=2-\delta_{n0}\). The moment of \(z^k\), \(z=e^{-u}\),
including the mode's time drift but before the factor
\(c_m e^{im\phi/2}/(2^{650}\nu)\), is
\[
 \int_0^{\log2} e^{-u(k+im/(2\nu))}\,du
 =\frac{1-2^{-k}e^{-im\log2/(2\nu)}}{k+im/(2\nu)}
\]
with the simultaneous zero evaluated as \(\log2\). Take the real part
after applying the complex coefficients and phase. To avoid dependency
loss in these cancelling moments, evaluate at midpoint phase and scale.
The checker bounds each deviation by \(10^{-55}\). Since
\(\nu>.16,\ u\le\log2\), the time argument changes by at most
\(45\cdot10^{-55}\). The field 2 reference norm is below 3 by the
integer weighted sum, so its real time derivative costs at most 192,
also for the truncation. The change in \(1/\nu\) is at most
\(40\cdot10^{-55}\). Together these cost less than \(10^{-50}\)
in \(I\). Add \(7(3(4/5)^{256}+\epsilon)\) for the real spatial tail
and true correction. All moment operations after the integer step use
1024-bit Arb.

At \(x=1\), \(\widehat\omega_4=0\) by the true turn. Write \(d_1,d_2\)
for its first and second \(x\) derivatives. Use every finite mode with
\(T_n(0)=\cos(n\pi/2),\ T_n'(0)=n\sin(n\pi/2),\
T_n''(0)=-n^2 T_n(0)\). The first derivatives of the two arguments are
\((-1/(2\nu),1/2)\) and the second derivatives are \((1/(4\nu),-1/2)\).
Cauchy on time and radial disks of radius .01 about this real axis point
costs at most \(100\epsilon\) per first derivative and
\(20000\epsilon\) per second derivative, including mixed derivatives.
Both disks fit in the joint [analytic domain](rt_geometry.md).
The chain rule therefore costs less than \(10^6\epsilon\) per jet.
Using \(n=-\widehat\omega_4/(\sqrt2\nu(1+x)J)\),
\(\partial_y=-J^{-1}\partial_x\), \(f=2n+yn_y\), we find
\[
 f'(0)=3n_y(0)=\frac{3d_1}{2\sqrt2\nu J_1^2},\qquad
 f''(0)=4n_{yy}(0)=
 -\frac{2(d_2-(1+3D)d_1)}{\sqrt2\nu J_1^3}.
\]
The [record](section_proof.json) gives the following enclosures,
rounded out here.

| Quantity | Lower | Upper |
|---|---:|---:|
| \(J_0\) | 3.03786 | 3.03787 |
| \(J_1\) | .41433 | .41434 |
| \(f'(0)\) | 160.54304 | 160.54305 |
| \(a(0)\) | 37.45939 | 37.45940 |
| \(2a(0)f'(0)\) | 12027.68 | 12027.70 |
| \(c_a\) | −.027775618312 | −.027775618311 |
| \(c_b\) | −.013371264772 | −.013371264771 |

The exact section constraints on \(Z\) follow algebraically from
(2). Rounding the coefficients before applying (2) would lose these
constraints.

For the dominant line take \(Av=\mu v,\ \Lambda v=1,\ \Lambda A=\mu\Lambda\)
and \(D_1=\mathcal J W_1\). From (1), \(\mu>100>\rho^{-1}>1\) implies
\(\Lambda\mathcal J a=\Lambda\mathcal J v_b=0\). Thus the family
orientation is
\[
 \eta=\Lambda\mathcal J Z=\Lambda D_1,\qquad
 |\eta-1|\le\|\Lambda\|\|D_1-v\|_H
 \le88.54\cdot2.62\,10^{-17}=2.319748\,10^{-15}.
 \tag{4}
\]
This uses the [reconstructed source bounds](source_proof.json).
The contour count is unnecessary for (4).

## 3. The moving-label quotient

Use \(i=1,2\), \(X^i=\{(U,j)\in(C^i)^2:U(0)=0\}\), and
\(\mathcal F=\mathcal S\mathcal E_L\) for the signed optical map.
At the base \(z_0\), differentiating the normalized exponential gives
\[
 \delta J=J\left(\delta U-\int_0^1 J\delta U\right),\qquad
 \delta Y=\int_x^1\delta J.
\]
Thus \(\delta Y\in C^{i+1}\) vanishes at both ends. Before quotienting,
the physical differential is
\[
 Q_0(\delta U,\delta j)=
  [\delta j-(f'\circ Y_0)\delta Y]\circ Y_0^{-1}.
\]
It is bounded at level \(i\) because the base is smooth. Let \(Q\)
be its class modulo \(\mathbb R a\). This is a split surjection.
Use a representative vanishing at the axis by subtracting \(a\) times
a multiple of axis evaluation, set \(\delta U=0\), and compose the
representative with \(Y_0\) for \(\delta j\).

For smooth paths, differentiation at fixed physical duration gives
\(P_*Q_0\). Taking the endpoint at fixed optical time instead adds
\(a\,\delta\int_0^L c\,dt\) after the sign. The inverse-radius chain
rule is valid for these paths by working one regularity higher.
By boundedness of both linear sides and density,
\[
 Q\,D\mathcal F(z_0)=\overline P_* Q\quad\text{on }X^i ,
\]
where \(\overline P_*\) acts modulo the time direction. In particular
quotienting labels also requires accounting for the change in clock.

To identify the kernel, first subtract the phase tangent, which
projects under \(Q_0\) to \(c(0)a\). With zero physical variation
one has \(h=\delta Y/Y_0'\in C^{i+1}\), \(h(0)=h(1)=0\), and
\[
 \delta j=j_0'h,\qquad \delta U=U_0'h+h'-h'(0).
\]
These are precisely the tangents of the relabelling
\[
 (U,j)\longmapsto
 (U\circ\varphi+\log(\varphi'/\varphi'(0)),\,j\circ\varphi)
\]
by increasing endpoint-fixing \(C^{i+1}\) diffeomorphisms.
Indeed \(Y\mapsto Y\circ\varphi,\ J\mapsto (J\circ\varphi)\varphi'\),
and the normalization removes the sole constant of integration.
Both tangent coordinates and their inverse are bounded.

Starting at phase \(\theta\) with this relabelling, put \(k=e^{-\nu t}\).
The exact new solution is the state at phase
\(\theta-\nu^{-1}\log\varphi(k)\), relabelled by
\(X(x)=\varphi(kx)/\varphi(k)\). The phase speed is \(X'(1)\).
Under \(\partial_t+\nu x\partial_x\), the derivative of \(X\) is
\(\nu X'(1) X\) and that of the extra log derivative is zero.
Changing variables in each radial integral composes \(n\) with \(X\)
and multiplies \(B,K,c,F,H_b\) by \(X'(1)\) after composition.
These are exactly the factors needed in the two optical equations.
At the signed return differentiation gives
\[
 (\delta\theta,h)\longmapsto
 \left(\delta\theta-\frac{h(\rho)}{\nu\rho},
       \frac{h(\rho x)-x h(\rho)}{\rho}\right).
\]
The second block in \(u=h'-h'(0)\) is \(u\mapsto u(\rho x)\).
Its norm is at most \(\rho\) in the maximum of derivative norms
of orders 1 through \(i\). This is an equivalent norm since \(u(0)=0\)
and \(h'(0)=-\int_0^1 u\). The upper triangular kernel action therefore
has just one simple phase line outside \(\rho\).

Assume now the fixed physical spectrum on \(C^i\) has just the simple
\(1,\rho^{-1},\mu\) outside .9, with no spectrum on that circle.
The physical quotient removes the simple phase line by taking its
Riesz complement. Split the optical domain by the right inverse of
\(Q\). The derivative is block triangular with the computed kernel
and quotient on its diagonal. Outside .9, inversion of the diagonal
blocks gives the full resolvent off the three stated points. Integrating
on small circles gives diagonal Riesz projections. At each isolated
point only one of the diagonal projections is nonzero and it has rank
one. Idempotence of the triangular projection then gives the same
rank on the full space. In particular \(Q\) identifies the optical and
physical quotient expanding spaces. Resolvents on the common contours
agree on \(X^2\subset X^1\) by uniqueness, so the projections agree and
their finite-dimensional ranges coincide. The same conclusion holds
at nearby phases by interchanging the two bounded segment maps of
a signed period.

## 4. A fixed physical collar and decay of exterior errors

We can use every fixed \(0<d\le10^{-50}\), in particular the width
of the compact family. Two separate points need proof. There must be
room on the input and output intervals, and the linear exterior errors
must contract in a suitable norm. Smallness of \(10^{-50}\) alone would
not prove either assertion.

### Uniform margin from RT

For every phase let \(J(t,0)\) denote the generator Jacobian. At zero
the optical equation gives
\[
 \partial_t\log J(t,0)=c-\nu-F(t,0)\le c,\qquad
 F(t,0)=c(G(1)-1)\ge0 .
\]
Here \(g\) increases radially, and \(J(t,0)\) is positive and periodic.
Integrating forward to the next copy of phase zero gives
\(J(t,0)\ge J_0 e^{-T}\). To extend to \(-10^{-12}\le x\le0\),
the argument of the reflected \(\omega_2\) differs from \(-1\) by at
most \(4\cdot10^{-12}\). Its complex disk of radius .01 lies in the
RT ellipse since the sum of distances to the two foci is below \(41/20\).
The exact field norm is below 3, including the joint correction
(the integer sum has strict room, also recorded in
[RT geometry](rt_geometry.json)). Thus the time and radial derivatives
are bounded by 192 and 300. On this interval the time and radial
argument derivatives have moduli below 7 and 3. Consequently
\[
 |h|\le21,\quad |h_x|\le20000,\qquad
 E=e^{-\int_0^x h}<2,\quad Y=(1-x)E<3,\qquad
 |J_x|=|-h E-J h+Y h_x|<10^5 .
\]
All estimates hold uniformly in phase. The checker gets
\(J(t,x)\ge J_0 e^{-T}-10^{-7}>.542\) on this whole exterior.
Together with core positivity and periodicity this supplies a
uniform inverse-radius bound on every required compact interval.

Put \(\Delta=2d/(3J_0)\). We have \(4\Delta<10^{-12}\) and
\[
 \frac{Y_0(-\Delta)-1}{d}\le
 \frac{J_0\Delta+50000\Delta^2}{d}<.7,\qquad
 \frac{Y_0(-\Delta/\rho)-1}{d}\ge
 \frac{J_0\Delta/\rho-50000(\Delta/\rho)^2}{d}>1.8 .
 \tag{5}
\]
These follow by integrating the derivative bound. Testing the largest
\(d\) suffices because the error in each ratio is proportional to \(d\).
In particular \(B_*(1+d)\le Y_0(-\Delta)<1+d\). A nearby initial
radius factor \(r\) still obeys \(rY_0(-\Delta)<1+d\). At the output
there is slack for the time and slope corrections near the base.

### Evolution and a weighted norm

Use the optical equations with normalization on \([0,1]\) and radial
integrals ending at 1 on the growing intervals
\[
 I_t=[-\Delta e^{\nu t},1],\qquad 0\le t\le L+\varepsilon_0,
 \qquad e^{\nu(L+\varepsilon_0)}<4
\]
for some \(\varepsilon_0>0\). On these intervals the RT formulas satisfy
the same equations by real analytic continuation. All earlier
characteristic feet lie in the earlier intervals. For clarity, identify
path spaces by the affine maps \([0,1]\to I_t\). In the integral equation
a free characteristic from \(t\) back to \(u\) in the identified
coordinates is dilation by
\[
 e^{-\nu(t-u)}(1+\Delta e^{\nu t})/(1+\Delta e^{\nu u})\le1.
\]
These operators are strongly continuous, including the endpoints.
The normalization in the right side now uses a continuously varying
lower limit for the core. Evaluation at moving points is jointly
continuous on functions and points. Uniform analytic bounds in the
state hold by the same integral estimates as on the core, since the
interval lengths stay bounded and the base denominators stay positive.
The short-time contraction and subdivision therefore give a solution
analytic in \(C^i\) data as a continuous path on these intervals.
Restriction back to \(I_0\) at \(L\) gives the signed map on that
fixed space. Its core is independent of the exterior data.

Here is a contraction proof that does not require an unspecified
constant times \(\Delta\) to be small. Linearize about a regular RT
slab on the subspace of variations \(v=(\delta U,\delta j)\) vanishing
on the core. Its equation is
\[
 (\partial_t+\nu x\partial_x)v
    =\mathrm{diag}(0,2F-c)v+\mathcal V_t v.
\]
For \(x\le0\) the remainder has an integral kernel on \(x\le z\le0\)
smooth with uniformly bounded derivatives on the compact slab.
Indeed the core normalizations, \(J(1),F(0),c\) have zero variation.
One has \(\delta J=J\delta U,\ \delta Y=\int_x^0\delta J\).
Every occurrence of \(\delta J,\delta j\) in \(\delta n,\delta B\)
is integrated at least once or enters through \(\delta Y\). The same
holds through \(H_b,F\) and the remaining source by substitution.
Nested integrals become kernels by exchanging the order, with \(Y\)
bounded away from zero on the exterior.

For \(i=1,2\) give the zero-core space the equivalent norm
\[
 N_{i,k}(v;t)=\max_{x\in I_t,\ x\le0} e^{kx}
                       |\partial_x^i v(x)|_\infty,\qquad k\ge1 .
\]
All available derivatives vanish at zero. Each lower derivative of order
\(j<i\) in weighted sup norm costs at most \(k^{j-i} N_{i,k}\)
by integration from zero. This proves equivalence at fixed \(k\).
Differentiating the kernel \(i\) times gives an integral plus diagonal
terms of order at most \(i-1\) in \(v\), hence
\(N_{i,k}(\mathcal V_t v;t)\le C N_{i,k}(v;t)/k\) with \(C\)
independent of \(k\). The diagonal propagator is a smooth matrix
weight times a dilation of ratio \(a=e^{-\nu(t-u)}\). It is uniformly
bounded in these norms since \(e^{kx}/e^{kax}\le1\). Variation of
constants and Grönwall now bound the difference from diagonal
propagation on the whole slab by \(O(k^{-1})\) in operator norm.

At the signed endpoint the diagonal weight \(M(x)\) has moduli at
zero \(1,q_0\), since periodicity gives
\(\int_0^L F(t,0)\,dt=T-\nu L\) and \(q_0=e^T\rho^2\).
The top derivative of \(M(x)v(\rho x)\) therefore costs at most
\[
 \rho^i\sup_{-\Delta\le x\le0}
  e^{k(1-\rho)x}\big(\max(1,q_0)+C|x|\big)
 \le \rho^i\max(1,q_0)+O(k^{-1}).
\]
All the product-rule terms with lower derivatives cost \(O(k^{-1})\).
Both limiting bounds are strictly below \(\beta=.925\).
Choose and fix \(k\) large enough before shrinking the neighbourhood.
Continuity of the derivative of the fixed-time map gives a uniform
zero-core contraction with factor \(\beta'<.95\) on a smaller tube.
The record's collar rates are the limits as \(k\to\infty\). They
do not assert a specific neighbourhood or a bound on unweighted
one-step norms.

## 5. Launch, physical events and convergence

Assume the compatible sequence graphs \(\mathcal W_i\) of
[§6 of the operator argument](operator_transfer.md#6-a-physical-graph-using-the-actual-family-direction).
Their tangent is the sum of the stable space and the phase line.
They capture sufficiently close orbits that stay in a sufficiently
small tube of the entire fixed curve. They converge to a fixed
phase at rate \(\alpha=.95\). Only this step needs that graph result.

On the \(C^2([0,1+d])\) section define the bounded functional
\(\ell_s=\Lambda\mathcal J/\eta\) on tangents, after restriction to
the core. By (4), \(\ell_s Z=1\). Write \(w=f+h+uZ,\ \ell_s h=0\).
On \(I_0\) launch the ray of relative radius \(r\) by
\[
 \mathcal L(w,r)=(U_0,\ r w(rY_0)).
\]
By (5) the arguments are in the data interval, including for both
signs of \(r-1\). The differential of the second entry is
\[
 r\,\delta w(rY_0)+\delta r\,[w(rY_0)+rY_0 w'(rY_0)].
\]
It is continuous as an operator into \(C^1\), since the unit ball
of \(C^2\) has uniformly Lipschitz first derivatives. The translation
of the fixed \(w''\) is continuous in sup norm. This proves \(C^1\)
dependence into \(X^1\) on restriction and continuity into \(X^2\).

At the base the \(r\) derivative projects to \([v_b]\), a nonzero
ray eigenvector. The \(u\) derivative projects to \([Z]\), whose
growing coefficient is \(\eta\ne0\). By the expanding isomorphism
in §3 these span the normal plane to \(\mathcal W_1\). Thus membership
of the core launch in \(\mathcal W_1\) determines unique nearby
\(r(h),u(h)\) of class \(C^1\). Differentiating the growing component
gives \(Du(0)=0\) since \(\ell_s h=0\) and the ray has zero growing
coefficient. Compatibility of germs gives membership in \(\mathcal W_2\)
as well. For \(f+pZ\) on this fixed collar the displacement in these
coordinates is exactly \(p\). This normalization differs from using
a unit unstable eigenvector for the amplitude.

To pass to the exterior, let the core error at the \(n\)-th signed
optical sample relative to its limiting phase \(\theta\) be \(\xi_n\).
Extend it to \(I_0\) by its second Taylor polynomial at zero on the
negative interval, componentwise. This is a bounded extension \(E\).
Write the full error as \(E\xi_n+v_n\), with \(v_n\) zero on the core.
First compare two inputs with the same core using §4, then change
the extended core error. The signed endpoint restricted to \(I_0\)
obeys
\[
 N_{2,k}(v_{n+1};0)\le\beta' N_{2,k}(v_n;0)+C\|\xi_n\|_{C^2}.
\]
Here the core output subtracted at this step is independent of \(v_n\).
Geometric summation gives full \(C^2\) error \(O(\alpha^n)\) and keeps
the trajectory in the tube after taking the initial graph neighbourhood
small enough. The constants in this estimate can be made proportionally
small with the initial errors, by the local sequence graph estimate.
The finite-slab path estimate gives the same control over the larger
intervals at output.

The central value \(j(t,1)=w(s,0)=2n(s,0)\) is the event function.
The [turn windows](phase_source.md#2-covering-the-background-return)
and strictly positive clock give exactly two simple, oppositely
oriented zeros per \(2L\). Away from fixed small windows compactness
gives a strict sign margin. Within the windows the derivative has a
strict sign, robust under \(C^1\) path perturbations by the equation.
Starting at a zero, this proves existence, orientation and uniqueness
of the next one. In a long concatenation, use windows about
\(nL-\theta\) with width smaller than the short slab extension, and
\(|\theta|\) smaller than half this width. At seams the extended
and restarted solutions agree on the overlap by characteristic
uniqueness with the appropriate reversal. This avoids counting the
same zero twice or missing one just beyond a fixed sample.

From sample \(n-1\) the event is at time
\(L-\theta+O(\alpha^{n-1})\). After the sign, the slope and hence
\(l\) in (3) differ from their base values by \(O(\alpha^{n-1})\).
The enlarged output in (5) contains the slope-adjusted physical
collar with strict margin. To see convergence in \(C^2\), one has
\(Y=Y_*+e\) with \(e=O(\alpha^{n-1})\) in \(C^3\) at the event
by the radial gain and smoothness in time of the reference.
For any common target interval, use
\[
 Y^{-1}=Y_*^{-1}\circ(\mathrm{id}-e\circ Y^{-1}).
\]
The inverse derivatives through order three are uniformly bounded
because \(J\) is separated from zero and \(Y\) has bounded \(C^3\)
norm. The identity gives \(O(\|e\|_{C^3})\) inverse error using the
smooth reference on the larger interval. Compose the \(j\) error
with this bounded inverse and estimate shifts of the arguments
on the smooth base only. The same estimate applies to (3).
This proves \(O(\alpha^{n-1})\) convergence in the original physical
collar norm.

For a single variable-time event the fixed-time optical solution is
analytic in \(C^2\) data with values in continuous \(C^2\) paths.
Its time derivative is continuous in \(C^1\) by the equation.
On compact subintervals of the enlarged domain the linearized
equation bounds the time derivative of the data differential into
\(C^1\), uniformly on a smaller tube. Hence variable-time evaluation
is \(C^1\) into \(C^1\). The scalar implicit function theorem applies
to the simple central zero. Its slope is \(j_x/Y_x\) at \(x=1\).
Inversion at fixed radius has differential
\(-(\delta Y/Y_x)\circ Y^{-1}\). The product and composition rules
into \(C^1\) follow by integrating first derivatives along the
argument segment and using uniform continuity of the given second
derivatives. This proves (2) as the derivative of the signed physical
event from section \(C^2\) data into \(C^1\), on restriction to the
core. It uses the fixed \(r=1\) launch. No repeated derivative loss
is needed for the convergence statement.

## 6. Consistency of physical restarts and the converse

The remaining issue is that fixed optical samples and successive
physical turns need not coincide. In particular small per-step timing
errors cannot just be summed indefinitely.

### A single backward foot

For any one physical step from \(w_n\) in slope units launch at \(r=1\)
with \(U_0\), let \(t_e\) be the next event and \(l_e\) its signed
slope conversion. The foot in the initial slope unit from \(y\) in
the next slope unit is exactly
\[
 B_n(y)=Y_0\big(e^{-\nu t_e}\,Y(t_e,\cdot)^{-1}(l_e y)\big).
 \tag{6}
\]
The formula includes the **input** radius chart after backward
dilation. It holds on all \(0\le y\le1+d\) by (5). If
\(\|w_n-f\|_{C^2}\le\delta\), the path, event, inverse and slope
estimates give \(B_n=B_*+O(\delta)\) in \(C^3\). In this estimate only
\(Y\) needs a third derivative, supplied by \(U\) and the radial
integration. The inverse formula in §5 compares to the smooth base
and time is shifted only on that base. These feet are increasing.

This also proves consistency of the forward construction in §5.
At each event the solution obtained there has enough domain for
the slope chart. The ray that starts at its unit radius is \(O(\delta)\)
from the common generator in that generator's units through the next
bounded slab, by continuous dependence of the ray equation. Here
\(\delta\) bounds the small tube and can be arbitrarily small.
Any candidate output radius up to \(1+d\) traces back inside the
input by the margin in (5) and (6). More explicitly at a fixed cut
between turns the extended state is restricted to \(I_0\).
Backward labels from the next event are in \(I_0\) at this cut
because the entire output is in its enlarged interval. If a cut
precedes the preceding event slightly, the same backward labels
at that event are in the new growing interval there. If the cut
follows the preceding event slightly, trace back through the previous
slab from \(I_0\), which lies inside its enlarged output. In either
case the composed foot at the preceding event is close to \(B_*\)
in its slope units by the smooth limit, so lies inside \(1+d\)
with strict margin. The unit ray and all inward characteristics
stay in the overlap. The re-anchoring identity in §1 and uniqueness
therefore identify each of these profiles with the independent
physical restart. This uses no data beyond the supplied physical
collar.

### A common generator for an infinite sequence

Conversely suppose every signed physical return \(w_n\) is in that
\(\delta\)-ball. Choose a closed interval about 1 strictly inside
the collar on which \(\sup |B_*'|<1\). Since \(B_*(1)=1\) and
\(B_*'(1)=\rho<1\), for sufficiently small \(\delta\) all \(B_n\)
map it into itself with common Lipschitz constant \(q<1\).
On the complete sup metric space of sequences in the interval the
map \(r\mapsto(B_n(r_{n+1}))_n\) is contractive. Its fixed point
satisfies
\[
 r_n=B_n(r_{n+1}),\qquad
 \sup_n|r_n-1|\le(1-q)^{-1}\sup_n|B_n(1)-1|=O(\delta).
\]
These endpoints select one actual generator by (6). It stays
positive and within \(O(\delta)\) of 1 in each slab's original ray
units by the characteristic equation. Change to its units on each
slab using §1. The next core uses radii at most \(r_{n+1}\) in
the next slope chart. Their feet are at most \(r_n\) by monotonicity,
so their evolution depends only on the preceding common core.
In particular no exterior extension is needed to concatenate these
core solutions.

Parametrize the backward foot in the fixed base label coordinate by
\[
 p_n(x)=Y_0^{-1}\big(B_n(r_{n+1}Y_0(x))/r_n\big).
\]
This is increasing, \(p_n(0)=0\), and \(p_n(x)=\rho x+O(\delta)\)
in \(C^3\) by (6). The axis foot \(p_n(1)\) is strictly between 0
and 1. Let \(\varphi_n(x)\) be the current transported label of the
relative radius \(Y_0(x)\) in the common unit, with
\(\varphi_0=\mathrm{id}\). At the next axis the transported label
must equal 1. Characteristic transport thus forces
\[
 \varphi_{n+1}(x)=
 \frac{\varphi_n(p_n(x))}{\varphi_n(p_n(1))},\qquad
 \Delta t_n=-\nu^{-1}\log \varphi_n(p_n(1)).
 \tag{7}
\]
These identities can also be used to **construct** the labels on
each already existing physical slab. Take the preceding label of
each backward foot and divide by the preceding label of the current
axis foot. That denominator decreases strictly from 1 by the axis
transport equation and stays positive by (7). Its negative logarithm
divided by \(\nu\) is the elapsed optical time. This is the inverse
clock construction in §1 of the operator argument, and produces
an optical solution with no label reset at the seams.

The recurrence is uniformly stable. Put
\(u_n=\log(\varphi_n'/\varphi_n'(0))\). Then
\[
 u_{n+1}=u_n\circ p_n+\log(p_n'/p_n'(0)).
\]
The additive term is \(O(\delta)\) in \(C^2\) since \(p_n\) is close
to \(\rho\,\mathrm{id}\) in \(C^3\). In the maximum norm of first
and second derivatives, composition on functions vanishing at zero
has norm at most
\[
 \max\{\|p_n'\|_\infty,\ \|p_n'\|_\infty^2+\|p_n''\|_\infty\}
 \le\rho+O(\delta)<1.
\]
Thus \(u_n=O(\delta)\) uniformly. Integration of
\(\varphi_n'=e^{u_n}/\int_0^1 e^{u_n}\) gives
\(\varphi_n=\mathrm{id}+O(\delta)\) in \(C^3\), and the same bound
holds for its inverse. By (7), \(\Delta t_n=L+O(\delta)\), so the
optical trajectory covers arbitrarily large times. At the turns
its radius chart and signed wave are
\[
 Y=Y_0\circ\varphi_n^{-1},\qquad j=r_n w_n(r_nY).
\]
They are close in \(C^3,C^2\) respectively by composition, estimating
shifts on \(f\) only. This gives \(U=\log(J/J(0))\) close in \(C^2\).

Uniform finite-slab dependence now places the continuous trajectory
in a small tube about the **whole** fixed curve. Reversal preserves
that curve. Thus the signed samples at multiples of \(L\) stay in
the tube, regardless of accumulated drift. The sequence graph
converse gives membership of the initial core launch in
\(\mathcal W_2\). Uniqueness of the two launch parameters in §5
then puts the initial physical profile on the stated graph.
As usual for a statement of germs, choose the retention tube first
and then the starting neighbourhood small enough that the graph
orbits from it stay in that tube.

## 7. Scope of the calculation

Run from the repository root.

~~~sh
.venv/bin/python -B output/verification/reduced/section_proof.py --check
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_section_proof.py
~~~

The checker authenticates the four upstream records and exact trial
polynomial, checks their shared coefficient, phase and normalization
data, recomputes the independent RT jets and symbolic identities and
tests the scalar margins. The check option also compares every field to
the pinned section record. The optional Laurent comparison in the tests
uses the uncompressed RT file when present. It checks overlap of both
endpoint Jacobians, the central lapse and the two physical derivatives.

The symbolic reductions use arbitrary jet variables. The continuum
estimates, characteristic uniqueness, spectral and graph arguments
are mathematical proofs with the hypotheses indicated above.
The checker does not certify them by sampling. The RT solution,
phase windows, source bounds and fixed-clock spectral assertions
retain their separate proofs. In particular a successful section
replay alone supplies neither a spectral count nor any numerical
ball of initial data retained for all returns.
