# The physical retention graph

This is a mathematical proof of the graph assertion in [Stage 3](../../paper/four_stage_audit/local.tex).
The numerical hypotheses are listed below. Two choices simplify the argument.
One linear splitting at the rising turn suffices for the sequence equation.
On the collar we estimate iterates on nested intervals, so the proof works
at the chosen width even if the constants in single-step estimates are large.

## Claim and inputs

Write \(L=2\pi\), \(\nu=\mu_{\rm RT}\), \(\rho=e^{-\nu L}\), and
\(q_0=e^T\rho^2\). Use optical time \(t\), physical log-radius time \(s\),
and the signed half-return, reversing the scalar once. Assume the following.

1. The regular RT echo solves the radius equations below. Its moving-label
   solution \(z_t\) is smooth, \(z_{t+L}=\mathcal S z_t\) with
   \(\mathcal S(U,j)=(U,-j)\). Its regular continuation through the
   generator includes \(-10^{-12}\le x\le 1\), with \(J>0\), positive clock
   and physical increment \(T\) in optical time \(L\). The two zeros per
   \(2L\) of the axial wave are simple with opposite orientations. Set
   \(t=s=0\) at the rising zero, \(f=w_*(0,\cdot)\).
2. Use the [axis and collar bounds](axis.md). With \(a=w_{*,s}(0,\cdot)\)
   they give \(a(0)>37.45\), \(f'(0)>160.54\). For fixed
   \(0<d\le10^{-50}\), put \(\Delta=2d/(3J_0(0))\). Then
   \(4\Delta<10^{-12}\), \(Y_0(-\Delta)<1+.7d\) and
   \(Y_0(-\Delta/\rho)>1+1.8d\). Subscripts on \(Y,J\) denote optical phase.
3. Use the [independent Stage 2 estimate](../spectral-independent/continuum.md).
   The signed fixed-duration linear map \(P_*\) at physical time \(T\) is
   conjugate to \(A\) by \(\mathcal Jg=J_0^2(g\circ Y_0)\). On the core in
   \(C^1,C^2\) it has exterior rank three across \(|z|=.9\), with the
   circle in the resolvent and a simple real line at \(\mu>100\).
   We use \(2.87<\rho^{-1}<2.88,\ q_0<.676\). We derive the gauge
   identifications again below.
4. For the [trial](../trial-independent/README.md) \(W_1=2N_1+yN_1'\)
   and \(D=\mathcal J W_1\), use \(Av=\mu v\), \(\Lambda A=\mu\Lambda\),
   \(\Lambda v=1,\ \|\Lambda\|<60.40,\ \|D-v\|_H<1.85\cdot10^{-17}\).
   Here \(\|g\|_H^2=|g(0)|^2+\int_0^1|g'|^2\). We use these last bounds
   only for orientation and transversality.

Let \(\Sigma\) consist of real \(C^2([0,1+d])\) data with
\(w(0)=0,\ w'(0)=f'(0)\). On \(\Sigma\), go to the next axial zero, reverse
the wave and restore slope units. For a sufficiently small fixed \(C^2\)
retention ball about \(f\), and then for initial data sufficiently close
to \(f\), the profiles for which every successive return stays in the
ball form a \(C^1\) graph of codimension one. It is transverse to the
section direction \(Z\) defined below. Their signed profiles converge to
\(f\) in this same collar norm at rate \(O(.95^n)\). The neighborhoods
may depend on \(d\). This assertion concerns a germ. The quantitative
one-turn bound for core data is a separate statement.

## 1. Physical and optical dynamics

With \(A_k h(y)=\int_0^1 u^k h(uy)\,du\), the radius equations in a
chosen generator's units are
\[
 n=A_1w,\quad g=\exp(2y^2A_1(n^2)),\quad G=g/(A_0g)(1),
 \quad b=A_0G,\quad R=2yn^3G-3b_y n,
 \qquad
 (\partial_s+(y-b)\partial_y)w=(2b_y-1)w+R .
 \tag{1}
\]
The generator \(y=1\) is characteristic. Since
\(yn_y=w-2n,\ G_y=2yn^2G,\ b_y=2y A_2(n^2G)\) and
\(b_{yy}=2n^2G-4A_2(n^2G)\), the maps \(b,R\) gain two and one
spatial derivatives respectively on every integer \(C^i\). For \(R_y\)
the \(n_y\) terms all have a factor \(y\). These identities extend to
the axis by integration and give locally bounded analytic maps using
bounded averages and products.

Write \(X^i(I)=\{(U,j)\in C^i(I)^2:U(0)=0\}\), with
\(X^i=X^i([0,1])\). For \(\mathcal I h(x)=\int_x^1 h(v)\,dv\), let
\[
 \begin{aligned}
 J&=e^U/\int_0^1e^U,\quad Y=\mathcal I J,\quad n=\mathcal I(JYj)/Y^2,\\
 B&=\nu J(1)\exp(2\mathcal I(JYn^2)),\quad K=\mathcal I(JB)/Y,\quad c=K(0),\\
 H_b&=2\mathcal I(JBY^2 n^2)/Y^3,\quad F=YH_b,\quad
 \mathcal T=\partial_t+\nu x\partial_x,\\
 \mathcal T(U,j)&=\big(F(0)-F,\ (2F-c)j+(2Bn^2-3H_b)Yn\big)=:\mathcal G(U,j).
 \end{aligned}                                                    \tag{2}
\]
Here \(n\) and the physical coefficients are evaluated at \(y=Y(x)\).
The substitution \(v=1+u(x-1)\) gives \(Y=(1-x)\overline J\) with
\(\overline J=\int_0^1J(1+u(x-1))\,du\). In each quotient the same
substitution cancels the entire power of \(1-x\). For instance
\(n=\int_0^1 u(J\overline J j)(1+u(x-1))\,du/\overline J(x)^2\).
The positive denominators remain separated from zero in a small tube.
Derivatives of the averages insert powers of \(u\), so \(\mathcal G\)
is analytic at each level and \(Y\) gains one derivative.

The change of variable \(y=Y(x)\) gives \(B=cG,\ K=cb,\ F=cb_y\).
Thus \(\int_0^1 JF=c-\nu J(1)\). For \(m=\int_0^1e^U\),
integration of \(U_t\) yields
\[
 m'/m=F(0)-\int_0^1 JF-\nu(J(1)-1)=F(0)-c+\nu .
\]
Consequently \(\mathcal T\log J=c-\nu-F\), and differentiating in
\(x\) and checking at zero gives \(\mathcal T Y=cY-K\). Thus
\(ds/dt=c=\nu J(1)/b(0)>0\) and \(w(s,Y)=j\) recover (1).

Conversely, on a regular core slab of (1), transport the initial
decreasing labels along \(y'=y-b\), calling the resulting backward
label \(\xi(s,y)\). Backward rays stay on the core by the velocities
at 0 and 1. One has \(\xi(s,1)=0,\ \xi_y<0\), and
\(A_s=\xi(s,0)>0,\ dA_s/ds=b(s,0)\xi_y(s,0)<0\).
Put \(x=\xi/A_s,\ t=-\log A_s/\nu\). The inverse \(Y\) then obeys
\(\mathcal T Y=c(Y-b)\) with the same clock, since
\(J(1)=-A_s/\xi_y(s,0)\). Differentiating gives (2) with
\(U=\log(J/J(0))\). This construction permits arbitrary compatible
initial labels and resets no labels within a slab.

On the core, dilation \(D_\lambda h(x)=h(\lambda x)\), \(0<\lambda\le1\),
is a strongly continuous contraction at each level. Solve
\[
 z(t)=D_{e^{-\nu t}} z(0)+\int_0^t D_{e^{-\nu(t-u)}}\mathcal G(z(u))\,du .
\]
On short slabs the integral contracts in the continuous path norm
by the slab length times a local derivative bound. Iteration, also on a
smaller complex neighborhood, gives analytic dependence on the data.
Subdivision around the regular echo gives this result through \(L+\varepsilon\)
for some \(\varepsilon>0\) with \(e^{\nu(L+\varepsilon)}<4\).
The equation yields a continuous time derivative one level down.
The same argument works for the growing intervals
\(I_t=[-\Delta e^{\nu t},1]\). The affine coordinates from \([0,1]\)
onto \(I_t\) transform each backward foot from \(t\) to \(u\) into
a dilation of ratio \(e^{-\nu(t-u)}(1+\Delta e^{\nu t})/(1+\Delta e^{\nu u})\le1\).
Normalization and the condition \(U(0)=0\) still refer to the physical
core in labels. Equivalently solve on the unrestricted path space and
use (2) at the fixed label zero to preserve this condition. Evaluation
at the moving affine coordinate of zero is continuous on paths. All
state derivatives of the radial expressions have uniform local bounds.
Restricting the terminal state back to \(I_0\) gives a fixed-domain map.

Write \(\mathcal F\) for the time-\(L\) map followed by \(\mathcal S\),
with this restriction on the extended space. It commutes with restriction
to the core, because core feet and integration intervals stay there.
The sign symmetry commutes with evolution. The curve \(z_\theta\)
consists of fixed points on both domains. Its period is \(2L\), with no
other occurrence of \(z_0\) in a period by the opposite axis slopes.
The phase tangent is nonzero.


### From the anchored-space count to the physical splitting

Here is a direct check of the transfer used in input 3. It suffices to
take the count and the simple growing line in \(H\) from Stage 2.
Linearize (1) at fixed physical \(s,y\), writing \(u=\delta w\).
With \(v=A_1u,\ S=b_y/y,\ E=\delta G,\ D=\delta b,\ I=\delta S\)
the inhomogeneous part after the diagonal \((2b_y-1)u\) is
\[
 L_s u=w_yD+(2w-3n)yI+y(6n^2G-3S)v+2yn^3E .
\]
In fact \(E/G\) is \(4\int_0^y znv\,dz\) minus its normalized
\(G\)-mean, \(D=A_0 E,\ I=2A_2(2nvG+n^2 E)\).
All these formulas use the background coefficients. For smooth
variations differentiation along the prescribed generator gives
that equation. One can differentiate the optical solution at fixed
physical time by inverting the positive clock and \(Y\) at the smooth
base. This also justifies the physical linearization on smooth data.

In the fixed background chart let
\(\mathcal J_tu=J(t,\cdot)^2 u(Y(t,\cdot))\).
By (2) the two Jacobian factors cancel the transport reaction involving
\(b_y\). The result is
\[
 \mathcal T(\mathcal J_tu)=(c-2\nu)\mathcal J_tu+
 N(t)\mathcal J_tu,\qquad N=c\,\mathcal J_t L_s\mathcal J_t^{-1}.
\]
Removing the spatially constant diagonal gives exactly the Stage 2
source and scalar endpoint weight \(q_0\). Periodicity of \(J,Y\)
and the sign reversal therefore give
\(\mathcal J_0 P_*=A\mathcal J_0\). Both changes of chart are
bounded on each integer level and on \(H\), by the chain rule,
positive \(J\) and bounded point evaluations. The identity extends to
the linear solution operators by density.

For the regularity gain, use \(y v_y=u-2v,\ D_y=y I\),
\(E_y=2yn^2 E+4ynGv\), and \(y I_y=4nvG+2n^2 E-3I\).
Thus differentiating \(L_s u\) once only needs bounded averages,
products and \(u\) at the original level. The integrated formulas
extend through zero. Hence \(N:C^i\to C^{i+1}\) is uniformly bounded,
\(i=0,1,2\), with strong time continuity. The signed endpoint in
these coordinates is \(A=W+K\), \(Wg=-q_0 g(\rho\,\cdot)\).
Duhamel with dilation gives \(K:C^i\to C^{i+1}\), since solutions
are uniformly bounded in \(C^i\) by the integral equation.
This is compact at the input level. Also \(H\) embeds compactly in
\(C^0\) by Cauchy–Schwarz and equicontinuity, and \(C^1\) embeds
continuously in \(H\), giving compactness on \(H\).

In each space \(\|W\|\le q_0<.9\). Outside that disk factor the
resolvent problem by \(z-W\) and use the compact Fredholm alternative.
Eigenvectors and generalized eigenvectors in \(H\) successively gain
derivatives by
\[
 g=(z-W)^{-1}\,[Kg+(z-A)g],
\]
starting in \(C^0\) and inducting along the chain. The inverse of
\(z-W\) at each level is the convergent geometric series there.
Conversely both stronger levels embed in \(H\). The exterior spaces
therefore agree, including multiplicities and absence of spectrum on
the circle. On common data the inverses agree by uniqueness, so the
Riesz projections do too. This argument uses neither gauge
multiplicities nor a graph hypothesis to transfer the count.

## 2. Generator changes and the section

For another incoming ray \(r'=r-b(s,r)\), write \(\widehat s=s+\log(r(0)/r)\),
\(\widehat y=y/r,\ \widehat w=r w\) and \(b_r=b(s,r)>0\). Directly from
the averages,
\[
 \widehat n=rn,\quad\widehat g=g,\quad\widehat G=G/b_r,\quad
 \widehat b=b/b_r,\quad\widehat b_{\widehat y}=r b_y/b_r,\quad
 \widehat R=r^2 R/b_r .
\]
Since \(d\widehat s/ds=b_r/r\), changing variables on a characteristic
in (1) gives precisely (1) in the new variables. This applies on a
common domain containing the normalization rays and all inward radii.

Put \(v_b=f+yf'\). Translation gives \(P_*a=a\). The background
backward foot over a half-period is
\(B_*(y)=Y_0(\rho Y_0^{-1}(y))\) with \(B_*'(1)=\rho\).
Varying \(r(0)\) by one infinitesimal unit at 1 thus varies \(r(T)\)
by \(\rho^{-1}\). Holding \(\widehat s=T\) varies \(s\) by
\(\rho^{-1}-1\), with no additional change of the base ray since it is
constant. The initial wave variation is \(v_b\), so the signed variation
gives \(P_*v_b=\rho^{-1}v_b+(\rho^{-1}-1)a\). Hence \(v_b+a\) is the
second gauge eigenvector. The extended RT slab justifies both signs of
the variation.

At the rising turn,
\[
 a(0)=b(0)f'(0),\quad a'(0)=b(0)f''(0)-2f'(0),\quad
 v_b(0)=0,\quad v_b'(0)=2f'(0).
\]
These follow from (1) at \(w(0)=n(0)=0\). The nonzero determinant
\(2a(0)f'(0)\) makes the two gauges independent. They and the growing
line exhaust the exterior rank. The projection to section tangents is
\[
 P_tg=g-a\,g(0)/a(0),\qquad
 P_sg=P_tg-v_b(P_tg)'(0)/(2f'(0)),\qquad Z=P_sW_1 .
\]
The first correction moves the signed profile to the zero. The second
differentiates \(\widehat W(y)=lW(ly)\) with
\(l=\sqrt{f'(0)/W'(0)}\). Changing generator units by \(r\) at the
event changes \(l\) to \(l/r\), so the normalized profile is unchanged.
Smooth differentiation gives \(P_sP_*\) on section tangents on the core.
For nearby \(C^2\) data the event map is \(C^1\) into \(C^1\).
Time evaluation uses the continuous time derivative there, and the
linearized equation bounds the time derivative of data differentials
into \(C^1\). Inversion contributes \(-(\delta Y/Y_x)\circ Y^{-1}\).
The first-order remainder of composition in \(C^1\) tends to zero after
division by the input increment by uniform continuity of the fixed
second derivative and the \(C^2\) bound on varying functions. The
simple zero permits scalar implicit differentiation.

The functional \(\Lambda\mathcal J\) kills both gauges by their
eigenvalues. Thus
\[
 \eta=\Lambda\mathcal J Z=\Lambda D,\qquad
 |\eta-1|\le \|\Lambda\|\|D-v\|_H<1.12\cdot10^{-15}.
 \tag{3}
\]
It is bounded on core \(C^1\) by the chart and the \(H\) norm. All
section projections here use the exact jets, irrespective of the
precision of displayed enclosures.

## 3. The moving-label linear splitting, including the collar

In §§3–4 the symbol \(A_0\) denotes \(D\mathcal F(z_0)\).
On each core \(X^i\),
\(i=1,2\), the linear map
\[
 Q_0(\delta U,\delta j)=
 \big[\delta j-(f'\circ Y_0)\delta Y\big]\circ Y_0^{-1},\qquad
 \delta Y=\mathcal I\big[J_0(\delta U-\textstyle\int_0^1 J_0\delta U)\big]
\]
is bounded, since the base is smooth. Compose with the quotient by
\(\mathbb R a\) to obtain \(Q\). This surjection splits by choosing
the representative zero at the axis, composing it with \(Y_0\) and
taking \(\delta U=0\). For smooth variations
\(Q_0A_0=P_*Q_0+a\,\delta\int_0^L c\,dt\), because the physical
elapsed time varies with the data. Quotienting and using density
gives \(QA_0=\overline P_*Q\) at both levels. This identity uses
linearization at a smooth base.

The phase tangent projects by \(Q_0\) to \(c(0)a\). Subtract that
component from a member of \(\ker Q\). The remaining variation has
\(h=\delta Y/Y_0'\in C^{i+1}\), \(h(0)=h(1)=0\), and
\[
 \delta j=j_0'h,\qquad
 \delta U=U_0'h+h'-h'(0).
\]
These are exactly derivatives of the relabelling by an increasing
endpoint-fixing \(\varphi\),
\[
 (U,j)\mapsto(U\circ\varphi+\log(\varphi'/\varphi'(0)),\ j\circ\varphi).
\]
For relabelled RT data, at time \(t\) take \(k=e^{-\nu t}\), evaluate
the reference at phase \(\theta-\log\varphi(k)/\nu\) and relabel it
by \(X(x)=\varphi(kx)/\varphi(k)\). The phase speed
is \(X'(1)\), \(\mathcal TX=\nu X'(1)X\), and the additional log
derivative is constant along characteristics. Radial substitution
multiplies \(B,K,c,H_b,F\) by \(X'(1)\) after composition and simply
composes \(n\), giving (2). Differentiation at the signed endpoint gives
\[
 (\delta\theta,h)\longmapsto
 \left(\delta\theta-h(\rho)/(\nu\rho),\
 [h(\rho x)-x h(\rho)]/\rho\right).
\]
The second block in \(u=h'-h'(0)\) sends \(u\) to \(u(\rho x)\).
The maximum norm of derivatives of orders 1 through \(i\) is equivalent
to its \(C^i\) norm since \(u(0)=0\), and \(h'(0)=-\int_0^1 u\).
This block contracts by at most \(\rho\).

In the physical quotient the simple phase line has been removed
by taking its Riesz complement. The split triangular operator on the
core therefore has stable spectrum inside .9, a simple phase line and
two simple expanding lines with multipliers \(\rho^{-1},\mu\).
Indeed invert on the diagonal off those spectra and integrate over
the separating circles. The diagonal Riesz projections at each
isolated outer value have one rank-one block and one zero block.
Idempotence gives rank one for the full projection. On the expanding
plane \(Q\) induces an isomorphism. The projections agree between
core levels by uniqueness of resolvents on shared contours.

### Contraction from nested domains

Use the extended space \(X^2(I_0)\). Restriction to \(X^2\) splits by
Taylor extension at zero. Its kernel consists of variations \(v\)
vanishing on the core, with both derivatives zero at the join.
For \(0<\delta\le\Delta\) put
\[
 N_\delta(v)=\sup_{-\delta\le x\le0}|\partial_x^2v(x)|_\infty .
\]
On that kernel \(N_\Delta\) is an equivalent norm. Let \(T_e\) be the
linear signed endpoint restricted to the kernel. We claim
\[
 N_\delta(T_e v)\le(\rho^2+C\delta)N_{\rho\delta}(v)
 \quad (0<\delta\le\Delta),                                      \tag{4}
\]
with \(C\) independent of \(\delta\).

To prove (4), follow the growing strip with widths
\(l(t)=\rho\delta e^{\nu t}\) for \(0\le t\le L\). Its incoming
boundary is characteristic and every radial integral is inward.
Variations of core normalizations, \(c,J(1),F(0)\), vanish.
On \(x\le0\) one has \(\delta J=J\delta U\) and
\(\delta Y=\int_x^0\delta J\). All variations entering
\(\delta n,\delta B,\delta H_b,\delta F\) are integrated at least
once, with \(Y\) bounded away from zero there. Thus the linear equation
is diagonal multiplication by \(0,2F-c\) along transport plus an
integral operator \(\int_x^0 K_t(x,z)v(z)\,dz\) with smooth kernel.
Nested integrations can be reordered on this triangle. Uniform bounds
for kernel derivatives through order two follow from the fixed smooth
reference on the full compact strip. Two derivatives of the integral
give an integral plus terms involving at most \(v'\) on its diagonal.
Since \(\|v'\|\le l N_l(v)\), \(\|v\|\le l^2 N_l(v)/2\), its
\(N_l\) cost is at most \(C l N_l(v)\).

The diagonal propagator is multiplication by a uniformly smooth
matrix followed in its argument by backward dilation. The product
rule bounds its norm between the corresponding \(N_{l(t)}\) uniformly.
Duhamel and Grönwall therefore bound the endpoint difference from
the diagonal propagator by \(C\delta N_{\rho\delta}(v)\).
At \(x=0\) the diagonal weights have moduli \(1,q_0\), since
\(\mathcal T\log J=c-\nu-F\) and periodicity give
\(\int_0^L F(t,0)\,dt=T-\nu L\). On the final strip the weight norm
is at most \(1+C\delta\). The leading derivative of \(v(\rho x)\)
costs \(\rho^2\), and the other product-rule terms cost \(C\delta\).
This proves (4).

Iterating on the successively smaller input strips yields
\[
 N_\Delta(T_e^n v)\le
 \rho^{2n}\exp\!\left(\frac{C\Delta}{\rho^2(1-\rho)}\right)N_\Delta(v).
\]
Thus the exterior spectral radius is at most \(\rho^2\) at the
prescribed width, independently of the size of the prefactor. The
same triangular argument now gives the splitting on \(X^2(I_0)\).
Restriction \(\mathscr R:X^2(I_0)\to X^1\) intertwines all three
spectral projections and is an isomorphism on the expanding planes,
since it first quotients out a stable kernel and then includes
the stronger core in the weaker one.

## 4. One fixed splitting and a sequence equation

Apply this construction on \(X^1\) and \(X^2(I_0)\) separately.
In either space take the splitting **at phase zero only**.
Let \(S\) denote the stable projection, \(C=1-S\) its complement.
For \(\beta=.925,\ \alpha=.95\), resolvent integration gives
\(\|A_0^n S\|\le K\beta^n\). The three complementary lines give
\(\|A_0^{-n}C\|\le K\) for \(n\ge0\), with inverse taken only there.
The constants may differ between spaces.

Use the Banach space \(E_\alpha\) with
\(\|\xi\|=\sup_{n\ge0}\alpha^{-n}\|\xi_n\|\). Define
\[
 \mathcal P(\theta,\xi)=
 \left(S\xi_0,\ \big(\xi_{n+1}-\mathcal F(z_\theta+\xi_n)+z_\theta\big)_{n\ge0}\right).
\]
This is \(C^1\) into \(SX\times E_\alpha\) for small arguments in
the corresponding ambient space \(X\). Indeed the difference
\(\mathcal F(z_\theta+\xi_n)-\mathcal F(z_\theta)\) factors by
integrating its derivative along \(\xi_n\). Its phase derivative
has the same decay by bounded second derivatives, with uniform
Taylor remainders on a smaller ball by analyticity of \(\mathcal F\).

The derivative in \(\xi\) at zero is invertible. For initial stable
component \(b\) and sequence of defects \(h\), its inverse is
\[
 \xi_n=A_0^n b+
 \sum_{j<n} A_0^{n-1-j}S h_j-
 \sum_{j\ge n} A_0^{n-1-j} C h_j .
\]
Direct subtraction verifies the recurrence. Decay forces the
complementary terminal term to vanish when solving backwards, proving
uniqueness. The two convolution factors before \(K\) are
\(1/(\alpha-\beta)=40,\ 1/(1-\alpha)=20\).
The implicit function theorem therefore solves
\(\mathcal P(\theta,\xi)=(b,0)\) near zero. The orbit from
\(z_\theta+\xi_0\) converges to \(z_\theta\) with error
\(O(\|b\|\alpha^n)\), since \(\xi(\theta,0)=0\). The initial-state
derivative is \(z'_0\,d\theta+db\), an isomorphism onto the center
plus stable subspace. Projecting onto that subspace exhibits the
image as a codimension-two graph \(\mathcal W\).

### Capture near the whole fixed curve

Use on the stable subspace the equivalent norm
\(\sup_{n\ge0}\alpha^{-n}\|A_0^n b\|\) and take the maximum with
absolute coordinates on the three real lines. In this norm the center
and stable block has norm at most one. The minimum expansion on the
expanding plane is \(\rho^{-1}>2\). Choose a convex ball where
\(\|D\mathcal F-A_0\|<e\) with \(1+e<\rho^{-1}-e\).
Pair any nearby initial point with the graph point with identical
center and stable projections. Their initial difference is expanding.
While in the ball, a difference whose expanding projection dominates
the rest stays in this cone because the expanding component grows by at
least \(\rho^{-1}-e\), the other component costs at most \(1+e\)
times the incoming difference.

If the difference is nonzero, stop when its norm first reaches
\(\varepsilon\). The overshoot is at most
\((\|A_0\|+e)\varepsilon\). Choose \(\varepsilon\) small, then
the initial neighborhood so the reference graph orbit is within
\(\varepsilon/10\) of \(z_0\) throughout. The comparison thus remains
valid until crossing. There the expanding projection relative to \(z_0\)
has size at least \(9\varepsilon/10\). A point of the fixed curve
within \(\varepsilon/4\) must have phase \(O(\varepsilon)\) modulo
\(2L\), by compact separation and the nonzero central derivative.
Its expanding projection relative to \(z_0\) is \(O(\varepsilon^2)\)
by tangency, a contradiction. Thus all sufficiently close orbits
retained in a sufficiently thin tube about the entire curve lie on
the graph.

Denote the weak core and strong extended graphs by
\(\mathcal W_w,\mathcal W_e\). Locally
\[
 \mathcal W_e=\mathscr R^{-1}\mathcal W_w .
\]
Indeed a strong graph orbit restricts to a retained weak orbit.
Conversely take a strong point restricting to the weak graph and
compare with the strong graph point having its same center and
stable coordinates. Both restrict to the weak graph and differ by
an expanding vector. Weak graph uniqueness forces their restrictions
to agree. Injectivity of \(\mathscr R\) on that plane gives equality.
All inclusions here are statements of germs.

## 5. The physical graph and convergence

On section tangents let \(\ell_s=\Lambda\mathcal J/\eta\) after core
restriction. By (3), \(\ell_s Z=1\). Write \(w=f+h+pZ\),
\(\ell_s h=0\), and for a candidate generator radius \(r\) launch
\[
 \mathcal L(w,r)=(U_0,\ r w(rY_0))\quad\text{on }I_0.
\]
The input margin makes this well-defined for both signs of \(r-1\).
The launch is continuous into \(X^2(I_0)\) and \(C^1\) into the
weak core. Its second component has differential
\[
 r\,\delta w(rY_0)+\delta r\,[w(rY_0)+rY_0 w'(rY_0)] .
\]
The \(C^2\) unit ball has uniformly Lipschitz first derivatives,
so the first term is operator-norm continuous into \(C^1\). For the
second term only continuity of translations of the fixed \(w''\)
and boundedness of the varying composition are needed.

Membership in \(\mathcal W_w\) imposes two scalar equations on the
core launch. At the base their derivative is the expanding projection.
Under \(Q\), the \(r\)-column projects to \([v_b]\), the nonzero
ray eigenvector. The \(p\)-column projects to the expanding part of
\([Z]\), with growing coefficient \(\eta\ne0\). Indeed the left
eigenfunctional kills the stable subspace by the stable power bound,
as well as both gauges. These columns span the normal plane. The
implicit function theorem gives unique \(C^1\) functions \(r(h),p(h)\)
near \(1,0\). The growing component of the differentiated equation is
\(\eta Dp(0)=0\) on \(\ker\ell_s\), so the tangent hyperplane is
exactly \(\ker\ell_s\) inside section tangents. In particular the
family \(f+pZ\) crosses the resulting graph transversely.

By compatibility the full launch is on \(\mathcal W_e\). At signed
optical samples \(nL\) the extended states converge in \(C^2\) to
\(z_\theta\), \(\theta\) small. On each following slab through
\(L+\varepsilon\) the same error order holds relative to
\(z_{\theta+t}\) in the growing domains by bounded data derivatives.
These statements use a common scalar orientation on each slab and
the reference changes sign across half-periods. Overlapping paths
agree on the restarted subinterval after accounting for this sign,
by uniqueness and inward dependence. The initial errors and phase
shift can be made arbitrarily small uniformly in \(n\).

The event function \(j(t,1)=2n(s,0)\) and its optical derivative
are close to the reference on these slabs. Away from short windows
around the two zeros per period the sign is separated from zero.
Within those windows the derivative has strict fixed sign. Take the
window half-width below the slab extension and \(|\theta|\) below
half the width. Starting at a zero, the next and all later zeros
are unique in their windows, at times
\[
 t_n=nL-\theta+O(\alpha^{n-1}),\qquad n\ge1 .
\]
For the window about \(nL-\theta\) use the slab beginning at \((n-1)L\),
including its extension. Thus a crossing just after the cut is counted
once, and a crossing just before is retained. The signed state at each
event differs from the rising base by \(O(\alpha^{n-1})\) in \(C^2\),
and \(Y\) by that order in \(C^3\), on the required output interval.
For the time shift use smoothness of the reference.

The signed slope at the axis is obtained from \(j_x/Y_x\), so the
slope conversion \(l_n\) is \(1+O(\alpha^{n-1})\). The outer radius
at the event contains \(l_n[0,1+d]\) with strict margin by the output
bound. On common radius intervals, writing \(Y=Y_0+e\), one has
\[
 Y^{-1}=Y_0^{-1}\circ(\mathrm{id}-e\circ Y^{-1}).
\]
Bounds on \(Y\) in \(C^3\) and separation of \(-Y_x\) from zero
bound all inverse derivatives through order three. The identity
therefore gives inverse error \(O(\|e\|_{C^3})\) using the smooth
reference on a slightly larger interval. In composing \(j\) with this
inverse and scaling, estimate the error by bounded composition and
shift arguments only on the reference. This gives \(C^2\) convergence
of the slope profiles at rate \(O(\alpha^n)\), uniformly small as the
initial graph neighborhood shrinks.

### Agreement with independent restarts

We verify that these profiles are the successive physical returns.
The issue is that restriction at an optical cut could discard data
needed by a later physical restart. Choose a fixed \(a_c\) with
\[
 1<B_*(1+d)<a_c<Y_0(-\Delta)<1+d .
\]
The middle strict inequality is possible by the output margin.
The incoming ray starting at \(a_c\) in base slope units ends at
\(Y_0(\rho^{-1}Y_0^{-1}(a_c))>1+d\) at the next turn. Its starting
label is strictly inside \(I_0\). All these strict inequalities persist
near the echo.

At each turn the common-generator profile in the preceding construction
has slope conversion \(l_n\), with \(l_0=1/r(h)\). Change generator
from there to the ray starting at \(l_n\) in common units. In the new
units the initial profile is precisely the signed slope profile. Track
also the ray starting at \(l_n a_c\). Both rays are available through
the next turn. To see this, the start \(l_n a_c\) is strictly inside
the domain at the nearby cut \(nL\) in the reference. If the turn
precedes that cut, its forward position there still lies strictly
inside the restricted domain by continuity over the short time.
If it follows the cut, it lies strictly inside the growing restarted
domain at the turn, which agrees there with the preceding slab.
From then to the next turn the domain boundary follows a characteristic,
using the extension of the current slab if necessary. The same argument
at the initial turn uses the launch directly. In the new units the
outer ray starts at \(a_c\), stays outside 1 by order preservation,
and ends beyond \(1+d\) by continuous dependence and the strict
base margin. A physical step launched independently at unit radius
also contains this ray from \(a_c\) through its next event.

For precision, consider the two resulting solutions of (1) in the
same initial slope units. In each let \(A(s)\) be its ray from \(a_c\).
Pull the wave back by \(y=A(s)u\), \(0\le u\le1\).
Its velocity becomes \((u b(s,A)-b(s,Au))/A\), and
\(A'=A-b(s,A)\). The velocity, source and ray speed are locally
Lipschitz in \(A\) and the pulled-back wave in sup norm on these
bounded \(C^1\) tubes. Indeed the radial averages become fixed
averages with powers of \(A\), and normalization uses the interior
endpoint \(1/A\le1\). Shifting that endpoint in the normalizing
integral costs at most a uniform constant times its displacement.
The outer endpoint is characteristic and the axis is outflow.
Subtract along one solution's characteristics, bounding the velocity
difference by the preceding Lipschitz estimate times the other
wave's bounded slope. Grönwall for the wave difference and ray
difference gives equality from identical initial data through the
earlier event. Thus the first opposite zeros coincide, and the outer
domain contains the entire slope-adjusted target collar. The finite
generator transformation preserves this normalized output by §2.
This proves the restart assertion at each step.

## 6. Converse without summing phase errors

Suppose all successive signed slope profiles \(w_n\) stay within
\(\delta\) of \(f\) in the prescribed section norm. Use the unit
launch at each step, writing \(t_e\) for its optical event time and
\(l_e\) for slope conversion. The backward ray map from the next
slope unit to the present one is
\[
 B_n(y)=Y_0\!\left(e^{-\nu t_e}Y(t_e,\cdot)^{-1}(l_e y)\right)
       = B_*(y)+O(\delta)\quad\text{in } C^3([0,1+d]).
\]
Indeed the rightmost inverse takes the terminal label, the dilation
takes its backward foot, and \(Y_0\) converts that label to the input
radius. The same slab estimates and inverse identity as in §5 apply
uniformly with errors \(O(\delta)\). Only the chart needs three
derivatives. The \(B_n\) are strictly increasing.

Choose a small closed interval about 1 inside the collar domain with
\(\sup |B_*'|<1\), possible since \(B_*'(1)=\rho\). For small
\(\delta\), all \(B_n\) map that interval into itself with common
Lipschitz constant \(\kappa<1\). The map on bounded sequences
\((r_n)\mapsto(B_n(r_{n+1}))\) contracts there. Its fixed point gives
\[
 r_n=B_n(r_{n+1}),\qquad
 \sup_n|r_n-1|\le \sup_n|B_n(1)-1|/(1-\kappa)=O(\delta).
\]
This selects a single generator through the physical slabs.
It remains close to the unit ray on each bounded step by the
characteristic equation. All radii inward of the next \(r_{n+1}\)
have feet inward of \(r_n\). Thus changing each slab to this
generator by §2 concatenates the core solutions with no need for an
exterior extension. The signed waves at the turns in these units
are \(r_n w_n(r_n\,\cdot)\).

Use \(Y_0\) as reference coordinates on each unit core. Its induced
backward feet are
\[
 p_n(x)=Y_0^{-1}\!\left(B_n(r_{n+1}Y_0(x))/r_n\right)
       =\rho x+O(\delta)\quad\text{in } C^3.
\]
They satisfy \(p_n(0)=0\), \(0<p_n(1)<1\). Let \(\varphi_n(x)\)
be the transported normalized label at relative radius \(Y_0(x)\)
at the \(n\)-th turn. Starting with \(\varphi_0=\mathrm{id}\), the
backward-label construction in §1 forces
\[
 \varphi_{n+1}(x)=\frac{\varphi_n(p_n(x))}{\varphi_n(p_n(1))},
 \qquad \Delta t_n=-\nu^{-1}\log\varphi_n(p_n(1)).
\]
The denominator is the previous label of the new axis foot.
Within each slab that axis label decreases strictly from 1 and stays
positive. This constructs the moving labels without reinitializing
them between steps.

Write \(u_n=\log(\varphi_n'/\varphi_n'(0))\). Then
\[
 u_{n+1}=u_n\circ p_n+\log(p_n'/p_n'(0)).
\]
The additive term is \(O(\delta)\) in \(C^2\). In the maximum norm
of the first two derivatives on functions vanishing at zero the
composition norm is bounded by
\(\max(\|p_n'\|_\infty,\|p_n'\|_\infty^2+\|p_n''\|_\infty)
\le\rho+O(\delta)<1\).
Thus \(u_n=O(\delta)\) uniformly. Integrating
\(\varphi_n'=e^{u_n}/\int_0^1 e^{u_n}\) gives
\(\varphi_n=\mathrm{id}+O(\delta)\) in \(C^3\), also for the inverse.
Consequently \(\Delta t_n=L+O(\delta)\), so optical time is unbounded.
At each turn the signed chart and wave are
\(Y=Y_0\circ\varphi_n^{-1}\) and \(j=r_n w_n(r_nY)\), close to their
base in \(C^3,C^2\) respectively. In particular \(U\) is close in \(C^2\).

Continuous dependence over each bounded optical slab puts the full
core trajectory in an \(O(\delta)\) tube of the entire fixed curve.
Sign reversal preserves that curve. Thus the signed fixed-time samples
at multiples of \(L\) remain in the tube even if timing errors accumulate.
By capture the initial common-generator launch restricts to
\(\mathcal W_w\). Choose the retention radius first sufficiently small
for this argument and the launch chart, then shrink the initial
neighborhood for the forward estimates. Uniqueness of \(r(h),p(h)\)
proves the converse.

The proof uses no assumption of a differentiable nonlinear physical
return on \(C^2\) with values in \(C^2\), no quantitative attraction
radius, and no Stage 4 outcome. In particular the one-return input
radius cannot be inferred to be a retention radius.
