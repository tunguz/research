# Continuum evolution and the physical section

**16 December 2026. Independent computer-assisted argument, unrefereed.**
[Combined record](continuum_proof.json) · [Checker](continuum_proof.py) ·
[Symbolic identities](continuum_algebra.py) · [Tests](../../../tests/test_reduced_continuum_proof.py)

## Conclusion and dependencies

Take the [verified RT solution](rt_proof.md), the
[spatial, trial and phase enclosures](source_proof.md) and the finite
counts, evolution and Gram enclosures of the [spectral calculation](spectral_kernel.md).
In the spherical problem the following implications hold.

* Fixed-time evolution in moving labels is analytic at every integer
  spatial regularity. The physical evolution is continuous at that
  regularity and differentiable with one derivative lost.
* On rising section data in a \(C^1\) ball of radius \(10^{-10}\),
  the [first opposite turn](continuum_return.md) exists and is unique
  with \(|s_{\rm turn}-T|<5.80\,10^{-5}\). This proof uses no numerical
  perturbed first-return packet.
* The [linear source](continuum_source.md) and
  [continuum spectral comparison](continuum_spectral.md) give exactly
  three simple outer directions of the signed fixed-clock evolution
  outside radius .9. Two are gauge directions. The new contour proof
  works using only two half-period bounds on the high-input operator.
* Use fixed \(0<d\le10^{-50}\), \(C^2([0,1+d])\) data and the
  [physical section](section_proof.md) at the rising turn. Locally
  the set retained near the echo is a codimension-one \(C^1\) graph.
  Its signed slope-normalized returns converge exponentially in
  \(C^2\). This is equality of germs with a sufficiently small
  retention tube and then a sufficiently small starting neighbourhood.
  The size of that neighbourhood is not quantified by the first-return
  estimate.

Below we supply the evolution, center regularity, two-space graph and
family estimates. The linked proofs give their individual numerical
and analytic inputs. All wave norms use the maximum of the spatial sup
norms of the indicated derivatives. Here \(\nu\) is the RT scale
parameter, \(L=2\pi\), \(\rho=e^{-\nu L}\), and \(\mu\) denotes the
growing multiplier, near 100.15346556405.

## 1. Recovering the spherical equations

Use central proper time \(u\), areal radius \(r\), and the normalization
of [the RT transfer](rt_geometry.md#transfer-to-the-reduced-sources).
Write \(p=\psi_r,\ l=\psi_u,\ h=(r\psi)_r\). In the metric
\[
 -gB\,du^2-2g\,du\,dr+r^2d\Omega^2
\]
the radial constraints and scalar transport are
\[
 (\log g)_r=2rp^2,\qquad (rB)_r=g,\qquad
 l_r=(Bp_r+B_rp)/2+(Bp-l)/r,\qquad g(u,0)=B(u,0)=1.
\]
The last equation is equivalent to
\(h_u=(B h_r+r B_r p)/2\), hence to
\(\psi_u=(Bp+\int_0^1(Bp)(u,tr)\,dt)/2\) by integration.
In particular \(l(u,0)=p(u,0)\).

For completeness these constraints and the wave equation suffice to
recover **all** Einstein components for the reconstructed profiles.
Let \(a=(\log g)_u,\ b_1=B_u\) and \(E=\operatorname{Ric}-4d\psi^2\),
where the last square denotes the tensor product. In the two base
coordinates the spherical Ricci correction to the two-dimensional
Ricci tensor is \(2\Gamma^r_{ij}/r\), and the angular coefficient is
\(1-g^{rr}+r g^{ij}\Gamma^r_{ij}\). The [direct connection calculation](continuum_algebra.py)
uses \(a_r=4rp l_r,\ (rb_1)_r=ga\) and obtains
\[
 E_{rr}=E_{ur}=E_{ru}=E_{\rm angular}=0,\qquad
 r E_{uu}=b_1-Ba-4r l(l-Bp),\qquad (r^2E_{uu})_r=0.
\]
The bounded right hand side of the middle equality forces the integration
constant to vanish. These are identities in the first jets and \(p_r\).
The time derivatives of \(a,b_1\) cancel. The regularity justifying the
calculation is proved below.

Let \(R_u=-B(u,R)/2,\ s=\log(R_0/R),\ y=r/R\).
The characteristic operator becomes \(B(u,R)/(2R)\) times
\(\mathcal D=\partial_s+(y-b)\partial_y\). Write
\[
 A_i v=\int_0^1t^iv(ty)\,dt,\quad
 w=h_y,\quad n=\psi_y=A_1w,\quad
 g=e^{2y^2 A_1(n^2)},\quad G=g/(A_0g)(1),\quad b=A_0G .
\]
Then \(h-\psi=yn\), \(b(1)=1\), and
\[
 h_s=(b-y)w+yb_y n,\qquad
 \mathcal D w=(2b_y-1)w+\mathcal R,\qquad
 \mathcal R=2yn^3G-3b_y n.                                      \tag{1}
\]
Indeed \(yn_y=w-2n\), \(G_y=2yn^2G\), \(b_y=yS\),
\(S=2A_2(n^2G)\), \(b_{yy}=2n^2G-2S\). These verify (1) by
differentiating the first equation. Conversely prescribe just \(w\).
Integrate \(h_s(s,0)=b(s,0)w(s,0)\), then \(h_y=w\). The residual of
the first equation has zero derivative and zero axis value, so vanishes.
Integrating in \(y\) gives \(\psi=A_0h\) and
\(\psi_s=(b-y)n+A_0(bn)\). Finally \(du/ds=2R/(A_0g)(1)>0\)
recovers the raw chart. The initial constant of \(h\) is the only
scalar-shift freedom. It cannot be chosen anew at every time.

## 2. Regularity at the center

The averaging rule \((A_i v)^{(j)}=A_{i+j}v^{(j)}\) gives bounded
operators on every \(C^k\). The gain in the radial coefficients follows
from the formulas for \(b_{yy}\) and
\[
 \mathcal R_y=(6n^2G-3S)(w-2n)+2n^3G+4y^2n^5G-3b_{yy}n.
\]
The latter identity removes division by \(y\) even for \(k=0\).
Both identities hold first for \(y>0\), then integration gives the
one-sided derivatives at zero. Thus \(b:C^k\to C^{k+2}\) and
\(\mathcal R:C^k\to C^{k+1}\) are locally analytic. Indeed the
values at zero and the displayed derivatives are composed of bounded
averages, products, exponentials and division by a scalar at least one
for real profiles. These explicit operations give uniform bounds
on bounded real sets, including derivatives in the data on smaller
complex tubes. We need no implication in the reverse direction from
arbitrary \(C^k\) profiles of \(n\) to \(C^k\) profiles of \(w\).

The classical \(C^1\) solution constructed in §3 gives \(p\in C^1\)
in both physical variables. The integrated formula for \(l\) gives
\(\psi\in C^2\). To justify a second time derivative of the metric,
integrate by parts using
\[
 4rp\,l_r=(rBp^2)_r+(3B+rB_r)p^2-4pl.
\]
This expresses \(a\) using one boundary term and continuous radial
integrals of \(C^1\) functions, since \(rB_r=g-B\).
It follows that \(g,B\in C^2\) jointly. Only the initial time edge
uses one-sided derivatives.

The radial chart by itself is singular on the axis. Here is an explicit
regular time coordinate for a neighborhood of each interior axis point.
With \(k(t)=p(t,0)^2\), the expansions at fixed \(u\) are
\(g=1+k(u)r^2+o(r^2)\), \(B=1+k(u)r^2/3+o(r^2)\).
Use
\[
 u=t-r+r^3 k_r^{\rm av}(t)/9,\qquad
 k_r^{\rm av}(t)=\int \chi(z)k(t-rz)\,dz
\]
with a smooth compactly supported mollifier of mass one.
Every derivative of positive total order \(j\le3\) of the average
is \(o(r^{-j})\) locally uniformly. Differentiate its scaled convolution
kernel and subtract the constant \(k(t)\) under that integral.
Consequently the cubic correction has exactly the third-order jets at
the axis given by freezing \(k\) there. The change is \(C^3\) on the
closed radial half chart with \(u_t>0\) near zero. Substitution gives
\[
 g_{tt}=-1-4kr^2/3+o(r^2),\qquad g_{tr}=o(r^2),\qquad
 g_{rr}=1+2kr^2/3+o(r^2).
\]
In \(X\in\mathbb R^3\), \(r=|X|\), the mixed components multiply
\(g_{tr}\) by \(X_i/r\), and the spatial correction multiplies
\(g_{rr}-1\) by \(X_i X_j/r^2\). The first two radial derivatives
of the remainders are \(o(r),o(1)\) by the continuous radial jets.
The mixed time derivatives extend as well, since the time derivatives
of the constant and linear radial jets vanish. Thus these components
are \(C^2\) in Cartesian coordinates. For the scalar the first radial
derivative at fixed \(t\) vanishes since \(p=l\) there. This likewise
gives a \(C^2\) scalar. The equations hold at the center by continuity.
The cubic correction is useful because \(t=u+r\) alone can leave
a quadratic mixed radial term whose Cartesian coefficients fail to
have continuous second derivatives.

## 3. A regular evolution with fixed labels

Let \(x=0\) be the chosen generator and \(x=1\) the axis. In
\(X^i=\{(U,j)\in(C^i)^2:U(0)=0\}\) set
\[
 J=e^U/\int_0^1 e^U,\quad I v(x)=\int_x^1 v,\quad Y=IJ,\quad
 n=I(JYj)/Y^2,\quad B=\nu J(1)e^{2I(JYn^2)},\quad K=I(JB)/Y,
\]
\[
 c=K(0),\qquad H_b=2I(JBY^2n^2)/Y^3,\qquad F=Y H_b.
\]
Here \(B\) now denotes the optical coefficient. Since \(Y_x=-J\),
substitution gives \(n=A_1w\) in the pullback \(w(s,Y)=j\).
With \(ds/d\tau=c\), the optical equations are
\[
 (\partial_\tau+\nu x\partial_x)(U,j)=
 (F(0)-F,\ (2F-c)j+(2Bn^2-3H_b)Yn)=:\mathcal G(U,j).            \tag{2}
\]
To check this independently, note \(B=cG,\ K=cb,\ F=cb_y\);
indeed \(B\) is proportional to \(g\) and averaging \(B\) gives \(c\).
The \(F\) identity uses \(Y(B-K)=2I(JBY^2n^2)\).
Thus \(\int JF=c-\nu J(1)\). Differentiating the normalization
of \(J\), with the endpoint term from \(\nu x\partial_x U\), gives
\[
 (\partial_\tau+\nu x\partial_x)\log J=c-\nu-F,\qquad
 (\partial_\tau+\nu x\partial_x)Y=cY-K.
\]
The second follows by differentiation in \(x\) and its value at zero.
This proves (1) from (2) and \(ds/d\tau=\nu J(1)/b(0)>0\).
It also gives the squared-Jacobian linear conjugation in
[the source calculation](continuum_source.md).

Factor \(Y=(1-x)\int_0^1 J(1+t(x-1))dt\). In every quotient in
(2) the powers of \(1-x\) cancel by the same substitution. The
denominators are separated from zero near a real bounded \(C^0\)
tube. These averages are bounded on every \(C^i\). For the free
dilation \(D_a z(x)=z(ax)\) solve
\[
 z(t)=D_{\exp(-\nu t)}z_0+
 \int_0^t D_{\exp(-\nu(t-r))}\mathcal G(z(r))\,dr.
\]
The dilation is strongly continuous by uniform continuity of each
derivative, and has norm at most one. On a short fixed slab the
right hand side contracts on a closed ball around the free path,
using a bound on the data derivative of \(\mathcal G\) times the slab
length. The iterates are analytic in the data and converge uniformly
on a smaller complex ball, proving analytic dependence as paths in
\(X^i\). Finitely many subdivisions around a regular solution suffice.
For \(i\ge1\) differentiating time gives a continuous derivative into
\(X^{i-1}\). The same argument applies to data derivatives on the
smaller tube. If \(X^{i-1}\) is bounded, the product rule gives
\(\|\mathcal G(z)\|_i\le C(1+\|z\|_i)\), since at most one factor
carries the entire top derivative. Grönwall and induction propagate
each finite regularity on a bounded real \(X^0\) tube. A bounded
solution has a strong limit at a finite endpoint by dominated
convergence in the integral formula, so it can restart.

Conversely solve for the backward characteristic foot \(\xi(s,y)\)
of (1) in the initial labels. No inward velocity estimate in the
interior is required. At 1 the boundary is characteristic and at 0
the velocity is negative, so backward characteristics remain on the
core. The foot satisfies \(\mathcal D\xi=0\), \(\xi_y<0\),
\(\xi(s,1)=0\). Let \(a(s)=\xi(s,0)\). Then \(a'=b(0)\xi_y(s,0)<0\).
With \(x=\xi/a,\ \tau=-\log(a)/\nu\), the inverse radius satisfies
(2)'s transport law, including \(ds/d\tau=\nu J(1)/b(0)\).
Differentiation gives \(U=\log(J/J(0))\) and the first equation of
(2). In particular, if \(w\) stays bounded on a finite physical slab,
\(\partial_y(y-b)\) is bounded, so the variational equation for the
foot bounds \(-\xi_y\) above and below by positive constants.
As \(a=\int_0^1-\xi_y\), both clocks and \(U\) remain regular.
This proves the continuation criterion used by the first-turn proof.
Uniqueness follows either by this construction or by subtracting
(1) on one solution's characteristics and using the other solution's
bounded slope.

For the top derivative when \(w\) is only \(C^1\), differentiate
the integrated equation on the foot interval, including the first
variation of the characteristic flow. Dividing by its positive
Jacobian gives the slope's integrated equation with diagonal
\(3b_y-2\) and forcing \(2b_{yy}w+\mathcal R_y\). The derivative
of the perturbed slope in space is never used. This justifies the
fourth comparison row of [the return proof](continuum_return.md).

For \(i\ge1\), changing from optical to fixed physical time and
inverting \(Y\) is continuous on \(C^i\) and \(C^1\) into \(C^{i-1}\).
For time evaluation use the time derivative just proved and its
uniform bound on data differentials. For space composition write the
increment as an integral of the first derivative on the argument
segment. Through order \(i-1\), continuity of the fixed top derivative
and a bound on the varying top derivative control the remainder.
The inverse variation is \(-(\delta Y/Y_x)\circ Y^{-1}\).
Here \(Y\) gains one derivative. This proves the stated loss and
identifies the linearized evolution at the smooth base by density.
In particular the event time is a \(C^1\) scalar function already on
\(C^1\) profiles, by axis evaluation and the implicit function theorem.
Differentiating the output slope uses \(C^2\) inputs.

## 4. Linear evolution, gauges and the core graph

At the smooth base the fixed-\(s\) linear equation has the transport
and diagonal of (1), plus
\[
 (Db\,v)w_y+2(Db_y\,v)w+D\mathcal R\,v .
\]
Here \(D\) means data derivative. The gain in §2 and the smooth base
give a full derivative of gain on each integer level. In the label
coordinate a variation is conjugated by \(J^2 v(Y)\) using the
**background** \(Y\). Its scalar growth is \(c-2\nu\). The signed
period thus has free part \(-q_0D_\rho,\ q_0=e^T\rho^2\).
[The source proof](continuum_source.md) checks the precise derivative,
matrix convention, orthogonal projections and panel endpoints.
[The spectral proof](continuum_spectral.md) supplies the integrated
outgoing trace on the anchored Sobolev space, the compact perturbation,
the exterior rank and consistent projections. It also gives the
direct proof of the growing line without using the count.

Write \(\mathcal E_t\) for (2)'s flow and \(\mathcal S(U,j)=(U,-j)\).
The time-\(L\) signed map \(\mathcal F=\mathcal S\mathcal E_L\)
is analytic in \(X^1\) and \(X^2\) near the compact curve of fixed
states \(z_\theta\). This curve is analytic in phase from the RT
extension and the strictly positive Jacobian. It has period \(2L\)
and no second occurrence of \(z_0\) in a period by the two simple
oppositely oriented turns. In particular its tangent is nonzero.
[Section proof §§1–3](section_proof.md) identifies the quotient by
label variation and phase, and computes the action on the kernel.
At zero the neutral tangent is simple. The two expanding eigenvalues
are \(\rho^{-1}\) and \(\mu\), both simple. The stable radius is below
.9 at both levels. The splitting into these three spaces agrees on
the intersection. The argument uses no unstable eigenfunction
analyticity and no backward physical flow.

Here is a direct construction and capture argument for the core graph
needed in [the launch proof](section_proof.md). Use the same notation
at either regularity. Set \(A_\theta=D\mathcal F(z_\theta)\) and
\(H_\theta(v)=\mathcal F(z_\theta+v)-z_\theta-A_\theta v\).
Write \(S_\theta\) for the stable projection and \(C_\theta=1-S_\theta\).
For small real \(\theta\) the three simple values are constant by
cyclic interchange of the bounded segment factors and scalar reversal.
Resolvents vary analytically near the separating circles by the
Neumann series. Thus the finite projections and eigenvalues extend
analytically to a small complex disk, with eigenvalues still constant
by uniqueness. Uniform stable powers are bounded by \(C\beta^n\) on
\(\beta=37/40\) via the resolvent integral. Inverse powers on the other
three lines are uniformly bounded. Here \(C\) can depend on the
regularity. No Hilbert-space power constant is imported.

Use the sequence space \(\sup_n\alpha^{-n}\|\xi_n\|<\infty\),
\(\alpha=19/20\). For \(b\) in the stable space define
\[
 \xi_n=A_\theta^n b+
 \sum_{j<n}A_\theta^{n-1-j} S_\theta H_\theta(\xi_j)
 -\sum_{j\ge n} A_\theta^{n-1-j} C_\theta H_\theta(\xi_j).
                                                               \tag{3}
\]
Identify the varying stable space with that at zero by restricting
\(S_\theta\) to the original space. This is invertible onto its image
and onto the new space since
\(S_\theta S_0+C_\theta C_0\) is close to identity.
For the past and future convolution operators the geometric factors
are \(1/(\alpha-\beta)=40\) and \(1/(1-\alpha)=20\),
before the fixed projection and power constants. These estimates
also give locally uniform convergence of the operator series in
phase. The pointwise Taylor series of \(H_\theta\) is analytic in the
sequence ball, with derivative zero at the origin. Subtracting the
right side from the left gives identity derivative in \(\xi\). The analytic implicit function theorem solves (3). Subtracting
consecutive rows gives the actual recurrence and \(S_\theta\xi_0=b\).
The initial-state parametrization \(z_\theta+\xi_0\) has derivative
\(z'_0\,d\theta+db\) at zero. Projecting onto the original center
and stable space is therefore a local diffeomorphism. The image
\(\mathcal W_i\) is a codimension-two graph and its iterates converge
to their limiting phase with error \(O(\alpha^n)\).

To verify capture, on the stable part take the equivalent norm
\(\sup_{n\ge0}\alpha^{-n}\|A_0^n b\|\) and use the maximum of
absolute coordinates on the three real lines. For the product maximum
norm the stable and central action has norm at most one. The expanding
part increases every norm by at least \(\rho^{-1}>2\).
Choose a convex ball on which \(\|D\mathcal F-A_0\|\le e\) with
\(1+e<\rho^{-1}-e\). Pair each starting point with the graph point
having its same stable and central projections. Their difference
starts in the expanding plane. As long as the two inputs lie in the
ball, expansion dominates the difference of the other coordinates
and grows by at least \(\rho^{-1}-e\). If the initial difference
is nonzero, stop as soon as its norm reaches a fixed small \(a>0\).
The overshoot is at most \((\|A_0\|+e)a\). Choose \(a\) first so
this stays in the chart. Shrink the starting neighborhood so that
the graph orbit stays within \(a/10\) of \(z_0\) by (3).
At crossing the expanding projection relative to \(z_0\) is at least
\(9a/10\). Any curve point within \(a/4\) must have phase \(O(a)\)
modulo the period by compact separation and the nonzero central
derivative. Its expanding part is \(O(a^2)\), impossible for small
\(a\). This proves the required tube statement even in the presence
of accumulated phase drift.

An \(X^2\) graph orbit near zero stays within the required \(X^1\)
tube, so \(\mathcal W_2\subset\mathcal W_1\) locally. The common
expanding projection and directions identify the preimage of the
weaker graph in \(X^2\) as a graph over the same stronger stable and
central space. The value at each base point is unique. Hence their
germs agree. The [physical transfer](section_proof.md#5-launch-physical-events-and-convergence)
can now use the weak graph for the implicit differentiation of a
variable-radius launch and the strong graph for convergence. Its
weighted exterior norm controls the collar without any smallness
assumption about an unknown constant times the collar width. Its
converse constructs a common ray from the physical backward feet
and controls their normalized relabellings. This gives one scalar
condition in the slope section, with positive transverse coefficient \(\eta\) satisfying
\(|\eta-1|<2.32\,10^{-15}\) in the chosen family parameter.

## 5. Separate implication for the positive trajectory

The positive-family small-amplitude argument needs the evolution
lemmas and the direct growing line. It has no need for (3).
In the fixed initial background labels \(\mathcal J\), put
\(F_0=\mathcal J(w_0-f)\), \(h_0=\|F_0\|_\infty\),
\(d_0=\|F_0'\|_\infty\), and let \(F_+\) denote the signed
fixed-\(T\) error. A small \(h_0\) suffices for a whole slab by the
\(X^0\) argument and positivity of \(c\), regardless of \(d_0\).
Subtracting (1) along the true foot puts a forcing of \(C^1\) norm
\(O(\|\Delta w\|_\infty)\) besides the true diagonal, by §2.
Thus \(\|\Delta w\|_\infty=O(h_0)\) and
\(\|\Delta w_y\|_\infty=O(d_0+h_0)\) through the slab.
Moving the velocity perturbation back to the reference side costs
\(O(h_0(d_0+h_0))\). The other nonlinear remainders are \(O(h_0^2)\)
in sup norm by the analytic radial estimates.

Let \(\phi\) be the true backward physical foot and
\(\Phi=Y_0^{-1}\phi Y_0\). The velocity is \(O(h_0)\) close in
\(C^2\), so both foot variations through order two differ by
\(O(h_0)\) from the reference. In the highest derivative term first
compare velocities at a common point, then evaluate the smooth
reference at different points. This gives
\(\Phi=\rho\,\mathrm{id}+O(h_0)\) in \(C^2\).
Along a characteristic the homogeneous multiplier is \(e^T\phi'^2\).
The signed homogeneous term is therefore exactly
\(-e^T(\Phi')^2F_0(\Phi)\). The remaining integrated terms cost
\(O(h_0)\) in \(C^1\). Consequently
\[
 \|F_+\|_\infty\le C h_0,\quad
 \|F_+'\|_\infty\le(q_0\rho+O(h_0))d_0+C h_0,\quad
 \|F_+-AF_0\|_\infty\le C h_0(d_0+h_0).
\]
These estimates justify [the uniform small-family iteration](operator_transfer.md#7-one-real-family-up-to-the-first-quantitative-reset)
on genuine smooth trajectories. No same-norm Fréchet derivative on a
uniform ball is invoked. The later finite-amplitude and exterior
comparisons remain independent steps.

## Replay and limits

Use the existing project environment from the repository root.

~~~sh
.venv/bin/python -B output/verification/reduced/continuum_proof.py
.venv/bin/python -B output/verification/reduced/continuum_proof.py --rebuild --workers 10
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_continuum*.py tests/test_reduced_section_proof.py
~~~

The short check authenticates the two upstream proofs and their join,
replays the algebra, ordered turn propagation, high-mode weight and
spectral comparison, and recomputes the section jets and margins.
The rebuild additionally regenerates the 393,216-cell return enclosure,
the source identities and matrix joins, the high-mode slabs and the
16,384 optical phase windows. The spectral and section arguments use
the previously certified RT and finite source inputs. To regenerate
those too, see [RT replay](rt_proof.md#replay) and
[source replay](source_proof.md#replay). The finite comparison matrices
are used on a closed interval. Their endpoint bytes differ, as tracked
by the [matrix check](continuum_source.json). No periodic extension
of those matrices is used in the proof.

The checker tests the numerical premises, symbolic identities and
strict margins in this argument. The function-space arguments require
mathematical review. The software relies on the integer, Arb, SymPy
and finite-comparison arithmetic assumptions of the linked calculations.
This is a local result. It gives neither a global characterization of
threshold data nor a proof of negative-side dispersion.
