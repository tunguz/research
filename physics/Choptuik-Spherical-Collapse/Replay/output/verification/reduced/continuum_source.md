# The fixed-clock source on the background cone

[Checker](continuum_source.py) · [Record](continuum_source.json) ·
[Tests](../../../tests/test_reduced_continuum_source.py)

This supplies the source and projection hypotheses of
[operator transfer §§2–3](operator_transfer.md#2-the-linear-equation-and-the-one-boundary-trace).
Use the [RT chart](rt_geometry.md#transfer-to-the-reduced-sources) and
the [physical equation (1)](operator_transfer.md#1-two-clocks-and-the-radial-gain).
The numerical inputs are the
[RT proof](rt_proof.md) and the [source enclosures](source_proof.md).
In particular the nonlinear existence, time evolution and spectral
comparison are separate steps.

## 1. Fix which clock and which labels are varied

Let \(R=r(u,0)\), \(s=\log(R_0/R)\), \(y=r/R\). On an outgoing ray
write \(x=v/u\) and let \(\tau\) denote RT time at the **cone** end.
Then \(u=-2e^{-\nu\tau}\). Along the incoming characteristics \(v\)
is constant, so \(x_\tau=\nu x\). Write \(\mathcal T=\partial_\tau+
\nu x\partial_x\). The RT formulas give
\[
\begin{aligned}
q_i&=\omega_i(\tau-\log(1+x)/\nu,(x-1)/(1+x)),&
c&=ds/d\tau=\nu-\omega_2(\tau,+1),\\
h&=q_2/[\nu(1+x)],& E&=\exp(-\int_0^x h),\\
Y&=(1-x)E,&J&=-Y_x=E(1+(1-x)h),\\
n&=-q_4/(\sqrt2\,\nu(1+x)J),&w&=2n+Y n_y .
\end{aligned}
\]
The interior argument is reflected and the clock uses the positive
endpoint. With \(b=A_0G,\ A_i a=\int_0^1 t^i a(ty)\,dt\), an incoming
ray has \(dy/ds=y-b\). Thus \(\mathcal T Y=c(Y-b)\), and the commutator
with \(\partial_x\) gives \(\mathcal T\log J=c(1-b_y)-\nu\).
At \(x=1\), \(Y(\tau,1)\equiv0\), so \(cb(0)=\nu J(1)\).
This proves the normalization \(c=\nu J(1)\int_0^1g\,dy\) used for
the strip metric.

For a differentiable variation write \(u_1=\delta w|_{s,y}\).
The clock \(s\) is fixed at both ends and the evaluating function
\(Y(\tau,x)\) is kept equal to its **background** value. The same
linear equation defines the variation for smooth directions by
differentiating the physical equation. Equivalently one can
differentiate \(w_\epsilon(s,Y_\epsilon)\) and subtract
\(w_y\,\delta Y\) as well as \(w_s\,\delta s\) if the time changes.
The derivative of a moving-label field alone would contain extra
terms. Smooth background coefficients suffice for the fixed equation.

Set \(d=\delta n,\ D=\delta G,\ B=\delta b,\ S=b_y/y,\ F=\delta S\).
Then \(n=A_1w\), \(G=g/\int_0^1g\), \(g=\exp\int_0^y2r n^2\,dr\)
give, with all integrals in physical radius,
\[
\begin{aligned}
d&=A_1u_1,\quad l=\int_0^y4rn d\,dr,\qquad
D=G(l-\int_0^1 Gl\,dy),\qquad B=A_0D,\\
S&=2A_2(n^2G),\qquad F=2A_2(2nGd+n^2D).
\end{aligned}
\]
For \(S\), integrate \(G_y=2yn^2G\) in \(G-b\), then use \(yb_y=G-b\).
All averages extend to \(y=0\). Differentiating (1) yields
\[
(\partial_s+(y-b)\partial_y)u_1=(2b_y-1)u_1+L,\quad
L=w_yB+y(2w-3n)F+y(6n^2G-3S)d+2yn^3D.
\]
In particular the velocity variation contributes **plus** \(w_y B\).

To justify this differentiation, take a classical perturbed solution on
the same regular slab and put \(a=\widetilde w-w\). Use tildes for its
coefficients and \(\Delta\) for their differences. Subtraction gives
\[
(\partial_s+(y-\widetilde b)\partial_y)a=
(2\widetilde b_y-1)a+\Delta b\,w_y+2\Delta b_y\,w+\Delta R.
\]
On a fixed small \(C^{i+1}\) tube, \(i\ge0\), the right side is
bounded at that level by \(C\|a\|_{C^{i+1}}\), using the smooth
background and the analytic averages. Differentiating the characteristic
integral through order \(i+1\) gives the same estimate for the
commutator since each differentiated velocity term uses at most
\(i+1\) derivatives of \(a\). The backward characteristics stay in
the core. Grönwall and continuation in the tube give
\(\sup_s\|a\|_{C^{i+1}}\le C'\|a(0)\|_{C^{i+1}}\) for small data.
Move the transport difference back to the right. The new product
\(\Delta b\,a_y\) costs \(O(\|a\|_{C^{i+1}}^2)\) at level \(i\).
All other Taylor remainders have the same bound by local analyticity.
Subtracting the linear solution with initial input \(a(0)\) and applying
Grönwall in \(C^i\) now proves differentiation with one derivative of
loss. The bounded extension of the linearized equation on \(H\) below
does not presume nonlinear differentiability on the \(H\) ball.

For \(f=J^2u_1(Y)\), use the background identities twice to get
\[
\mathcal T f=(c-2\nu)f+Nf,\qquad Nf=cJ^2 L(Y).
\]
The factors of \(b_y\) cancel. No Jacobian is varied in this conjugacy.
Under \(\tau\mapsto\tau+2\pi\), \(n,w\) and \(D,B,F\) change sign,
while \(d,J,G,S,c\) are unchanged at fixed input \(f\). Thus \(N\)
is periodic. Factoring out the scalar growth contributes
\(q_0=\exp(T-4\pi\nu)\) over the comparison interval. The sign of
the returning wave is a separate minus at its endpoint.

## 2. Match the radial calculation and its two endpoints

Put \(t=1-x,\ H_j a(x)=\int_0^1r^j a(1-rt)\,dr\).
At \(Y=tE\) the change from \(dy\) to \(-J\,dx\) gives
\[
(A_j a)(Y)=E^{-j-1}H_j(E^j J\,a(Y)).
\]
Apply this with \(u_1(Y)=f/J^2\). The exact formulas in the
[spatial calculation](spatial_algebra.py) become
\[
\begin{aligned}
d&=E^{-2}H_1(Ef/J),&
l&=\int_x^1 4Y n Jd,\qquad
D=G(l-\int_0^1 JGl),\\
B&=E^{-1}H_0(JD),&
yF&=2t E^{-2}H_2(E^2J(2nGd+n^2D)),\\
yS&=2t E^{-2}H_2(E^2Jn^2G),&
w_y&=-w_x/J .
\end{aligned}
\]
The background metric is \(g=\exp\int_x^1 2Y n^2J\) with denominator
\(\int_0^1Jg\). The checker runs the actual background and column
functions over symbols, testing 15 derivative, integral, exponential,
average and endpoint operations against these changes of variables.
Its final expression is compared with direct differentiation of (1).

At \(x=1\), \(d=u_1(0)/2,\ B=D(0)\) in physical coordinates and
\(L(0)=w_y(0)D(0)\). At the opposite end \(x=0,\ Y=1\),
normalization gives \(B(1)=\int_0^1D=0\). Thus the output anchor is
\[
(Nf)(0)=cJ(0)^2\big[(2w-3n)F+(6n^2G-3S)d+2n^3D\big]_{y=1}.
\]
In particular the vanishing of the mean is used at the cone only.
The spatial Gram uses the computed full anchor, retaining its enclosure
error.

The [high-mode fields](high_source_fields.py) instead use \(a=2^v\)
for \(0\le v\le1\), \(x=2/a-1,\ t=2-2/a\). The reflected spatial
argument is \(1-a\), the relative time is \((v-1)\log 2/\nu\), and
\(t_v=(1+x)\log2\). Hence
\[
J/E=1+(a-1)q_2/\nu,\quad Y_v n=-(\log2/\nu)q_4/\sqrt2,\quad
J_x=-J_v/t_v,\quad J_{xx}=(J_{vv}+(\log2)J_v)/t_v^2 .
\]
The cone clock still uses the unreflected endpoint with no time shift.
In the [strip calculation](strip_source.md) the variable is instead
\(z=(1-x)/(1+x)\). Substituting in \((\log g)_x=-2YJn^2\) gives
\((\log g)_z=zq_4^2/[\nu^2(1+z)(J/E)]\). The normalization from §1
gives \(G=(\nu/c)J(1)g\) on the real solution. The holomorphic
surrogate only needs to agree on the true field there.

## 3. Regularity and the signed high estimate

The averages are bounded on every \(C^i\) by differentiation under
their integrals. For \(L_y\) the only first derivatives of lower
regularity variations occur in \(y d_y=u_1-2d\) and
\(yF_y=4nGd+2n^2D-3F\). Also \(B_y=yF\),
\(D_y=2yn^2D+4ynGd\). Thus \(L_y\) is a bounded expression at level
\(C^i\) through \(u_1\) at that same level, extending to both ends by
integration. This proves the gain \(N:C^i\to C^{i+1}\). It also proves
operator norm continuity in time at these levels since the pulled back
expressions contain only fixed averages of the input and smoothly
varying coefficients. On
\(H=\{f\text{ absolutely continuous}, f'\in L^2\}\), with
\(\|f\|_H^2=|f(0)|^2+\|f'\|_2^2\), one has
\(|f(x)|^2\le(1+x)\|f\|_H^2\). Hence \(N\) is bounded on \(H\) and
compact there by the compact embedding into \(C^0\). The analytic
background diffeomorphism and its inverse act boundedly on \(H\)
by the chain rule, the positive lower bound for \(J\), and bounded
endpoint evaluation. No operator norm continuity of translations
on \(H\) is used.

For the [signed bound](high_source.md#two-variations-and-the-signed-form)
put \(k=J^2L(Y)\). Differentiating exactly gives
\[
k_x=2JJ_x L-J^3L_y,\qquad
k_{xx}=2(J_x^2+JJ_{xx})L-5J^2J_xL_y+J^4L_{yy}.
\]
In \(L_y\) eliminate \(F_y,d_y\) as above. Differentiate this expression
once more, now retaining \(F_y\) to avoid a singular estimate.
Substitute \(u_1=f/J^2,\ u_{1,y}=2J_xf/J^4-f_x/J^3\). Write
\(k_{xx}=V+c_0 f+c_1 f_x\) where \(V\) collects \(B,F,d,D,F_y\).
On \(QH\), the two endpoint values of \(f\) vanish, so
\[
\operatorname{Re}\langle f,k\rangle_H=
\int_0^1(-c_0+\tfrac12(c_1)_x)|f|^2
-\operatorname{Re}\int_0^1\overline f V .
\]
The symbolic check compares every signed coefficient with
[high_source.coefficients](high_source.py) before magnitudes are taken,
including its alternative expressions under interval intersection.
The identity first applies to smooth high inputs. Approximation by high
polynomials in \(H\) suffices to pass the resulting uniform form bound to
all inputs. The bound from \(L^2(dx)\) to \(H\) similarly extends by
density. Neither requires an independent pointwise bound on \(f_x(1)\).

The transformed norm, joint high norm and logarithmic source bound
are respectively below \(180.956,\ .119365,\ .019180\) before adding
dilation or spectral weight. Integrating the pointwise estimate on \(f\)
adds a factor \(\sqrt{3/2}\) to the first bound, giving the recorded
\(H\to H\) upper below \(221.625\) using unrounded values.

## 4. Projection, comparison source and phase

Use shifted Legendre polynomials \(p_i(x)=P_i(2x-1)\). The anchored
orthonormal basis is \(a_0=1,\ a_{i+1}=\sqrt{2i+1}\int_0^x p_i\).
Its completeness follows by density of polynomials for the derivative.
The projection \(P_d\) uses indices \(0,\ldots,d\). Coefficients of
positive index extend to continuous inputs by integrating by parts
against the polynomial. Hence finite sources \(B_f P_{80}\) also
have the gain above. For \(Q=1-P_{80}\) one has \(f(0)=0\) and
\(\int_0^1 f'=0\) on \(QH\), proving \(f(1)=0\). Orthogonality
removes precisely \(p_0,\ldots,p_{79}\) from the derivative. This
is the projection in the [Hardy kernel](high_source_hardy.py).
The checker verifies its two moment multiplications by \(1-r\) as
exact polynomial identities in the moving lower limit, then replays
the projected bounds at all 8,192 mesh points.

For \(1\le i<j\le80\) the normalized dilation entries are
\(-\nu\sqrt{(2i-1)(2j-1)}\), with diagonal \(-\nu j\) and constant
row and column zero. Indeed
\((xp_j)'=(j+1)p_j+\sum_{i<j}(2i+1)p_i\) by integration by parts.
For smooth high functions the bulk term of the same integration
vanishes because \(xp_i'\) has degree at most 79. The upper endpoint
leaves \(-\nu e f_x(1)\), \(e_j=\sqrt{2j-1}\) for \(j\ge1,\ e_0=0\).
The general trace is integrated in time as in
[operator transfer §2](operator_transfer.md#2-the-linear-equation-and-the-one-boundary-trace).
The checker reconstructs the basis over the rationals in monomials,
tests its Gram and dilation through the first high degree, changes to
Chebyshev coordinates and verifies every rounded basis entry, trace and
finite generator entry. It also checks the 57,600 moment enclosures
for the full residual derivative in the spatial Gram.

Use time \(\tau_0+r\), \(\tau_0=1244678822333071/2^{48}\),
\(0\le r\le2\pi\). A binary matrix \(M_j\) acts by
\(a_b\mapsto\sum_i a_i(M_j)_{ib}\). Thus the [spatial worker](spatial_source.py)
multiplies the basis matrix on the right by \(M_{4j}\), subtracting
each column from the **entire spatial output** of \(N\).
This estimates \((N-B_fP_{80})P_d\) without any output projection.
The matrices are proposals. Their identification with the exact source
uses this residual, so they need not equal the exact Galerkin compression.
On each of 2,048 panels interpolate the three consecutive frames
\(M_{2j},M_{2j+1},M_{2j+2}\) quadratically at local coordinates
\(0,1/2,1\). Reversing this polynomial gives precisely the three
generator coefficients of [the panel integrator](spectral_kernel_panels.py).

**Endpoint convention.** The first and last frames have different bytes.
Use both, on one closed comparison interval. The [Fourier fit](spectral_kernel_time.py)
checks the discrepancy at all 4,097 frames, including both ends.
The periodic functions used for interpolation are the auxiliary source
and the degree-100 Fourier fit. The polynomial panel comparison itself
needs no seam identification. The true rising phase is later than
\(\tau_0\) by less than \(1.762\,10^{-13}\). The extension past the
last frame in the forward argument uses the true periodic evolution.

The checker independently recovers the binary words by four cumulative
sums modulo \(2^{64}\). It checks every knot hash against its ordered
ledger row and the 128 overlapping groups of 33 frames against the
finite integrator's input digest. It recomputes the full-output
inequalities of [the continuous cover](source_proof.md) for all five
prefixes. Restricting the last three prefixes to disjoint input bands
gives the following valid upper bounds.

| Basis indices | Full radial discrepancy |
|---|---:|
| 0–48 | 0.000001491869 |
| 49–64 | 0.000188281 |
| 65–80 | 0.018734477 |

The saved values retain the unrounded enclosures. Real Gram bounds
apply also to the complexified spaces by splitting into real and
imaginary parts. The energy identity already takes real parts.

## Replay

~~~sh
.venv/bin/python -B output/verification/reduced/continuum_source.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_continuum_source.py
~~~

The optional **--check** mode authenticates the saved record only.
This interface check uses the pinned source and RT reports. To repeat
the underlying RT inversion, radial knots, interval slabs and finite
integration use the separate rebuild commands in
[RT proof](rt_proof.md), [source proof](source_proof.md#replay) and
[spectral kernel](spectral_kernel.md#scope-and-replay).
