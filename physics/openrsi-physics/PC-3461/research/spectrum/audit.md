# An invariant gravitational mode below the AdS₂ bound

**Computer-assisted result.** There is a regular, even, order-one solution at
\(\Lambda=-1,\ c=1,\ \tau=G''''(0)/G(0)=-6\) for which the lowest torus-invariant
eigenvalue of the Durkee–Reall gravitational angular operator satisfies
\[
                     \lambda_{\min} < -0.25045 < -1/4 .
\]
Here \(G'''/G\) has exactly one simple zero, at the center. Thus the geometry
is genuinely non-affine. The same construction verifies an exact regular
order-one background at \(\tau=4\). The trial bound in this note is for
\(\tau=-6\) alone. Both results use interval arithmetic and the analytic
arguments below. Neither is formalized in Lean.

The angular eigenvalue is \(\mu^2-q^2\) in the separated AdS₂ equation.
The conclusion is a violation of the effective Breitenlohner–Freedman bound
in this sector. It establishes neither an asymptotically AdS black-hole
exterior nor a growing solution with prescribed global boundary conditions.
The Weyl variable also misses algebraically special perturbations, including
motions within the near-horizon family, as explained after (2.24) of
[Durkee and Reall](https://arxiv.org/pdf/1012.4805#page=8).

## Reproduction

Run from this directory with assertions enabled. The two certificate scripts
need only Python and python-flint (tested with 0.6.0).

~~~sh
python3 -B audit_existence.py
python3 -B audit_bound.py
~~~

The input files [audit_profiles.json](audit_profiles.json) and
[fourier_profiles.json](fourier_profiles.json) supply initial guesses and
explicit comparison polynomials. The scripts read decimal strings into Arb.
No residual or precision claim in those files is assumed. The
[existence checker](audit_existence.py) uses 224-bit balls, with midpoint
extraction only to select fixed polynomials. The
[quadrature checker](audit_bound.py) uses 144-bit balls.

## 1. Existence proof

Write \(I\) for integration from zero, \(G\) even, \(W\) odd with \(W_1=\tau\),
and subscripts for ordinary power coefficients. Use
\[
 D(H)=6(I^2 H-(I^2 H)(1)),\qquad Q=1-x^2+D(G),\quad B=Q/(1-x^2).
\]
Let \(L\) be the even degree-18 polynomial with constant term 1 selected
by the reciprocal-series recurrence in the checker. Its purpose is to make
\(LQ\) close to \(Q(0)(1-x^2)\). Form
\[
 E=L[QW''+4Q'W'+(28G-6)W].
\]
Index coordinates by \(j=0,2,3,4,\ldots\), using even slots for \(G\)
and odd slots for \(W\). Define the residual \(F\) by
\[
 F_0=E_1,\quad F_2=G_2+\tau Q(0)/20,\quad
 F_{j\ \rm even,\ j\ge4}=G_j-(I^3 GW)_j,\quad F_{j\ \rm odd}=E_j .
\]
Vanishing gives \(G'''=GW\). Since \(L(0)=1\), the bracket in \(E\)
vanishes identically. It is the derivative of \(QW'+3Q'W+10G''\), whose
constant term vanishes by \(F_2=0\). These are exactly the
[reduced equations](../../SOLUTION.md#the-equations-and-conventions).

### Validated inverse and tail

Use the complete sequence space of corrections \((H,U)\), with \(U_1=0\),
and norm
\[
 \max_j\{r^j|H_j|/s,\ r^j|U_j|\},\qquad r=1.16,\quad s=10^{-3}.
\]
All such series are analytic on \(|x|<r\). Write \(|p|_r=\sum |p_j|r^j\).
Five finite Newton steps with midpoint rounding select a polynomial center
\((G,W)\) through degree \(N=101\). In the bounds below \(G,W,Q\) denote
the center data and \(b=Q(0)>0\). Use the map \(y\mapsto y-AF(y)\).
On rows and columns through \(N\), \(A\) is the exact inverse of the center
Jacobian block, enclosed with Arb. On higher rows it is diagonal with entries
1 for \(G\) and \(-1/[bj(j+7)]\) for \(W\). The preconditioned map is
defined coefficientwise. The following row estimates make it well defined
and Lipschitz on the closed ball of radius \(\rho=10^{-14}\).

* The center residual is polynomial, so all rows of \(AF\) are evaluated.
  The low-to-low derivative of the map vanishes exactly. The only influences
  of higher coefficients on low rows are \(U_{N+2}\) and the constant term
  of \(D(H_{\rm high})\). For unit corrections their magnitudes are at most
  \(r^{-N-2}\) and \(6sr^{-N-1}/[(N+2)(N+3)(1-1/r)]\). The checker multiplies
  the corresponding two columns by the inverse before taking absolute values.
* For even tail rows the derivative norm is at most
  \(r^3(|W|_r+|G|_r/s)/(N-1)^3\) by triple integration.
  For odd tail rows use
  \(T=LQ-b(1-x^2),\ D_1=4LQ'+8bx,\ M=L(28G-6)\).
  The diagonal of \(b[(1-x^2)U''-8xU']\) cancels exactly.
  Its upper shift costs at most \(r^{-2}\), since
  \((j+2)(j+1)\le j(j+7)\). The full bound is
\[
 r^{-2}+\frac1b\left[
 \frac{|T|_r}{r^2}+\frac{|D_1|_r}{rN}+\frac{|M|_r}{N^2}
 +\frac{s|L|_r}{N^2}
   \left(6(1+r^2)|W''|_r+24r|W'|_r+28|W|_r\right)\right].
\]
  Here \(|D(H)|_r\le6s(1+r^2)\) by summing
  \(1/[(j+1)(j+2)]\), and the weighted supremum of coefficients
  of \(D(H)'\) is at most \(6sr\).
* The only nonlinearities are quadratic. On two unit corrections the
  second derivatives of \(F_j\), multiplied by \(r^j\), are bounded by
\[
 h_j=\begin{cases}
 0&j=2,\\
 2sr^3(j+1)/[j(j-1)(j-2)] &j\ge4\text{ even},\\
 2s|L|_r\big(6(1+r^2)(j+2)^2/r^2+24(j+2)^2+28(j+1)\big)
 &j\text{ odd}.
 \end{cases}
\]
  Use the odd formula at \(j=1\) for slot 0 with weight \(r\).
  Indeed \(D(H)U''\) uses the preceding coefficient sum, and
  \(4D(H)'U'\) uses at most \(j+1\) terms each bounded after weighting
  by \(24s(j+1)\). The remaining products use the same term count.
  Apply the entrywise absolute inverse to the unweighted bounds in low
  rows. The extra derivative bounds in the tails are
  \(\rho h_{N+1}/s\) and \(\rho h_N/(bN^2)\) by monotonicity.

| \(\tau\) | \(\|AF\|\) upper | low rows | even tail | odd tail |
|---:|---:|---:|---:|---:|
| −6 | \(7.14\,10^{-18}\) | 0.717 | 0.000780 | 0.805 |
| +4 | \(1.38\,10^{-19}\) | 0.717 | 0.000668 | 0.791 |

The scripts check the weaker common bounds \(10^{-16}\) and 0.81.
Since \(10^{-16}+0.81\rho<\rho\), the contraction theorem gives an
exact solution inside each ball. The injectivity of \(A\) implies \(F=0\).
This gives local uniqueness in each ball. No path from either ball
to a homogeneous seed is required for the proof.

### From series to the metric

For the \(k\)-th derivative of \(G\) use absolute error
\(e_k=s\rho k!/(1-1/r)^{k+1}\), through \(k=3\). The contribution
of an even coefficient \(H_j\) to \(B\) is
\[
 -\frac{6H_j}{(j+1)(j+2)}(1+x^2+\cdots+x^j).
\]
The sums of absolute coefficients before and after differentiation are
\(3|H_j|/(j+1)\) and \(3j|H_j|/[2(j+1)]\). Both errors thus sum to at
most \(3e_0\). Use \(6e_0\) for \(Q,Q'\). To enclose \(P-P_*\) against
the saved Chebyshev polynomial \(P_*\), form
\[
 R=G(P-P_*)=G[Q'G'+QG''+2G(1-G)-P_*]-Q(G')^2.
\]
Enclose \(R,R'\) before division by \(G\), with the product rule for
uniform errors. Recenter the polynomials on 16 equal subintervals and sum
absolute coefficients there. The constant \(K\) is evaluated at the
right axis by \(K=GPQ'P'-2G^2P^2+P^3\).

Both solutions have \(G>0.12,\ B>0.15,\ P>0.20,\ K>0.01\).
The sum of absolute higher coefficients of \(W\) is less than
\(|\tau|\), giving exactly one simple zero. The
[geometric construction](../../GEOMETRY.md) applies.
The checker proves uniform errors below \(10^{-9}\) relative to the
saved \(G,G',G'',B,B',P,P',K\), using the corresponding derivatives
of their polynomials. The largest computed upper bound is below
\(1.71\,10^{-13}\) on the two profiles.

## 2. A single Rayleigh quotient

Use [Durkee–Reall (2.20), (2.23)](https://arxiv.org/pdf/1012.4805#page=8)
with \(L_{\rm DR}^2=G\), zero Fourier labels and real symmetric trace-free
\(Y\). Choose the orthonormal coframe
\[
 (dx/u,\sqrt P\,\eta,u\,d\phi^2/\sqrt P),\qquad
 u=\sqrt{Q/G},\quad \eta=d\phi^1+\omega\,d\phi^2,\quad
 \omega'=\sqrt K/(GP^2).
\]
One may use \(k^\flat=(0,\sqrt P,0)\) in frame components. Simultaneous
inversion of both angular coordinates conjugates the two signs of \(k\).
Write \(W_{\rm d}=k^\flat-dG\) for the drift covector, distinct from the
profile \(W\) above. The intrinsic Ricci tensor follows from the horizon
equation \({\rm Ric}=h\otimes h/2-D_{(i}h_{j)}-\gamma\) with
\(h=W_{\rm d}/G\). The signs of the angular parts of \(h\) give the
same Ricci tensor since \(k\) is Killing and \(k(G)=0\).

The volume density in \(x\) is constant. In the numerator the two
antisymmetric algebraic terms in (2.20) vanish on contraction with \(Y^2\).
Equivalently, for \(C_i=2(W_{\rm d}\otimes e_i-e_i\otimes W_{\rm d})\)
their matrix is \(D_i(G^2 C_i)/(2G^2)\), as required for formal symmetry.
The three-dimensional curvature identity gives
\(R_{iajb}Y_{ij}Y_{ab}=-2{\rm Ric}:Y^2+R|Y|^2/2\).
Integrating the leading divergence by parts gives the mass
\(M=\int G^2 |Y|^2\,dx\) and energy
\[
 \begin{split}
 E=\int G^2\bigg[&
 G|DY|^2+(6-4P/G+2G+GR)|Y|^2+6G\,{\rm Ric}:Y^2\\
 &+2\sum_i\big((YW_{\rm d})\cdot (D_iY)e_i
                   -(Ye_i)\cdot (D_iY)W_{\rm d}\big)\bigg]\,dx .
 \end{split}
\]
All angular period factors cancel. The self-adjoint elliptic operator
on the compact horizon preserves torus invariants, so \(\lambda_{\min}\le
E/M\) on every smooth, nonzero trial tensor in that sector.

Set \(s_x=\sqrt{1-x^2}\), \(d=s_x^2\). The trial tensor is
\[
 Y=\begin{pmatrix}
 -A+dH&s_x C&dJ\\ s_x C&2A&s_x E_1\\ dJ&s_x E_1&-A-dH
 \end{pmatrix}.
\]
The five polynomials \(A,C,E_1,H,J\) are given in ascending powers by
the integer tuples named WITNESS in [audit_bound.py](audit_bound.py).
At each axis the middle frame direction is the normalized nonvanishing
Killing field. Its orthogonal plane is a polar frame, with \(s_x\) a
smooth positive multiple of the radius. More explicitly \(s_x e^0\)
is a smooth multiple of \(dx\) and \(s_x e^2\) is a smooth multiple of
\((1-x^2)d\phi^2\), regular in an axis chart. The isotropic plane
projector is smooth. This proves regularity of all the displayed terms.

For a check on the component implementation, write
\(a=uP'/(2P),\ f=\sqrt K/(2GP),\ c=u'-a\).
The nonzero lower-triangular entries of the three skew connection matrices
are \((\Omega_0)_{21}=f,\ (\Omega_1)_{10}=a,\ (\Omega_1)_{20}=f,\
(\Omega_2)_{10}=f,\ (\Omega_2)_{20}=c\). Thus
\(D_i Y=\delta_{i0}uY'+[\Omega_i,Y]\). The checker cancels all apparent
poles in these expressions before interval evaluation.

### Quadrature with varying profile errors

Use \(x=\sin\theta,\ s_x=\cos\theta\) and 64 equal cells on
\([-\pi/2,\pi/2]\). Allow independent additive errors of \(10^{-8}\)
in each of the eight inputs certified in §1. At any selected point in
a cell, freeze its eight error values and Taylor expand the resulting
smooth expression in \(\theta\) around the midpoint. Orders 0 through 7
are computed at the midpoint with each frozen error allowed to range over
its entire interval. The order-8 coefficient evaluated over the whole
cell bounds the Taylor remainder. This is a pointwise enclosure even
if the errors vary between points. On a symmetric cell with half-width
\(h_c\) an even coefficient ball contributes \(2h_c^{j+1}/(j+1)\)
times that ball. For odd coefficients only the midpoint cancels.
The radius still contributes with the same absolute weight. This avoids
any derivative assumption on the eight errors.

For the saved polynomial alone the quotient lies within
\(6\cdot10^{-10}\) of \(-0.250457508\). With the full error allowance,
the mass is positive and the upper endpoint is below \(-0.25045451\).
This proves the claim without a lower eigenvalue estimate or assumptions
about missing angular harmonics.

## 3. Numerical continuation diagnostics

[The scan](audit.csv) uses independent background collocation solves in
half-unit amplitude steps, starting at \(-0.5\) and continuing to \(-8\),
plus resolution and near-crossing checks. The angular calculation in
[audit_ritz.py](audit_ritz.py) uses the same real energy on normalized
associated Legendre functions of orders \(0,1,1,2,2\) for the five tensor
components, directly expanding \(Y\). Homogeneous controls compare all
allowed polarization blocks through degree 6 with the analytical
[seed matrices](../durkee_reall.py) at both seeds. Run
**python3 -B audit_ritz.py** with SciPy and NumPy to regenerate the table.
**python3 -B audit_generate.py** rebuilds the backgrounds with mpmath.

| \(\tau\) | numerical lowest | matched Kerr lowest |
|---:|---:|---:|
| −5.63180 | −0.2499999901 | −0.2410254336 |
| −5.63182 | −0.2500000155 | −0.2410254233 |
| −6 | −0.2504671806 | −0.2408309758 |
| −8 | −0.2530132549 | −0.23957611 |

For the first four eigenvalues, increasing angular degree from 16 to 22
changed the results by at most \(3.0\,10^{-10}\) across the table.
Increasing the Gauss rule from 74 to 112 nodes at degree 22 changed
them by less than \(8\,10^{-14}\). This suggests a crossing near
\(\tau=-5.63181\). Its position, uniqueness and the continuous path to the
seed are numerical inferences. The exact trial result above does not
depend on them.
