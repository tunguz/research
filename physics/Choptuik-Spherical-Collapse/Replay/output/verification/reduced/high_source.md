# Independent upper bounds for the optical source

[Field reader and derivatives](high_source_fields.py) · [Legendre calculation](high_source_hardy.py) · [Source and energy](high_source.py) · [Results](high_source.json) · [Tests](../../../tests/test_reduced_high_source.py)

Let \(N(\tau)\) be the optical source of
[the linear equation](operator_transfer.md#2-the-linear-equation-and-the-one-boundary-trace)
on the complex space \(H\) with norm
\(\|f\|_H^2=|f(0)|^2+\|f_x\|_2^2\). Write \(Q\) for the orthogonal
complement projection of the polynomials of degree at most 80.
All three bounds are uniform in phase.

| Quantity | Reconstructed upper | Allowance in the finite comparison | Peak phase cell, starting at zero |
|---|---:|---:|---:|
| \(\Vert N\Vert_{L^2(dx)\to H}\) | 180.956 | 210.713256577 | 294 |
| \(\Vert NQ\Vert_{H\to H}\) | .119365 | .150048597 | 263 |
| \(\sup_{\Vert f\Vert_H=1,\ Qf=f}\operatorname{Re}\langle f,Nf\rangle_H\) | .019180 | .028232744 | 255 |

The first row implies \(\|N\|_{H\to H}<259\) since
\(|f(x)|^2\le(1+x)\|f\|_H^2\). These estimates supply the three
allowances in [the spectral calculation](spectral_kernel.md). The
[forward columns](operator_transfer.md#3-forward-columns-from-the-true-turn)
use only the first two. The last row bounds the source before adding
dilation and the exponential weight.

The proof uses a single projected Hardy kernel for both high-input
estimates. This removes the primitive comparison and the separate
first-derivative energy estimate. The second-derivative energy estimate
alone closes. All three estimates start from the same 393,216 cells.

## Reproduction and scope

~~~sh
.venv/bin/python -B output/verification/reduced/high_source.py --workers 10
.venv/bin/python -B output/verification/reduced/high_source.py --workers 10 --bits 128
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_high_source.py
~~~

The default starts from the [compressed RT reference](../inputs/rt/README.md).
The optional argument `--ref` accepts the identical uncompressed
file. The reader checks the SHA-256 of the uncompressed bytes, header,
field sizes and temporal parity. It uses no joint-source or energy log,
cached field grid, binary64 floor or ceiling, FFT or numerical
eigensolver. Python integers and FLINT/Arb provide the arithmetic.
The field preparation uses 320 bits and the Legendre cover 288 bits.
The default main calculation uses 176 bits. The 128-bit repeat gave
the same peak cells and rounded upper bounds. Use `--write` to record
the result and `--save-slabs PATH` for the ordered list of cell indices,
three uppers, clock lower and Jacobian lower. The slab digest covers
the compact JSON array before its terminating newline.

Use the regular RT solution, its exact Fourier parities and the
scalar and weighted coefficient error radius \(2^{-277}\) from
[the background proof](rt_proof.md). Assume the physical and optical equations in
[the continuum transfer](operator_transfer.md#1-two-clocks-and-the-radial-gain).
The reference data alone do not prove existence or the correction norm.
The calculation establishes the inequalities for that chart under
these hypotheses. It checks positivity of the optical clock and radial
Jacobian with respective lower bounds .247 and .350. Finite-band
source discrepancies, propagator estimates and trial vectors are separate.

## From reference bytes to ray derivatives

Write \(\mu=\mu_{\rm RT}\), \(\ell=\log 2\), \(l=\ell/\mu\).
The ray coordinate \(s\) runs from zero at the axis to one at the cone.
Put
\[
 t=1-x=2-2^{1-s},\qquad
 q_i(\tau,s)=\omega_i(\tau+l(s-1),1-2^s),\qquad
 c=\mu-\omega_2(\tau,+1).
\]
The clock evaluation has positive radial argument, while the inside
of the ray uses nonpositive arguments. On the reference, \(\omega_2\)
has even Fourier modes and \(\omega_4\) odd modes. Thus under a phase
shift \(2\pi\), the metric is unchanged and the scalar changes sign.
The linearized source is unchanged. The mesh has 1,024 equal slabs in
\([0,2\pi]\) and 384 equal intervals in \(s\).

For each reference field the expansion is the real part of
\(\sum C_{mn}e^{im\tau/2}T_n(\xi)\), with each strictly positive
index contributing a factor of two to the dyadic coefficient.
Retain \(m\le64,\ n\le128\). For \(p+q\le6\) sum the discarded
coefficients in integers with weights \((m/2)^p n^{2q}\), taking
the sum of absolute real and imaginary parts and shifting the
power of two after summation. This bounds the discarded
\(\partial_\tau^p\partial_\xi^q\) by the polynomial Markov inequality.
Add
\[
 2^{-277}p!(65/2)^p(2q)!\,5^{2q}.
\]
Indeed the RT coefficient norm includes the multiplicities and weights
\((65/64)^m(5/4)^n\), which dominate \(e^{m/65+n/5}\).
The scalar receives the same correction radius. Denote the resulting
partial derivative remainder bounds by \(R_{p,q}\).

The derivative along a ray acts on each retained Fourier polynomial by
\[
 D_m=iml/2+\ell(\xi-1)\partial_\xi.
\]
The checker forms \(D_m^j/j!\) directly in Chebyshev coordinates.
Differentiation uses the two parity sums of the coefficients of
\(T_k'=kU_{k-1}\). Multiplication by \(\xi\) uses the adjacent two
Chebyshev modes, with \(\xi T_0=T_1\). All operations preserve the
original degree bound. For the omitted part, let \(E_{p,j}\) be
the coefficient of \(z^j\) in the positive series
\[
 \sum_{a+b\le j} R_{p+a,b}
       \frac{(lz)^a}{a!}\frac{[2(e^{\ell z}-1)]^b}{b!}.
\]
This follows by composing the Taylor series at each ray point and
using \(2^s\le2\). Add \(E_{p,j}\) to the sum over modes of the
absolute retained coefficients of \((im/2)^p D_m^j/j!\), obtaining
\(M_{p,j}\) for the full field. Only \(p+j\le6,\ p\le2\) is needed.

The midpoint values \(A_j\) of the retained normalized ray derivatives
and \(B_j=\partial_\tau A_j\) are evaluated by matrix multiplication,
including the phase shift \(l(s-1)\). If \(u=\pi/1024\) and
\(v=1/768\), the full normalized derivative of order \(j\le4\)
lies in the ball about \(A_j\) of radius
\[
 \begin{split}
 E_{0,j}&+u(|B_j|+E_{1,j})+v(j+1)(|A_{j+1}|+E_{0,j+1})\\
 &+\tfrac12 u^2M_{2,j}+uv(j+1)M_{1,j+1}
       +\tfrac12 v^2(j+1)(j+2) M_{0,j+2}.
 \end{split}
\]
This is Taylor's inequality on the straight segment from the center
to the query. The clock only needs the terms with \(v=0,\ j=0\).

## Optical chart and background

Put
\[
 E=\exp\left(-l\int_s^1q_2\,ds\right),\quad
 y=tE,\quad J=y_t=E(1+(2^s-1)q_2/\mu),\quad
 y_s n=-lq_4/\sqrt 2,\quad w=2n+yn_y .
\]
Use all exterior radial cells for the integral and the hull with zero
for the partial cell. Compute normalized derivatives through order four
by \(E_s=lq_2E\), multiplication, and triangular division. Repeatedly
solve \(y_s\partial_y a=\partial_s a\) for the derivatives of \(n\).
Then \(w^{(j)}=(2+j)n^{(j)}+yn^{(j+1)}\) in \(y\).
With \(s_1=t_s=\ell(2-t)\), the optical derivatives are
\(J_x=-J_s/s_1,\ J_{xx}=(J_{ss}+\ell J_s)/s_1^2\).
Compute \(h_t\) for \(h=E/J\) by differentiating the reciprocal
of \(J/E\).

Write \(A_p a(y)=\int_0^1u^p a(uy)\,du\).
Form \(g=\exp(\int_0^t 2s' E J n^2\,ds')\),
\(G=g/\int_0^1gJ\,dt\) and \(S=2A_2(n^2G)\).
Here \(s'\) is the radial integration variable in \(t\).
The denominator is at least one. Use \(G_y=2yn^2G\) and
\(S_y=2A_3[(n^2G)_y]\). Positive integrals use whole cell enclosures
and the exact power integral on each cell. For
\[
 M_p(a)(t)=p\,t^{-p}\int_0^t u^{p-1}a(u)\,du
\]
the previous edge has weight \((a_0/b_0)^p\) at the end of
\([a_0,b_0]\). The previous edge and the new edge enclosures span
every interior value using their hull, since the partial-cell average
lies in the same interval as the whole-cell coefficient. This also
handles the continuous limit at the first edge.

## One projected Hardy kernel

Let \(v=f/J^2,\ d=A_1v\). Here \(v\) denotes a physical variation.
In optical variables
\[
 d(t)=\frac1{t^2E^2}\int_0^t u h(u)f(1-u)\,du.
\]
For a unit transformed \(L^2\) input, Cauchy–Schwarz gives
\(\sqrt t|d|\le E^{-2}\sqrt{M_3(h^2)/3}\).
For a unit high \(H\) input, \(f(0)=f(1)=0\) and \(f'\) is orthogonal
to degrees below 80. Inserting \(f(x)=\int_0^x f'(r)\,dr\) gives
\[
 t^{-2}\int_0^t u f(1-u)\,du=\int_0^1 K_{1-t}(r)f'(r)\,dr,\qquad
 K_x(r)=\tfrac12\min\{1,(1-r)^2/(1-x)^2\}.
\]
Let \(\kappa(t)\) bound the norm of the kernel after projecting
away degrees below 80. Partial integration in the expression for
\(d\) now gives the **unweighted** bound
\[
 |d(t)|\le E^{-2}\left(h(t)\kappa(t)
             +\tfrac t3 M_3(|h_t|\kappa)(t)\right).
\]

To compute \(\kappa\), let \(P_j\) denote the ordinary Legendre
polynomial evaluated at \(2r-1\). The square to enclose is
\[
 (1+4x)/20-\sum_{j<80}(2j+1)
         \left(\int_0^1 K_xP_j\right)^2.
\]
The first term is the integral of \(K_x^2\). Use the antiderivative
of \(P_j\) to obtain the left and right moments of the indicator.
For any list of moments \(a_j\), multiplication by \(1-r\) gives
\[
 \tfrac12\left(a_j-\frac{(j+1)a_{j+1}+j a_{j-1}}{2j+1}\right).
\]
Apply this twice to the right moments before combining with the left
ones. The kernel as a function of \(\sqrt{1-x}\) is Lipschitz in
\(L^2\) with constant \(2/\sqrt5\), by differentiating the two
pieces which agree at the junction and integrating the derivative
square. Projection preserves that bound. Add \(1/(8192\sqrt5)\)
to the norm at each midpoint on the uniform mesh in \(\sqrt t\).
Use outward endpoint floors and ceilings to select covering cells.

Two consequences of the Legendre expansion are also used. For
\(D=161\),
\[
 \|f\|_2\le\beta=\tfrac12\left(
       \frac1{\sqrt{D(D-2)}}+\frac1{\sqrt{D(D+2)}}\right),\qquad
 \left\|\frac{f}{\sqrt{x(1-x)}}\right\|_2
       \le\alpha=\frac1{\sqrt{80\cdot81}}.
\]
For the first use the two shifts in the primitive of each normalized
Legendre mode and sum their operator norms. For the second, integrate
the Legendre equation once. In the weighted square the primitive modes
are orthogonal with squared norms \(1/[j(j+1)]\) for normalized
derivative modes \(j\ge80\). Both bounds pass to limits in \(H\).

## Two variations and the signed form

For either input put \(D=\delta G,\ B=\delta b,\ F=\delta b_y/y\).
Now \(D\) is a field. The constraints give
\[
 H_t=4tEJn d,\qquad p(t)=\int_0^t GJ,\qquad
 D/G=\int_0^t p H_t-\int_t^1(1-p)H_t
\]
where \(H=\delta\log g\) in this display. The probability at a cell
is between the fractions obtained by assigning its entire mass to
the right or to the left. For these ratios use the lower numerator
and upper complementary mass for a lower bound, and conversely.
For the two integrals charge the current cell once with the larger
of its upper bounds on \(p\) and \(1-p\). The two parts occupy
disjoint subsets. The two input weights give integrals of
\(\sqrt t\) and \(t\) respectively in the bound on \(H_t\).

Use \(B=A_0D\) and \(y B=-\int_y^1D\) together. Next
\[
 F=4A_2(nGd)+2A_2(n^2D).
\]
For a full input the bound on \(\sqrt t|F|\) follows from those
on \(\sqrt t|d|\) and \(|D|\) by the means of orders \(5/2,3\).
For high input use order 3 for both terms without any extra weight.

Define
\[
 \begin{split}
 C&=2w-3n,\quad Z=6n^2G-3S,\quad R=3y(w_y-n_y)-2C,\\
 P&=(20nw-48n^2+20y^2 n^4)G+12S,\qquad
 U=n^2(10w-16n+4y^2n^3).
 \end{split}
\]
Write \(r=(B,F,d,D)\). The physical source and derivative are
\[
 \begin{split}
 L&=\ell_0\cdot r,\qquad \ell_0=(w_y,yC,yZ,2yn^3),\\
 L_y&=\ell_1\cdot r+Zv,\qquad \ell_1=(w_{yy},R,P,U).
 \end{split}
\]
These follow from the [linearized equations](../../../plan/centre_cone/bondi_dilation_joint_source.md#signed-derivative).
The transformed spatial output \(k=J^2L\) satisfies
\[
 k_x=(2JJ_x\ell_0-J^3\ell_1)\cdot r-JZ f.
\]
Bound the signed coefficients on each cell before taking magnitudes.
For full input the nonlocal derivative bound has form \(a+b/\sqrt t\)
and its square is integrated exactly away from zero. On the axis
cell use \(\|A_p\|_{L^2(dy)}\le1/(p+1/2)\) by Minkowski, with
factor \(\sqrt{J_{\max}/J_{\min}}\) for the change of measure.
For high input the nonlocal bound is already pointwise. Add
\(\|JZ\|_\infty\) times 1 or \(\beta\), respectively, to the
nonlocal derivative norm. Combine in quadrature with the anchor
\[
 k(0)=J^2(CF+Zd+2n^3D)\big|_{y=1}
\]
since \(B(1)=0\). Multiplying by \(c\) gives the two optical norms.

For high input only put
\[
 \begin{split}
 p_*&=P/y=20nn_yG+20yn^4G-4S_y,\\
 \ell_2&=(w_{yyy},4yw_{yy}-4w_y+12n_y,
                   P_y+4ynGU-2p_*,U_y+2yn^2U),\\
 A&=2(J_x^2+JJ_{xx})\ell_0-5J^2J_x\ell_1+J^4\ell_2,\\
 L_*&=(5J_xZ-J^2Z_y)/2-J^2p_* .
 \end{split}
\]
The first formula uses \(3S+yS_y=2n^2G\), avoiding division at
the axis. Differentiating \(L_y\) with \(yd_y=v-2d\) gives
\(L_{yy}=\ell_2\cdot r+RF_y+(Z_y+p_*)v+Zv_y\).
Use \(v_y=-f_x/J^3+2J_x f/J^4\), integrate
\(\operatorname{Re}\int\overline{f_x}k_x\) by parts, then integrate
the term \(JZ\operatorname{Re}(\bar f f_x)\) once more. The two
endpoint values vanish, giving
\[
 \operatorname{Re}\langle f,k\rangle_H
 =\int L_* |f|^2-\operatorname{Re}\int\bar f
                  (A\cdot r+J^4R F_y).
\]
Use the identity
\[
 F_y=(4nGd-12A_2(nGd))/y+2A_3[(n^2D)_y],
 \qquad D_y=2yn^2D+4ynGd .
\]
The implementation bounds \(\sqrt t|F_y|\). On the first cell
\(|f(1-t)|\le\sqrt t\) implies \(|d|\le a\sqrt t\) with
\(a=2\sup h/(5\inf E^2)\). Substituting under \(A_2\) gives
the factor \(2/7\) for \(A_2(nGd)/\sqrt t\) there. The other cells
have a strictly positive lower edge.

Finally write \(W=t(1-t)\), \(V=A\cdot r+J^4RF_y\). The optical
logarithmic norm is bounded by
\[
 c\left(\alpha^2\max(0,\sup W L_*)+
                  \alpha\|\sqrt W V\|_2\right).
\]
Positive quadrature uses the upper bound of \(\sqrt t|V|\) and
the left-edge upper bound on \(1-t\). The identities first apply
to smooth inputs and extend by density using the two operator
bounds. All estimates apply equally to real and complex inputs.

## Checks on the formulas

The 14 tests exercise actual caps, altered input digests, wrong
parities, signed coefficient moments outside the retained rectangle,
and missing or repeated slabs. Closed-form harmonics check all four
cell corners through radial order four. Independent rational
monomial integration checks projected Hardy kernels up to degree
80. An analytic constant optical chart tests the radial derivative
recursion. A separate power-series test varies the physical source
and constraints directly to check both the derivative coefficients
and the local energy sign.
