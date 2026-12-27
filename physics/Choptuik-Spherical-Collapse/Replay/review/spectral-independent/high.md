# Optical source on the high and whole spaces

[Fresh checker](high.py) · [Recorded bounds](high.json) · [Tests](test_high.py)

For \(H\) with norm squared \( |f(0)|^2+\int |f_x|^2\), let \(Q\)
remove the first 81 anchored polynomial coordinates. The computation
bounds the actual optical source \(N\) on every real phase. The
following are outward bounds on complex inputs.

| Quantity | Upper |
|---|---:|
| \(\|NQ\|_{H\to H}\) | 0.085351774 |
| \(\|N\|_{L^2(dx)\to H}\) | 140.849448102 |
| \(\|N\|_{H\to H}\) | 172.504639202 |
| \(\sup_{Qf=f,\ \|f\|_H=1}\Re\langle f,Nf\rangle_H\) | 0.011927694 |

The optical clock speed is at least 0.247096914 and \(J\) is at least
0.352452295. In particular \(0.045+\nu/2-\sup\|NQ\|>0.0438\).
This permits a constant high-input bound throughout the contour
argument. The time-varying profile and the signed bound are optional.
The profile in the JSON groups adjacent pairs of fine time cells into
1,024 cells, rounding their maxima up to millionths.

Run from the repository root. The default single worker also works
where the optional POSIX fork pool is unavailable.

~~~sh
.venv/bin/python -B review/spectral-independent/high.py --workers 7 --check
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/spectral-independent/test_high.py
~~~

The checker recomputes all 2,048 by 1,024 cells at 144 bits before
reading the comparison JSON. Use --write to replace that local file.
It imports only the [independent trial](../trial-independent/phase.py)
reader for the compressed dyadic RT table and its uncompressed hash.
Arithmetic uses Python integers, FLINT integers and polynomials, and
Arb/Acb. The argument assumes the RT existence, parity, scalar and
weighted coefficient correction theorem with radius \(2^{-277}\), and
the [continuum optical equation](../../output/verification/reduced/continuum_source.md).
It uses the derivative identities of the
[mathematical source estimate](../../output/verification/reduced/high_source.md).
No inherited grid, kernel values or source enclosures enter.

## Fields and cell arithmetic

Use optical phase \(\tau\in[0,2\pi]\) and \(s\in[0,1]\), with
\(t=1-x=2-2^{1-s},\ \xi=1-2^s,\ l=\log(2)/\nu\).
Recover the interiors \(q_i=\omega_i(\tau+l(s-1),\xi)\) for \(i=2,4\)
and the clock \(c=\nu-\omega_2(\tau,1)\). The field with odd temporal
modes changes sign after \(2\pi\), leaving \(N\) invariant. Include
both factors of two for positive indices when evaluating
\(\Re\sum C_{mn}e^{im\tau/2}T_n(\xi)\). Retain \(m\le88,n\le166\).

In each temporal mode, the ray derivative is
\(D_m=iml/2+\log(2)(\xi-1)\partial_\xi\).
The Chebyshev coefficient one-norm of \(\partial_\xi\) through degree
\(n\) is at most \(n^2\) by the positive expansion of \(T_n'\) and
evaluation at 1. Multiplication by \(\xi\) costs one. Thus on this
degree space \(D_m\) costs at most \(3m+2n^2\) and preserves degree.
For normalized derivative \(j\), charge every omitted dyadic entry its
absolute component sum times \((3m+2n^2)^j/j!\). The weights
\((65/64)^m(5/4)^n\) dominate \(e^{m/65+n/5}\), so for \(j>0\) the
unknown correction costs at most
\[
 2^{-277}\,2^{j-1}\big(195^j j!+50^j(2j)!\big)/j!.
\]
This follows from the convex power inequality and \(u^a\le a!e^u\).
Charge \(2^{-277}\) at order zero and independently on \(\nu\).

Let \(A_j\) be the retained field after \(D_m^j/j!\) and summation.
Evaluate \(A_j,\partial_\tau A_j\) at cell centers by complex matrix
products. For time half-width \(u\), let \(M_{j,p}\) sum the absolute
coefficient norms of these transformed polynomials with weights
\((um/2)^p\). For ray half-width \(v\), include the radius
\[
 |u\partial_\tau A_j|+(j+1)v|A_{j+1}|+
 M_{j,2}/2+(j+1)v M_{j+1,1}+(j+1)(j+2)v^2 M_{j+2,0}/2
\]
plus the omitted and correction charges at order \(j\).
This encloses the entire cell by Taylor's theorem along a segment.
For the clock trace use \(v=0\) at the positive endpoint.

Recover
\[
 E=\exp(-l\int_s^1q_2),\quad y=tE,\quad J=y_s/t_s,\quad
 n=-lq_4/(\sqrt2\,y_s),\quad w=2n+yn_y.
\]
The checker differentiates \(E_s=lq_2E\) to obtain jets through order
five. It divides normalized series to compute \(J,n,\partial_y n\)
and higher derivatives with \(\partial_y=y_s^{-1}\partial_s\).
It uses \(J_x=-J_s/t_s,\ J_{xx}=(J_{ss}+\log(2)J_s)/t_s^2\).
The background
\(g=\exp\int_0^t2uEJn^2\,du,\ G=g/\int_0^1Jg\,dt\)
obeys \(G_y=2yn^2G\). The denominator is at least one since
\(g\ge1\) and \(y(1)-y(0)=1\). Put
\(A_pv(y)=\int_0^1 u^p v(uy)\,du,\ S=2A_2(n^2G)\), so
\(S_y=2A_3[(n^2G)_y]\).

All cumulative integrals use signed cell enclosures and exact integrals
of their power weights, including the interval between zero and the
full cell charge for a partial cell. For
\(M_p v(t)=p\,t^{-p}\int_0^t u^{p-1}v(u)\,du\), a left edge \(a\)
has weight \((a/t)^p\). This decreases to \((a/b)^p\) at the right
edge \(b\). Hence the hull of the previous and complete edge enclosures
covers each intermediate value by convexity, since every partial cell
mean lies in the same coefficient interval. The first cell uses just
that interval. To evaluate \(A_p\), use
\[
 A_p v(tE)=\frac{M_{p+1}(E^p J v)}{(p+1)E^{p+1}}.
\]

## Exact residual polynomial for the high Hardy row

Let \(h=E/J,\ d=A_1(f/J^2)\), so that
\[
 d(t)=(tE)^{-2}\int_0^t u h(u)f(1-u)\,du.
\]
For a unit full \(L^2(dx)\) input this gives
\(\sqrt{t}|d|\le E^{-2}\sqrt{M_3(h^2)/3}\).
For a unit high \(H\) input the two endpoints vanish and
\(f'\) is orthogonal to degrees below 80. With \(h\) removed the
normalized integral \(t^{-2}\int_0^t u f(1-u)\,du\) pairs \(f'\) with
\(K(r)=\min(1,(1-r)^2/t^2)/2\). Its squared norm after removing those
degrees has an exact polynomial expression. For ordinary Legendre
polynomials write
\[
 \begin{split}
 m_j(t)&=\int_0^1 K(r)P_j(2r-1)\,dr\\
 &=\tfrac12\mathbf1_{j=0}-
 \sum_{k=0}^j(-1)^k\binom jk\binom{j+k}k\frac{t^{k+1}}{(k+1)(k+3)},\\
 \kappa^2(t)&=\tfrac14-\tfrac t5-\sum_{j=0}^{79}(2j+1)m_j(t)^2.
 \end{split}
\]
Indeed subtract the integral of
\((1-u^2/t^2)P_j(1-2u)/2\) over \(0\le u\le t\) from the constant
kernel moment. The formula extends to zero.

Clear denominators with the square of the least common multiple through
83 for each \(m_j\), then square at the polynomial level using exact
integers. To evaluate the resulting degree-160 polynomial, cover each
cell by outward dyadic endpoints and split it four ways, or 32 ways for
each of the first three cells. At 768 bits substitute \(t=a+bz\) on
each subinterval with \(|z|\le1\) and sum absolute coefficients. The
square root bounds \(\kappa\) over the closed subinterval. Thus no
sample-to-continuum Lipschitz allowance or mesh matching is required.
Integration by parts against \(h\) gives
\[
 |d|\le E^{-2}\left(h\kappa+\tfrac t3 M_3(|h_t|\kappa)\right).
\]

A second high estimate uses \(W=t(1-t)\).
The primitives of the normalized shifted Legendre modes \(p_j\)
equal \(-Wp_j'/[j(j+1)]\) for \(j\ge1\) by their differential equation.
They are orthogonal in \(L^2(dx/W)\) by integration by parts with
squared norms \(1/[j(j+1)]\). By completion,
\(\|f/\sqrt W\|_2\le\alpha=1/\sqrt{80\cdot81}\). In particular
\(\|JZ f\|_2\le\alpha\|\sqrt W JZ\|_\infty\) for the local term below.

## Variation and derivative bounds

Use \(r=(B,F,d,D)\) with \(D=\delta G,\ B=A_0 D,\ F=B_y/y\).
If \(H_0=\delta\log g\) and \(p(t)=\int_0^t JG\), then
\[
 (H_0)_t=4tEJn d,\quad
 D/G=\int_0^t p(H_0)_u\,du-\int_t^1(1-p)(H_0)_u\,du.
\]
This is the centered integral after swapping integration order. Bound
each fraction of mass by assigning the current cell to the numerator,
using its upper mass together with lower complementary mass. The cell
containing \(t\) is paid once at the larger of the two upper weights.
For \(B\) take the smaller of the two integral estimates from
\(yB=\int_0^yD=-\int_y^1D\). Use
\(F=F_1+F_2=4A_2(nGd)+2A_2(n^2D)\).
For full input carry \(\sqrt t\) on \(F_1,d\), which changes the
mean order on \(F_1\) from 3 to \(5/2\). High input requires no weight.

Set \(C=2w-3n,\ Z=6n^2G-3S,\ R=3y(w_y-n_y)-2C\),
\(P=(20nw-48n^2+20y^2 n^4)G+12S,\ U=n^2(10w-16n+4y^2n^3)\).
The optical source is \(Nf=ck\), where
\[
 \begin{split}
 a&=(w_y,yC,yZ,2yn^3),\qquad b=(w_{yy},R,P,U),\\
 k&=J^2 a\cdot r,\quad k_x=(2JJ_xa-J^3 b)\cdot r-JZf .
 \end{split}
\]
Indeed use \(B_y=yF,\ yF_y=4nGd+2n^2D-3F,\ yd_y=f/J^2-2d\) and
\(D_y=2yn^2D+4ynGd\). Form the signed coefficients before taking
magnitudes. At \(t=1\), \(B=0\). Add this anchor cost in quadrature
to the derivative norm. For full input integrate the square of the
nonlocal envelope \(a_0+b_0/\sqrt{t}\) exactly away from zero. On
the first cell use \(\|A_p\|_{2\to2}\le1/(p+1/2)\) in physical
measure by Minkowski with a conversion factor
\(\sqrt{J_{\max}/J_{\min}}\) each time. Add the local norm
\(\|JZ\|_\infty\) for full input or its weighted analogue above for
high input. The full \(H\) bound follows by
\(|f(x)|^2\le(1+x)\|f\|_H^2\).

For the signed form write
\(p_*=20nn_yG+20yn^4G-4S_y=P/y\) using \(3S+yS_y=2n^2G\).
Differentiating once more and integrating by parts gives
\[
 \begin{split}
 a_2&=(w_{yyy},4yw_{yy}-4w_y+12n_y,
 P_y+4ynGU-2p_*,U_y+2yn^2U),\\
 V&=[2(J_x^2+JJ_{xx})a-5J^2J_x b+J^4a_2]\cdot r+J^4R F_y,\\
 L_*&=(5J_x Z-J^2 Z_y)/2-J^2p_*,\\
 \Re\langle f,k\rangle_H&=\int L_*|f|^2-\Re\int\bar f V.
 \end{split}
\]
In detail, put \(m=-JZ\). The differentiated expression is
\(k_{xx}=V+(m_x/2-L_*)f+m f_x\). Integration of
\(m\Re(\bar f f_x)=m(|f|^2)_x/2\) cancels the \(m_x/2\) term.
Bound \(\sqrt t |F_y|\) from
\(F_y=(4nGd-3F_1)/y+2A_3[(n^2D)_y]\).
On the first cell use \(|f(1-t)|\le\sqrt t\), giving
\(|d|\le2\sup h\sqrt t/(5\inf E^2)\), and insert that bound under
\(A_2\) with the resulting power integral \(2/7\).
This gives the upper bound
\(c[\alpha^2\max(0,\sup WL_*)+\alpha\|\sqrt W V\|_2]\).
The identities first hold on smooth inputs and extend by density
using the already established source bounds.

## Checks

The default full replay reproduced the recorded values. Nine tests
include an exact rational monomial projection through degree 79, a
complex analytic ray harmonic, cell corners, a flat chart, differentiation of the
original constraints by power series through the second source
derivative, a changed sign, fractional mean weights, malformed covers
and an excessive high norm.

A separate run at 176 bits with 1,024 phase cells and 768 radial
cells gave upper bounds 0.092015201, 154.415598349, 189.119712141
and 0.013488948 in the order of the table. It uses the same interval
implementation on a different grid.

~~~sh
.venv/bin/python -B review/spectral-independent/high.py --workers 6 --bits 176 --radial 768 --phases 1024
~~~

A [cross-check at the true turn](high_cross.py) locates it in phase
cell 1441. The independent trial chart uses a global radial Chebyshev
series. Its point balls for \(y,J,J_x,w,w_x,w_y,w_{yx}\) at the two
endpoints and all 1,024 radial midpoints were each narrower in radius
than \(2^{-100}\). All 7,182 lay inside the corresponding high-mode
intervals. This test checks consistency and contributes no bound to
the main computation.

~~~sh
.venv/bin/python -B review/spectral-independent/high_cross.py
~~~
