# Stage 2 high modes and full source

[Certificate](certificate.json) · [All phases](phase.csv) · [Hardy bounds](hardy.csv) · [Coarse profile](profile.json) · [Driver](build.py) · [Tests](test_optics.py)

The computation covers 4,096 closed phase intervals and 2,048 closed ray intervals,
giving 8,388,608 rectangles in all. The first four entries are upper bounds,
the last two lower bounds. The phase indices start at zero.

| Quantity | Recomputed | Extremal phase | Required comparison |
|---|---:|---:|---:|
| \(\|NQ\|_{H\to H}\) | 0.077621351149141 | 861 | 0.085351774 |
| \(\|N\|_{L^2(dx)\to H}\) | 125.364145667903645 | 1152 | 140.849448102 |
| \(\|N\|_{H\to H}\) | 153.539094463153085 | 1152 | 172.504639202 |
| High signed form | 0.010267161194276 | 889 | 0.011927694 |
| Clock \(c\) | 0.247098189617238 | 1216 | 0.247096914 |
| Jacobian \(J\) | 0.353818101767945 | 1790 | 0.352452295 |

Consequently \(0.045+\nu/2-\sup_\tau\|NQ\|\ge0.051532188332583\).
The uniform estimate suffices wherever the indicated comparison is used.
For an optional time profile, each of the 1,024 integers in `profile.json`
bounds the high norm in millionths on four adjacent phase intervals.

## Scope and replay

This is a new implementation using the mathematical specifications in
[the physical equation](../../../output/verification/reduced/operator_transfer.md),
[the continuum source](../../../output/verification/reduced/continuum_source.md),
[the high-source estimates](../../../output/verification/reduced/high_source.md) and
[the tighter comparison](../../spectral-independent/high.md).
Its only numerical input is the
[raw refined RT table](../../../output/verification/inputs/rt/RefAplusB.dat.xz).
The field reader, mode transforms, projected kernels, integration and norm
calculation were written separately. In particular, the kernel bound uses
a local Bernstein hull obtained by factorial convolution. No prior checker,
report, computed phase profile, optical grid or numerical Jacobian enters.

The claim is conditional on the RT existence, coefficient normalization,
parity and weighted and scalar correction theorem, the equations identifying
the optical chart and source with the linearization, and correct arithmetic in
Python and FLINT/Arb. These calculations share that arithmetic backend with
other verifiers. They do not establish the finite-column discrepancies, time
interpolation, propagator, contour count or nonlinear argument.

Run from the repository root with the project Python environment.

~~~sh
d=review/spectral-reconstruction/high
w=tmp/spectral-reconstruction/high
.venv/bin/python -B "$d/build.py" --out "$w/fresh" --jobs 12
.venv/bin/python -B "$d/test_optics.py" -v
for f in certificate.json phase.csv hardy.csv profile.json
do
    cmp "$d/$f" "$w/fresh/$f"
done
~~~

The main run used 160 bits with 640 bits for the projected square. The
parallel path requires POSIX fork. A single worker needs no process pool.
The certificate records runtime versions and SHA-256 digests of the
three ledgers. Values in the two CSV files are rounded outward at 15
decimal places after calculation. Computation uses internal balls, so
the displayed Hardy bounds are for auditing. The tests include an exact
\(80\times80\) Hilbert system, complex ray harmonics, Taylor series in
the original constraints, partial averages, upper and lower decimal
rounding, and rejection of a bad hash, reversed orientation, duplicate
phase and violations of each target.

On a second grid with 3,072 phases, 1,344 radial cells and 208 bits,
the same verifier gave, in table order, \(0.080133143626116\),
\(130.528137776455703\), \(159.863667314008856\),
\(0.010900959076417\), \(0.247098175670584\),
\(0.353459799728110\). This is a sensitivity check. Each run covers
the full continuous domain on its own.

~~~sh
.venv/bin/python -B "$d/build.py" --out "$w/second" --jobs 10 \
  --bits 208 --phases 3072 --radial 1344
~~~

## Ray functions

[radial.py](radial.py) validates the decompressed digest, headers, dimensions
and alternating temporal support. With \(\ell=\log 2\) and \(l=\ell/\nu\),
the chart is
\[
 t=1-x=2-2^{1-s},\quad \xi=1-2^s,\quad
 q_i=\omega_i(\tau+l(s-1),\xi),\qquad c=\nu-\omega_2(\tau,1).
\]
The trace has **positive** radial argument. The mesh is uniform in
\(s\in[0,1]\) and \(\tau\in[0,2\pi]\). A full \(2\pi\) shift reverses
\(\omega_4\) and preserves \(\omega_2\), hence leaves the optical source
unchanged. Each nonnegative \((m,n)\) contributes
\(\Re[C_{mn}e^{im\tau/2}T_n(\xi)]\), with the raw complex integer pair
scaled by \(2^{-650+[m>0]+[n>0]}\). Retain \(m\le97,n\le180\).

For ray differentiation write
\(D=iml/2+\ell(\xi-1)\partial_\xi\). The finite cosine sum for
\(\sin(n\theta)/\sin\theta\) gives, for \(n\ge1\),
\[
 (\xi-1)T_n'(\xi)=n\left(T_n+(-1)^n+
 2\sum_{j=1}^{n-1}(-1)^{n-j}T_j\right).
\]
Thus one backward alternating sum produces the derivative without a
basis change. The absolute column sum is \(2n^2\), so on the whole
degree-\(n\) polynomial space \(\|D\|_1\le3m+2n^2\) using \(l<6,\ell<1\).
The omitted-mode cost of normalized derivative \(j\le4\) is the sum of
the componentwise absolute coefficients times \((3m+2n^2)^j/j!\).
In addition, give the RT scalar and zeroth derivative the error
\(2^{-277}\). Since the coefficient weights
\((65/64)^m(5/4)^n\ge e^{m/65+n/5}\), the correction for \(j>0\) costs
at most
\[
 \frac{2^{-277}2^{j-1}}{j!}
 \big(195^j j!+50^j(2j)!\big).
\]
This follows by splitting the two terms of the power by convexity and
applying \(z^k\le k!e^z\). The perturbed scalar is used in the ray
derivatives, shifts and clock.

Let \(A_j\) be the retained \(D^j/j!\) field. The real parts of two
complex matrix products evaluate the Chebyshev and phase sums at cell
centers, including the temporal derivatives. Chebyshev values use
\(T_{a+b}=2T_aT_b-T_{|a-b|}\) with \(|a-b|\le1\).
For half-widths \(u=\pi/4096,\ v=1/4096\), let \(M_{j,p}\) sum
absolute transformed coefficients with factors \((um/2)^p\).
Taylor's theorem on the line from the center to any point gives radius
\[
 |u\partial_\tau A_j|+(j+1)v|A_{j+1}|+
 \tfrac12 M_{j,2}+(j+1)v M_{j+1,1}
 +\tfrac12(j+1)(j+2)v^2 M_{j+2,0}
\]
plus the two omitted costs. Here the first derivatives are at the center
and the last three terms bound the quadratic remainder uniformly.
For the clock set \(v=0\) and use the coefficient sum at \(\xi=1\).

## Geometry and integration

[optics.py](optics.py) uses the following identities, with all fields on
a single phase interval.
\[
 E=e^{-l\int_s^1 q_2},\quad y=tE,\quad
 z=1+(2^s-1)q_2/\nu,\quad J=y_t=Ez,\quad h=1/z,\qquad
 ny_s=-lq_4/\sqrt 2,\quad w=2n+yn_y.
\]
For \(E\), sum all complete exterior cells and the hull of zero and the
current cell charge. Both \(E\) and \(z\) must be positive. Compute
\(J_x=-J_s/t_s,\ J_{xx}=(J_{ss}+\ell J_s)/t_s^2\) directly from
\(E_s=lq_2E\) and \(z\). To recover \(n\), expand
\(y_s=E(t_s+ltq_2)\) through fourth order, divide the series for
\(-lq_4/\sqrt 2\) by it and invert the pullback
\(n(s+\delta)=\sum_{k=0}^4 n^{(k)}(y)(y(s+\delta)-y)^k/k!+O(\delta^5)\).
The triangular pivots are powers of \(y_s>0\).

With \(A_p a(y)=\int_0^1 u^p a(uy)\,du\),
\[
 g=\exp\!\int_0^t 2uEJn^2\,du,\qquad G=g/\int_0^1 Jg\,dt,\qquad
 G_y=2yn^2G,\quad S=2A_2(n^2G),\quad S_y=2A_3((n^2G)_y).
\]
For \(g\), integrate \(2u\) exactly on each cell with the same partial
charge rule. For the averages, define
\(M_p(v)=pt^{-p}\int_0^t u^{p-1}v(u)\,du\). Then
\[
 A_p a(tE)=\frac{M_{p+1}(E^pJa)}{(p+1)E^{p+1}} .
\]
On \([a,b]\) the new right edge mean is enclosed by
\((a/b)^p\) times the preceding edge mean plus the complementary weight
times the coefficient interval on this cell. The weight at intermediate
\(t\) lies between the right-edge weight and one, so the hull of the
two edges encloses the full cell. This uses only that each partial
mean also lies in that coefficient interval. The first cell uses that
interval itself. With one-sided upper bounds take the larger edge.

## Projection for the two input spaces

On \(H\) use \(\|f\|_H^2=|f(0)|^2+\|f_x\|_2^2\) and let \(Q\) remove
all polynomials up to degree 80 orthogonally. For \(Qf=f\), both
endpoints vanish, and \(f'\) is perpendicular to degrees below 80.
Put \(W=t(1-t)\) and \(\alpha=(80\cdot81)^{-1/2}\). Each normalized
shifted Legendre polynomial \(p_j\), \(j\ge80\), has primitive
\(-Wp_j'/[j(j+1)]\) by the Legendre equation. Integrating by parts
shows that these primitives are orthogonal in \(L^2(dx/W)\) with
squared norms \(1/[j(j+1)]\). By completion,
\(\|f/\sqrt W\|_2\le\alpha\|f\|_H\).

The variation \(d=A_1(f/J^2)\) satisfies
\[
 d(t)=\frac1{t^2E^2}\int_0^t u h(u)f(1-u)\,du .
\]
For unit \(L^2(dx)\) input, Cauchy–Schwarz gives
\(\sqrt t|d|\le E^{-2}\sqrt{M_3(h^2)/3}\).
For unit high input first remove \(h\). The remaining normalized
integral pairs \(f'\) with \(K(r)=\frac12\min(1,(1-r)^2/t^2)\).
In \(u=1-r\), construct \(P_j(1-2u)=\sum_k p_{jk}u^k\) by the
integer Legendre recurrence. The moment and projected squared norm are
\[
 m_j=\frac{[j=0]}2-\sum_{k=0}^j
 \frac{p_{jk}t^{k+1}}{(k+1)(k+3)},\qquad
 q(t)=\frac14-\frac t5-\sum_{j=0}^{79}(2j+1)m_j^2.
\]
Indeed the moment subtracts the integral over \(0<u<t\) of
\((1-u^2/t^2)P_j(1-2u)/2\) from the constant-kernel moment. The
formula extends continuously to \(t=0\). A common denominator for
\(m_j\) is \(\operatorname{lcm}(1,\ldots,83)^2\), so the entire
degree-160 polynomial is formed in integers before evaluation.

For each cell, split its \(t\) interval into two equal pieces, or 48
pieces for each of the first three cells. On one piece \([a,b]\) let
\(q(a+(b-a)z)=\sum c_jz^j\) and \(n=160\). The Bernstein coefficients
on \([0,1]\) are
\[
 b_k=\frac{k!}{n!}\sum_{j\le k} c_j\frac{(n-j)!}{(k-j)!}.
\]
This follows from the binomial expansion of \(z^j(z+1-z)^{n-j}\).
The sum is evaluated by a single polynomial convolution of
\((c_j(n-j)!)\) with \((1/j!)\). The Bernstein basis is nonnegative
and sums to one, so the maximum upper endpoint bounds \(q\) on the
whole piece. All operations with the irrational cell edges use balls.
Taking square roots and maxima gives \(\kappa\) in `hardy.csv`.
Integrating by parts against \(h\) now yields
\[
 |d|\le E^{-2}\big(h\kappa+(t/3) M_3(|h_t|\kappa)\big).
\]

## Centered variation

Write \(H_0=\delta\log g,\ D=\delta G,\ B=A_0D,\ F=B_y/y\).
Differentiating the normalized background and swapping integrals gives
\[
 H_{0,t}=4tEJn d,\qquad p(t)=\int_0^t JG,\qquad
 D/G=\int_0^t pH_{0,u}\,du-\int_t^1(1-p)H_{0,u}\,du .
\]
For \(p\), put the current cell in the numerator, using its complete
mass together with all earlier masses. Use their upper sum \(A\) and
the lower sum \(B_0\) of later masses of \(Jg\) to obtain
\(A/(A+B_0)\). Reverse directions for \(1-p\). The two integrals on
the current cell have disjoint interiors, so pay the larger weight once.
The factors of \(t\) for high input and \(\sqrt t\) for full input in
the absolute derivative bound are integrated exactly.

As \(\int_0^1D\,dy=0\), take the smaller forward and backward
estimates for \(yB\), using \(M_1(J|D|)/E\) directly for the forward
estimate of \(B\). Next
\[
 F=F_1+F_2=4A_2(nGd)+2A_2(n^2D).
\]
Use the mean formula above on each term. Full inputs carry
\(\widetilde d=\sqrt t|d|\) and
\(\sqrt t|F_1|\le 8M_{5/2}(E^2J|n|G\widetilde d)/(5E^3)\).

## Derivative and signed budgets

For \(r=(B,F,d,D)\) let
\[
\begin{aligned}
 C&=2w-3n,\quad Z=6n^2G-3S,\quad R=3y(w_y-n_y)-2C,\\
 P&=(20nw-48n^2+20y^2n^4)G+12S,\quad
 U=n^2(10w-16n+4y^2n^3),\\
 p_*&=20nn_yG+20yn^4G-4S_y.
\end{aligned}
\]
The identity \(3S+yS_y=2n^2G\) gives \(P=yp_*\), used as an
additional enclosure through the axis. Put
\[
 a=(w_y,yC,yZ,2yn^3),\qquad b=(w_{yy},R,P,U).
\]
For \(v=f/J^2\) the linearized constraints give
\(B_y=yF,\ yF_y=4nGd+2n^2D-3F,\ yd_y=v-2d\) and
\(D_y=2yn^2D+4ynGd\). Varying the physical right side at fixed
radius gives
\[
 L=Bw_y+2B_yw+2y(3n^2Gd+n^3D)-3B_y n-3ySd=a\cdot r .
\]
Differentiating with these four constraints yields \(L_y=b\cdot r+Zv\).
Thus \(Nf=ck\) with
\[
 k=J^2 L,\qquad k_x=(2JJ_xa-J^3b)\cdot r-JZf .
\]
Form the coefficients before taking absolute values. Add the local
norm \(\sup|JZ|\) for full input, or \(\alpha\sup\sqrt W|JZ|\)
for high input, to the nonlocal derivative norm. Add the anchor
\(J^2(CF+Zd+2n^3D)\) at \(t=1\) in quadrature, using \(B(1)=0\).

For the full nonlocal derivative, integrate the square of the bound
\(a_0+b_0/\sqrt t\) exactly on every cell away from zero. At the axis
cell Minkowski in \(dy\) gives \(\|A_p\|_2\le1/(p+1/2)\), by bounding
the norm of the argument scaled by \(u\) by \(u^{-1/2}\) times its
original norm. Convert to \(dt\) with \(r_J=\sqrt{J_{\max}/J_{\min}}\)
on that cell. This gives \(\|d\|_2\le 2r_J/(3J_{\min}^2)\) and
\(\|F_1\|_2\le 8r_J\sup|nG|\|d\|_2/5\). For the full \(H\) estimate
use \(|f(x)|^2\le(1+x)\|f\|_H^2\), hence the factor \(\sqrt{3/2}\).

For the signed high bound define
\[
\begin{aligned}
 a_2&=(w_{yyy},4yw_{yy}-4w_y+12n_y,
 P_y+4ynGU-2p_*,U_y+2yn^2U),\\
 V&=[2(J_x^2+JJ_{xx})a-5J^2J_x b+J^4a_2]\cdot r+J^4RF_y,\\
 L_*&=(5J_xZ-J^2 Z_y)/2-J^2p_*.
\end{aligned}
\]
Indeed the constraints give
\(L_{yy}=a_2\cdot r+RF_y+(Z_y+p_*)v+Zv_y\).
Using \(v_y=-f_x/J^3+2J_x f/J^4\) and \(m=-JZ\), one obtains
\(k_{xx}=V+(m_x/2-L_*)f+m f_x\). Both endpoints of \(f\) vanish.
An integration by parts followed by
\(2\Re(\bar f f_x)=(|f|^2)_x\) cancels \(m_x/2\). Consequently the
unit high signed form is bounded by
\[
 \Re\langle f,Nf\rangle_H
 \le c\left(\alpha^2\max(0,\sup WL_*)+\alpha\|\sqrt W V\|_2\right).
\]

In the positive part of the supremum an upper bound on \(W\) suffices
for nonnegative \(L_*\). Points with negative \(L_*\) contribute at
most zero, which is included in the maximum.

Use \(F_y=(4nGd-3F_1)/y+2A_3((n^2D)_y)\) to bound \(\sqrt t|F_y|\).
At the first cell \(|f(1-t)|\le\sqrt t\) gives
\[
 |d|\le a_0\sqrt t,\quad a_0=2\sup h/(5\inf E^2),\quad
 |F_1|\le \frac{8\sup(E^2J)\sup|nG|a_0}{7\inf E^3}\sqrt t.
\]
The factor \(2/7\) comes from integrating \(u^{5/2}\) on \([0,1]\).
Where \(|V|\le A+B/\sqrt t\), integrate
\((1-a)(tA^2+2\sqrt t AB+B^2)\) exactly over \([a,b]\) to bound
the weighted square. This avoids losing the full cell near zero.
The integrations by parts apply first to smooth high inputs. Density
of polynomial high inputs and the established operator bounds extend
the inequalities to the complex Hilbert spaces.
