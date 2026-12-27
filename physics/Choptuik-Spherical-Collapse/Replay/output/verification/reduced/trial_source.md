# Trial direction at the true optical phase

[Reconstruction](trial_source.py) · [Laurent arithmetic](trial_source_math.py) ·
[Record](trial_source.json) · [Tests](../../../tests/test_reduced_trial_source.py)

This verifies the trial estimates used by the [dominant line](dominant.md)
by evaluating the physical section on the full radial interval. The same
chart gives direct bounds on the RT launch used in [dual transport](dual_kernel.md).
Only the first dual trajectory enters the trial residual. The second column
is used separately in the [entry comparison](entry.md), after the dominant
line and its tangent estimate are available.

| Quantity | Outward bound |
| --- | ---: |
| RT launch wave error in physical sup norm | \(1.333\,10^{-40}\) |
| RT launch physical slope error | \(1.026\,10^{-35}\) |
| \(J\) lower bound | \(0.41057\) |
| \(\|J_x\|_\infty\) | \(11.749\) |
| \(\|D\|_H\) | \(1+2.84\,10^{-20}\) |
| \(\lvert\ell D-1\rvert\) | \(7.978\,10^{-30}\) |
| \(\|D_{xx}\|_2\) | \(13.455\) |
| Anchored to weighted launch embedding | \(104.484\) |
| Nominal signed cone defect | \(2.247\,10^{-18}\) |
| Nominal signed \(H\) defect | \(6.093\,10^{-16}\) |
| \(H\) defect including published terminal caps | \(6.455\,10^{-16}\) |
| \(H\) defect using the actual first terminal row | \(6.206\,10^{-16}\) |
| Physical slope defect allowing \(1.5\,10^{-13}\) detuning | \(4.902\,10^{-12}\) |
| Conditional physical slope charge for the difference of the two columns | \(0.019229\) |

## Inputs and replay

Run from the repository root with the pinned RT reference present.

~~~sh
.venv/bin/python -B output/verification/reduced/trial_source.py --entry
.venv/bin/python -B output/verification/reduced/trial_source.py --check --entry
.venv/bin/python -B output/verification/reduced/trial_embedding.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_trial_source.py tests/test_reduced_trial_embedding.py
~~~

The first command repeats the arithmetic. The second authenticates the
saved record and repeats its scalar comparisons only. The default reference
is tmp/track2-cert/RefAplusB.dat. Use --reference for another copy and
--phase for an additional Arb interval for the true rising optical turn.
The optional --write saves a byte-identical replay. Use --output for a
separate result. The Python API is run(phase=None, reference=REFERENCE),
inspect(), check(report, bounds), and check_entry(report, bounds).
The checks accept both sets of parameters from [dominant.py](dominant.py).

The [RT existence theorem](rt_proof.md), coefficient conventions, weighted radius
\(2^{-277}\), [Bondi identities](../../../plan/centre_cone/hypothesis_lwp_proof.md),
half-odd symmetry and [incoming-label equations](../../../plan/centre_cone/bondi_stage4_ray_labels.md)
remain analytic inputs. The program uses the [dyadic parser](../../../plan/centre_cone/rt_point_checks.py),
the [turn locator](../../../plan/centre_cone/bondi_stage4_ray_initial.py)
and the \(T_{\rm RT}\) enclosure in the
[RT certificate](../../../plan/centre_cone/results/hypothesis_b_cert.json).
The [independent phase calculation](phase_source.py) supplies a second
check of the optical turn and duration. An extra phase enclosure must
overlap the located turn. We propagate their union. The sole phase
argument in this calculation is the true turn in the two pulled-back
RT fields, including the evaluations at \(\rho x\). Its positive offset
below \(2\,10^{-13}\) from the binary start is checked for consistency
with the separate forward estimate. The trial uses no forward Green
packet, spectral count, matched eigenvector or phase derivative estimate.

The terminal input is the first row of the authenticated
[trajectory record](dual_kernel_trajectory.json). Its interpretation
depends on the [shape comparison](shape_residual.md), [field and derivative
checks](dual_kernel.md), transport and regularity. The five terminal
proposals in [the raw archive](graph_residual.rays.gz) must agree file by
file with the last slab of the shape calculation. A hash identifies a
calculation and does not establish its mathematical implications.
The [live test](../../../tests/test_reduced_trial_source.py) denies access
to the previous section arithmetic and logs. It also reverses each of the
four response signs separately and requires a nominal residual lower
bound greater than one each time.

## Independent optical chart

With \(\nu=\mu_{\rm RT}\), \(\rho=e^{-2\pi\nu}\), and optical turn \(\phi\),
evaluate \(\omega_2,\omega_4\) at
\[
 \xi=(x-1)/(x+1),\qquad t=\phi-\log(1+x)/\nu .
\]
Use the 561 nodes \(x=(1+\cos(i\pi/560))/2\). At the nodes we perform an
Arb matrix product in \(T_j(\xi)\), followed by summation against
\(e^{imt/2}\) and taking real parts. The dyadic integers have multiplicity
two for each nonzero index. The real-axis bound for every coefficient
outside \(m\le176,\ j\le344\) is its absolute component sum with the
same weight and dyadic scale. An Arb cosine transform encloses the
interpolant of the complete finite reference.

For a Bernstein ellipse of radius \(R\) in \(2x-1\), put
\(a=(R+R^{-1})/2,\ b=(R-R^{-1})/2,\ p=(3-a)/2\). Then
\(\Re(1+x)\ge p\) and \(|\Im t|\le b/(2p\nu)\). The ellipse
parametrization gives \(|x|-\Re x\le a-1\), hence
\[
 \left(\frac{|\xi-1|+|\xi+1|}{2}\right)^2-1
 =\frac{2(|x|-\Re x)}{|1+x|^2}\le\delta=\frac{2(a-1)}{p^2}.
\]
At \(R=1.3\) sum the entire finite reference in absolute values with
weights \((\sqrt{1+\delta}+\sqrt{\delta})^j e^{mb/(4p\nu)}\), obtaining
an upper bound \(M\). The shifted Chebyshev derivative bound
\((2j^2)^k\) applies both to degree \(j\) and its lower alias.
For divided derivative order \(k=0,\ldots,3\), the interpolation error,
starting at \(h=561\), is at most
\[
 \frac{4M(2h^2)^kR^{-h}}{k!\,[1-((h+1)/h)^{2k}/R]} .
\]
For the true correction, at \(R_u=1.005\) the two weights are
within \(5/4\) and \(65/64\) per index. Cauchy's bound adds
\(2^{-277}/d^k\) with \(d=(R_u+R_u^{-1}-2)/4\), the distance from
the interval to that ellipse in the \(x\) plane.

For the rest of the calculation the midpoint of a function is a symmetric
integer Laurent polynomial \(z^{-d}p(z)/U\), where \(U=2^{288}\),
\(2x-1=(z+z^{-1})/2\), \(d\le768\). A scalar \(e/U\) bounds the uniform
remainder. The Arb working precision is 384 bits. Midpoint products use
exact convolution, charge the entire discarded coefficient mass and
verify an error at most one integer unit per retained slot after
rescaling. For the input remainders add
\((e_f\|p_g\|_1+e_g\|p_f\|_1+e_f e_g)/U^2\).
A binary64 reciprocal proposal followed by three integer Newton steps
is verified by \(r=\|1-fq\|_\infty<1\), enlarging \(q\) by
\(\|q\|_\infty r/(1-r)\). For exponentials halve the argument to norm
at most one, use 62 Taylor terms beyond the constant with remainder
\(3/63!\) and square back.

Composition uses backward Clenshaw. For \(0\le y\le1,\ t=2y-1\)
take zero final states and compute
\(b_j=c_j+2tb_{j+1}-b_{j+2}\) down to \(j=1\), then
\(b_0=c_0+tb_1-b_2\). Keep the polynomial midpoint at each step.
The discarded error, including uncertainty of \(t\), acts as a pointwise
perturbation of \(c_j\). Its contribution to the final value is bounded
by its size since \(|T_j(t)|\le1\). Sum these local costs and the
outer uniform remainder. Derivative enclosures are composed separately.
No uniform remainder is differentiated.

Write \(H_k a(x)=\int_0^1 r^k a(1-r+rx)\,dr\). The approximation \(p\)
to \(H_k a\) is verified by the sup norm of
\((k+1)p-(1-x)p'-a\), divided by \(k+1\). Integrating the defect gives
this bound and \((H_k a)'=H_{k+1}a'\). Use divided derivative jets and
the following chart formulas with \(x=0\) at the cone.
\[
\begin{aligned}
 h&=\omega_2/[\nu(1+x)],\quad s=e^{-\int_0^x h},\quad
 Y=(1-x)s,\quad J=-Y_x=s+Yh,\\
 n&=-\omega_4/[\sqrt2\,\nu(1+x)J],\qquad
 w=2n-Yn_x/J,\qquad w_Y=-w_x/J,\\
 g&=\exp\int_x^1 2Yn^2J,\quad \bar g=H_0(gJ)/s,\qquad g_c=\bar g(x=0),\\
 G&=g/g_c,\quad b=\bar g/g_c,\quad
 b_Y=(1-x)H_2(2s^2n^2gJ)/(s^2g_c).
\end{aligned}
\]
The minimum of a function \(p\) on a 4097-node angular grid is lowered
by the value remainder and
\((\|p_x\|_\infty/2+\|p_{xx}\|_\infty/4)(\pi/4096)^2/8\)
using linear interpolation of the true function in the angle.
This certifies \(J>0\), hence the full range \(0\le Y\le1\).
Before using the dual transport, compose the exact degree-256 RT launch
polynomial \(P\) and its physical derivative with \(Y\). The bounds on
\(P(Y)-w\) and \(P'(Y)-w_Y\) in the table cover the launch allowances
\(1.933\,10^{-39}\) and \(10^{-22}\) directly.

## Norm and normalization

The [trial](../../../plan/centre_cone/results/bondi_stage4_refined_mode.json)
specifies a degree-192 dyadic polynomial \(n_1\). Verify the exact
coefficient identity between \(W=2n_1+Y n_1'\) and the initial linear
shape polynomial after undoing its \(2^{-14}\) scaling. Set \(D=J^2W(Y)\).
The curvature estimate uses
\[
 D_{xx}=2(J_x^2+JJ_{xx})W-5J^2J_x W_Y+J^4W_{YY}.
\]
For \(\|f\|_H^2=|f(0)|^2+\|f_x\|_2^2\) the squared midpoint derivative
is integrated exactly via \(\int_0^1T_k(2x-1)dx=1/(1-k^2)\) for even
\(k\), zero for odd \(k\). Add the derivative remainder to the resulting
norm. The anchor is evaluated separately at \(z=-1\).

Normalize the [81 integers](../../../plan/centre_cone/bondi_stage4_tangent.py)
by their Euclidean norm to get \(d\). Then
\[
 \ell D=d_0D(0)+\sum_{j=0}^{79}d_{j+1}\sqrt{2j+1}
                 \int_0^1 P_j(2x-1)D_x(x)\,dx .
\]
Integrate the derivative midpoint against each shifted Legendre
polynomial using exact rational mixed moments \(c_{j,k}=\int P_jT_k\).
Their first row consists of the Chebyshev integrals above, and
\[
 (j+1)c_{j+1,k}=(2j+1)(c_{j,k+1}+c_{j,|k-1|})/2-jc_{j-1,k}.
\]
The uniform derivative error is paid once by orthonormality.

## Weighted launch embedding

The [embedding check](trial_embedding.py) uses the same physical chart
and authenticates the exact [signed weight](../../../plan/centre_cone/bondi_stage4_shape_weight.py)
file against the pin in [entry](entry.py). Let \(p\) be the polygon with
values KNOTS divided by 10000 at \(i/128\), \(0\le i\le128\). The anchored
inequality \(|f(x)|\le\sqrt{1+x}\|f\|_H\) gives
\[
 \left\|\frac{f}{J^2p(Y)}\right\|_\infty
 \le \frac{\sqrt2}{\min_{0\le x\le1} J^2p(Y)}\,\|f\|_H .
\]
To enclose the denominator use \(N=16384\) cells in angle, from axis to
cone. Evaluate both endpoint series by 384-bit Arb DFT and include the
uniform remainders. In each cell subtract
\(\pi\|J_x\|_\infty/(4N)\) from the smaller endpoint lower bound on
\(J\), using the nearest endpoint in angle. All these bounds are
positive. Therefore \(Y\) is increasing with angle from zero to one.
The two endpoint enclosures give the entire physical cell. Round its
endpoints outward to multiples of \(2^{-80}\), intersect with \([0,1]\)
and evaluate the polygon exactly at the two endpoints and every enclosed
knot. Round the lower bound for \(J\) down on the same grid and
multiply its square by the polygon minimum. Taking the least product
over all cells proves a factor
below \(104.484\), enough for the \(106\) used in the
[finite graph](graph_residual.md). The [tests](../../../tests/test_reduced_trial_embedding.py)
include cells that cross an interior minimum and both physical endpoints.

## Signed terminal response

Let \(T=T_{\rm RT}\), \(k=J(\rho x)\). The initial radius of the ray
reaching \(x\) is \(Y(\rho x)\). Thus
\[
 a=1-Y(\rho),\quad \tau_*=-\log a,\quad E=e^{-T}/a,\quad
 \eta=\frac{Y(\rho x)-Y(\rho)}{a},\quad \eta_x=-\rho k/a,\quad
 L=\frac{e^{-T}J}{\rho k}.
\]
The normalized time \(500\tau_*-257\) lies in \((-1,1)\) on slab 128.
The same angular interpolation lower bound certifies
\(e^{-T}J-.21\rho k>0\). We have \(L>.21\), \(0\le\eta\le1\) with
\(\eta(0)=1,\ \eta(1)=0\).

From the five degree-23 time proposals with denominator \(2^{164}\)
extract the linear coefficient of the amplitude interpolant with spacing
\(2^{-27}\). Its stencil on the raw integers is
\((1,-8,0,8,-1)/(12\cdot2^{137})\). The errors relative to the true
variation come from the transport. Put \(V=\delta L,\ U=\delta M\),
\(I=\int_0^\eta V,\ I_e=I(1)\). At fixed labels the clock and radius
changes are \(\delta s=-I_e/E,\ \delta X=(I-XI_e)/E\).
For \(w=EM/L^2\) subtract \(w_s\delta s+w_X\delta X\) to fix the
physical clock and radius. Use \(w_s=(b-X)w_X+(2b_X-1)w+2Xn^3G-3b_Xn\)
and the terminal signs \((-w,-n)\) relative to the initial background.
Writing \(A\) for the signed derivative, \(\lambda=\rho e^T\), and
\(m=100.15346556405219474910905\), the residual is
\[
\begin{aligned}
 -(A-m)D&=\alpha U+\beta V+\sigma I+\chi I_e+mD,\\
 C&=bw_Y+b_Y(2w-3n)+2Yn^3G,\\
 \alpha&=E\lambda^2k^2,\quad \beta=2\lambda Jkw,\quad
 \sigma=J^2w_Y/E,\quad \chi=-J^2 C/E .
\end{aligned}
\]
The derivative uses \(I_x=V\eta_x\). For the ordered errors in
\(V,U,V_\eta,U_\eta\), with \(B(f,g)^2=|f(0)|^2+\|g\|_2^2\), the gains
are
\[
 B(\beta,\beta_x+\sigma\eta_x)+\|\sigma\|_H+\|\chi\|_H,\qquad
 \|\alpha\|_H,\qquad\|\beta\eta_x\|_2,\qquad\|\alpha\eta_x\|_2 .
\]
These are below \(703.565,15.599,14.146,6.741\). Apply them to
\(2^{14}\) times the first terminal row read as exact dyadics, and
separately to \(2^{14}\) times its published caps
\((2\,10^{-25},10^{-24},5\,10^{-23},2\,10^{-22})\).

## Physical slope used in entry

For nominal optical residual \(r\) bound the physical derivative by
\[
 j^3\|r_x\|_\infty+2j^4\|J_x\|_\infty\|r\|_\infty,\qquad j=1/J_{\min}.
\]
Both sup norms use the integer coefficient sums and uniform remainders.
Charge detuning by \(|\mu-m|\|W_Y\|_\infty\). For the four terminal
errors differentiate the response divided by \(J^2\), using
\(\eta_Y=E/L\), \(\|L_Y/L\|_\infty\le l=(1+\rho)j^2\|J_x\|_\infty\)
and \(L_-=.21\). In the same order, with sup norms implicit, the gains
are
\[
 \frac{3|w_Y|+2l|w|}{L_-}+\frac{|C_Y|+|w_{YY}|}{E},\quad
 \frac{2l E}{L_-^2},\quad\frac{2|w| E}{L_-^2},\quad\frac{E^2}{L_-^3}.
\]
For the difference of the two columns the same proposals cancel.
Use \(2^{14}\) times the first row plus the already descaled second row.
The resulting charge plus ten times the trial slope error is less than
\(.00031\mu\). With the tangent sup bound and the conditional second
column at initial slope radius \(.002\), the argument in
[entry](entry.md#the-physical-slope-before-the-matched-return)
therefore gives the required launch slope below \(.000031\).
