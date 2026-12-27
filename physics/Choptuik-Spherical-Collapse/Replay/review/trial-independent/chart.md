# Optical variables, launch and terminal derivative

[Verifier](chart.py) · [Output](chart.json) · [Tests](test_chart.py) · [Phase and clock](phase.md)

For the true rising turn and
\(m=100.15346556405219474910905\), this calculation bounds the signed residual
\(\|(A-m)D\|_H\), where
\[
 D=J^2 W(Y),\qquad
 \|f\|_H^2=|f(0)|^2+\int_0^1 |f_x|^2\,dx .
\]
It supplies the nominal term and gains in the terminal error comparison. The
[complete verification](verify.py) also requires rigorous transport from the
launch to the terminal slab.

Use the repository root with the raw slab packets installed.

~~~sh
.venv/bin/python -B review/trial-independent/chart.py --bits 384
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/trial-independent/test_chart.py
~~~

This stage uses the dyadic RT table, the defining degree-192
[trial profile](../../plan/centre_cone/results/bondi_stage4_refined_mode.json)
and five raw shape packets on each of slabs 0 and 128. Every packet is
identified by the SHA-256 of its decompressed bytes. The five terminal
polynomials are proposals. Their presence establishes no bound on a flow.
The mathematical inputs are the RT hypotheses specified in [phase.md](phase.md),
the regular equations and the half-return symmetry. The chart uses the
[Bondi normalization](../../output/verification/reduced/continuum_proof.md)
and [incoming coordinates](../../plan/centre_cone/bondi_stage4_ray_labels.md).
All numerical bounds here are generated directly from these inputs. The
arithmetic trusts Python integers and the inclusion properties of Arb,
including its matrix, polynomial and Fourier routines.

## Input fields on the optical interval

Write \(x=0\) at the cone, \(x=1\) at the axis and set
\[
 \xi=(x-1)/(x+1),\quad t=\phi-\log(1+x)/\nu,\quad
 \rho=e^{-2\pi\nu}.
\]
Use the two pulled fields \(\omega_2(t,\xi),\omega_4(t,\xi)\).
At 769 nodes \(x_i=(1+\cos(i\pi/768))/2\), a ball matrix product
evaluates the radial Chebyshev series, then sines and cosines give the
time sum. The evaluation includes modes \(m\le250,j\le500\).
Every omitted real-axis term is charged by the sum of the absolute real
and imaginary components, with both nonzero-index multiplicities and
the dyadic scale from [phase.md](phase.md). The node intervals thus cover
the full finite reference. The cosine transform encloses its interpolating
polynomial.

The 416-bit regression tests additionally evaluate both fields at
\(x=1/2\), where \(\xi=-1/3\), using every nonzero coefficient. The integers
\(p_j=3^j T_j(-1/3)\) satisfy \(p_0=1,p_1=-1,p_j=-2p_{j-1}-9p_{j-2}\).
This permits exact radial summation for each Fourier mode independently of
the ball matrix calculation. The interval computed by this direct sum
must lie inside the corresponding polynomial enclosure.

Here is the truncation argument for the derivatives. For a Bernstein ellipse
in \(2x-1\) of parameter \(R\), write \(a=(R+R^{-1})/2,\ b=(R-R^{-1})/2\),
\(p=(3-a)/2\). Then \(\Re(1+x)\ge p\), hence
\(|\Im t|\le b/(2p\nu)\). On the boundary with angular parameter \(\theta\),
\(|x|=(a+\cos\theta)/2\) and
\(\Re x=(1+a\cos\theta)/2\). Thus
\[
 \left(\frac{|\xi+1|+|\xi-1|}{2}\right)^2-1
 =\frac{2(|x|-\Re x)}{|1+x|^2}
 \le \delta=\frac{2(a-1)}{p^2}.
\]
The factors per time and radial index are bounded respectively by
\(e^{b/(4p\nu)}\) and \(\sqrt{1+\delta}+\sqrt\delta\).
At \(R=1.3\), the program multiplies **all** finite reference components by
these powers and sums their absolute values, obtaining a bound \(M\).
By integrating the Laurent coefficients on the bounding circle,
Chebyshev coefficient \(j\) is at most \(2MR^{-j}\). Lobatto interpolation
of a Chebyshev term gives its lower-degree alias. Each of their ordinary
derivatives of order \(k\) costs at most \((2j^2)^k\) by iterating the
shifted Markov inequality. Consequently, starting at \(h=769\), the full
error in ordinary derivative \(k=0,1,2,3\) is bounded by
\[
 \frac{4M(2h^2)^kR^{-h}}{1-(1+1/h)^{2k}/R}.
\]
The upper bound on successive ratios is checked below one. For the unknown
RT correction the code takes \(R_0=1.005\) and checks both factors against
the RT weights \(65/64,5/4\). A disk of radius
\(d=(R_0+R_0^{-1}-2)/4\) about any point in \([0,1]\) fits in this ellipse
by the sum-of-distances test. Thus Cauchy's formula charges the ordinary
derivatives by \(k!\,2^{-277}/d^k\). The finite reference and the correction
can use different ellipses because only the reference is interpolated.

## Function arithmetic

The verifier works on the unit circle with \(2x-1=(z+z^{-1})/2\).
An even Laurent polynomial is represented by a ball polynomial shifted by
1024. For each real \(x\), some symmetric choice of coefficients encloses
the true value there. Choices may vary from point to point. Multiplication
is polynomial convolution followed by a charge of the entire discarded
absolute coefficient sum to the constant ball. For nonlocal operations the
code first separates a fixed midpoint Chebyshev polynomial and a uniform
remainder equal to the sum of coefficient radii. In particular, no generic
ball polynomial is differentiated. Each derivative is derived separately.

- Composition uses the identities \(T_{2i}=2T_i^2-1\) and
  \(T_{2i+1}=2T_iT_{i+1}-T_1\) recursively. These identities are exact for
  every argument. The balanced recurrence limits the growth of ball widths.
- For \(f(\rho x)\), the midpoint polynomial after composition still has
  degree at most 1024. Its cosine interpolation is exact up to the enclosed
  node and transform errors. Add the original remainder once.
- If \(r=\|1-fq\|_\infty<1\) for a polynomial candidate \(q\), enlarge it by
  \(\|q\|_\infty r/(1-r)\) to enclose \(1/f\). This check handles the full
  ball input, independently of how the candidate was generated.
- For \(f=p\pm e\) with fixed midpoint \(p=\sum a_i T_i\), the exponential
  of \(p\) is bounded on the ellipse by \(M=\exp(\sum |a_i|R^i)\). The code
  tries a finite list of \(R>1\) and uses a valid bound
  \(4MR^{-1024}/(R-1)\) for the interpolation error. Charge a further
  \(\|\exp p\|_\infty(\exp(e)-1)\) on the real interval.
- An integral on an interval of length at most one costs at most the uniform
  remainder plus any discarded primitive coefficient. For
  \(H_k f(x)=\int_0^1 t^k f(1-t+tx)\,dt\), validate a polynomial \(q\)
  by bounding \((k+1)q-(1-x)q'-f\) and dividing its sup bound by \(k+1\).
  Indeed \(H_k((k+1)q-(1-x)q')=q\) by the fundamental theorem. Also
  \((H_k f)'=H_{k+1} f'\).
- For \(B(f,g)^2=|f(0)|^2+\|g\|_2^2\), evaluate the anchor directly.
  Square the fixed midpoint of \(g\) at **full** product degree, integrate
  each shifted Chebyshev term with moment \(0\) at odd indices and
  \(1/(1-j^2)\) at even indices, take the square root after adding the
  squared anchor, then pay the \(g\) remainder once.
  Positive bounds are printed by rounding the exact dyadic upper endpoint
  upward with integer division.

## Chart and initial errors

The RT-to-Bondi identities yield
\[
\begin{aligned}
 h&=\frac{\omega_2}{\nu(1+x)},\quad s=\exp(-\int_0^x h),\quad
 Y=(1-x)s,\quad J=-Y_x=s+Yh,\\
 n&=-\frac{\omega_4}{\sqrt2\,\nu(1+x)J},\quad
 w=2n-Yn_x/J,\quad w_Y=-w_x/J,\\
 g&=\exp(\int_x^1 2Yn^2J),\qquad b_0=H_0(gJ)/s,\quad g_c=b_0(0),\\
 b&=b_0/g_c,\quad G=g/g_c,\quad b_Y=(1-x)H_2(2s^2n^2GJ)/s^2 .
\end{aligned}
\]
The last identity follows by integrating \((gY-\int_x^1 gJ)_x=g_xY\).
It remains regular at the axis. For the midpoint \(J=\sum a_jT_j\), the
angular derivative is bounded by \(\sum j|a_j|\). Subtract the uniform
remainder and that derivative bound times \(\pi/(2\cdot16384)\) from
the lowest grid sample. The positive result and the exact endpoints give
\(Y([0,1])=[0,1]\). The code differentiates the chart by the product and
quotient rules up to \(n_{xxx}\), needed for \(w_{Yx}\).
For instance
\[
 w_{xx}=4n_{xx}-n_xJ_x/J-Yn_{xxx}/J
   +Y(2n_{xx}J_x+n_xJ_{xx}-2n_xJ_x^2/J)/J^2 .
\]

The prescribed W is \(2n_1+Yn_1'\), with \(n_1\) the degree-192 dyadic
polynomial in the mode file. Its listed multiplier is unused.
\(D_x=2JJ_xW-J^3W'\). The calculation gives \(\|D\|_H<1+3\,10^{-20}\).

At the left face of slab 0 evaluate the actual raw proposals. For each
field the zero node gives the base. The linear coefficient of the
degree-four amplitude interpolant on the nodes \(k\,2^{-27}\) follows
by differentiating the Lagrange cardinal polynomials at zero. In order
\(k=-2,\ldots,2\), the stencil on the raw dyadic numerators is
\((1,-8,0,8,-1)/(12\cdot2^{137})\). Compare base \(M\) to \(w\) and
the linear coefficient to \(W\), including derivatives in physical
radius, which agrees with the launch label. The tangent comparison can
be made directly on the full physical interval. All errors below
are in **unscaled** physical units.

| Launch error | Upper bound |
|---|---:|
| Base \(M\) | \(1.168\,10^{-35}\) |
| Base \(M_y\) | \(2.713\,10^{-32}\) |
| Linear \(M\) | \(1.111\,10^{-28}\) |
| Linear \(M_y\) | \(1.585\,10^{-25}\) |

The discrepancy already includes the jump to the first raw polynomial.
The separate \(L\) error rows in the JSON compare against the exact
initial \(L=1,\ \delta L=0\).

## Physical response and gains

The ray ending at optical \(x\) launched at \(Y(\rho x)\). Use
\[
 a=1-Y(\rho),\quad \tau=-\log a,\quad E=e^{-T}/a,\quad
 k=J(\rho x),\quad \eta=(Y(\rho x)-Y(\rho))/a .
\]
The normalized time \(500\tau-257\) is strictly inside slab 128
(absolute value below .430). The label \(\eta\) decreases from 1 to 0,
\(\eta_x=-\rho k/a\), and \(L=e^{-T}J/(\rho k)\) by radial differentiation.
At this time evaluate the slab-128 linear coefficients \(V=\delta L\),
\(U=\delta M\) by the same stencil. Write \(I=\int_0^\eta V,\ I_e=I(1)\).

To derive the response, first vary the fixed-label identities
\(E=\int_0^1 L,\ X=E^{-1}\int_0^\eta L,\ w_*=EM/L^2\).
This gives \(\delta s=-I_e/E\), \(\delta X=(I-XI_e)/E\) and
\(\delta w_*=EU/L^2+w_*I_e/E-2w_*V/L\).
To fix the physical clock and radius subtract
\((w_*)_s\delta s+(w_*)_X\delta X\).
At the half-return \(X=Y,\ w_*=-w,\ n_*=-n\) and the wave equation gives
\[
 (w_*)_s=-C+Yw_Y+w,\qquad
 C=bw_Y+b_Y(2w-3n)+2Yn^3G .
\]
Insert these equalities and multiply by \(J^2\). The signed map has
an additional minus sign, so the negative of its trial residual is
\[
 r=\alpha U+\beta V+\sigma I+\chi I_e + mD,
 \quad
 \alpha=E\lambda^2k^2,\ \beta=2\lambda Jkw,\quad
 \sigma=J^2w_Y/E,\quad \chi=-J^2 C/E,\quad \lambda=\rho e^T.
\]
For the nominal residual insert the proposed variations, differentiate
with \(I_x=V\eta_x\), and price \(B(r,r_x)\). The nominal upper bound is
\(6.092284682267245\,10^{-16}\), with anchor below \(2.247\,10^{-18}\).
The implementation checks derivative consistency against the integrated
functions as an additional diagnostic. The test suite changes each
response sign in turn, which makes the anchor alone exceed one.

For the true variation add the four unscaled error bounds from transport
multiplied by the following gains. Differentiating the expression for \(r\)
separates the \(V\) term with coefficient \(\beta_x+\sigma\eta_x\) from
the \(V_\eta\) term. Both \(\delta I\) and \(\delta I_e\) are bounded by
the supremum of the variation error in \(V\).

| Error | Gain | Upper bound |
|---|---|---:|
| \(V\) | \(B(\beta,\beta_x+\sigma\eta_x)+B(\sigma,\sigma_x)+B(\chi,\chi_x)\) | 703.565 |
| \(U\) | \(B(\alpha,\alpha_x)\) | 15.599 |
| \(V_\eta\) | \(\|\beta\eta_x\|_2\) | 14.146 |
| \(U_\eta\) | \(\|\alpha\eta_x\|_2\) | 6.741 |

The code also proves a sharper \(V\) gain below **354.247**. In the two
primitive terms use the common value \(I=I_e\) at the anchor. In the
derivative, split the second integral at \(\eta\). The coefficients of
the \(V\) error on the two pieces are \(\sigma_x+\chi_x\) and \(\chi_x\).
Cauchy–Schwarz on the full unit interval therefore allows replacing the
last two summands of the \(V\) gain by
\[
 \sqrt{ |(\sigma+\chi)(0)|^2+
 \int_0^1 \big(\eta(\sigma_x+\chi_x)^2+(1-\eta)\chi_x^2\big)\,dx } .
\]
The JSON calls this improved total gain (including the first summand)
**gain_V_combined**. Both gains hold without sign or smoothness assumptions
on the value error beyond those needed to define the differentiated response.
