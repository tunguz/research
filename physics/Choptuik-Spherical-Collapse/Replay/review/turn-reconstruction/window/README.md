# Stage 4 · the small-amplitude moving section

[Certificate](certificate.json) · [Raw data and time enclosure](build.py) ·
[Integer spatial sweep](bracket.cpp) · [Scalar estimates](bounds.py) ·
[Tests](test_bracket.py)

This reconstruction addresses the terminal bracket and the signed
second-order estimate in [the positive-side proof](../../../paper/four_stage_review/positive.tex).
It starts with the five decompressed Lagrange proposals for slab 128, the
two defining radial polynomials, the weight knots, and the interval for
\(\tau_*\) in the [new Stage 2A chart](../../trial-reconstruction/README.md).
It reads no earlier window verifier or window report. The calculation
uses integers and fractions throughout.

**PASS_WINDOW_SECTION_GIVEN_INPUTS.** On the full closed bracket
\(\tau_*\pm10^{-13}\) and for either sign of \(|t|\le3.63\cdot10^{-14}\),
the 1,048,576-cell computation gives the strict bounds below. In the raw
certificate divide every field under **raw** by \(2^{44}\) except
**max_cell**, which is the zero-based location of the largest cell charge.

| Quantity | Certified inequality |
|---|---:|
| \(L,E\) | \(L>.21873,\ E>.29832\) |
| \(S_\tau\) | \(>3.31502\) |
| \(\lvert\lambda\rvert\) for the small crossing | \(<.796\) |
| \(\lvert Z_\tau\rvert,\lvert M_\tau\rvert\) | \(<4.105,\ <22.166\) |
| \(\lvert Z_{\tau\tau}\rvert,\lvert M_{\tau\tau}\rvert\) | \(<56.784,\ <226.978\) |
| \(\lvert\delta Z_\tau\rvert,\lvert\delta M_\tau\rvert\) in the growing direction | \(<46.486,\ <19.955\) |
| Weighted nominal second-order quotient | \(<4.151\) |
| Including \(41\cdot700\cdot5\cdot10^{-8}\) | \(<4.153\) |
| Extended homogeneous and unweighted rows | \(<1410.036,\ <675.001\) |

The original inequality requiring a nominal bound of 52.732 has ample
slack. Independent mesh runs with 65,536 and 524,288 uniform radial
cells give bounds below 47.416 and 7.022, respectively.

## Rebuild

Run from the repository root, with the raw proposal tree installed and
the fresh trial chart already built. The default paths are
**tmp/stage4-shape/lin** and **tmp/turn-reconstruction/trial/chart.json**.
Options **--lin** and **--chart** override them.

~~~sh
d=review/turn-reconstruction/window
w=$(mktemp -d)
p=.venv/bin/python
"$p" -E -B -S "$d/build.py" --out "$w"
cmp "$d/certificate.json" "$w/certificate.json"
"$p" -E -B -S "$d/test_bracket.py" -v
"$p" -E -B -S "$d/build.py" --cells 524288 --out "$w/second"
~~~

The build requires a C++20 compiler supporting signed 128-bit integers
and undefined-behavior sanitization. The 1,048,576-cell run uses about
400 MiB for the principal arrays. The Python code uses only the standard
library. The tests compare arithmetic with rational extrema, including
negative multipliers, exact series quotients for both signs, and a source
derivative case where a spurious extra factor of \(g\) would change the
answer.

## Premises and order of proof

The regular RT trajectory, optical identities, continuation, differentiable
first variation, signed normalization and cancellation at the base section
are analytical hypotheses. The following independent bounds are used.

* The [boundary calculation](../boundary/) supplies
  \(\lvert f^{(j)}\rvert<(13,445,18000,1210000)_j\),
  \(\lvert n\rvert<3.84,\ G<1.65,\ 0\le b_X<1.6,\ b_X/X<5.19\),
  displacement bounds \(2X(1-X)|f_X|<134,\ |f_s|<168\), and section
  coefficients \(|\alpha|<.028,\ |\beta|<.014\).
* For the optical and spectral inputs use the embedding factor 105,
  \(\rho J(\rho\xi)/J(\xi)<.817,\ T<1.723\), trial slope below
  \(29.4\), derivative residual below \(2.35\cdot10^{-13}\),
  \(\lVert v-D\rVert_H<1.85\cdot10^{-17}\), \(\eta>.99\),
  and \(|\mu-100.15346556405219474910905|<5.5\cdot10^{-14}\).
  The base crossing lies above .513137. The weighted homogeneous
  response of the physical section at this crossing is below 1410.
* The base comparison and its tube give gain 38, \(L>.21,\ |U|<30\),
  \(|N|<13,\ g<7,\ j<170\), and \(L,R,c\le1.01\). Along RT, \(L\le1\).
  The independent trial transport bounds are dual norm errors multiplied
  by \(2^{14}\). The four unscaled numbers are
  \(3.907\cdot10^{-22},2.788\cdot10^{-21},6.564\cdot10^{-21},
    9.981\cdot10^{-20}\) on \(L,M,L_y,M_y\) in that order.
* For the small returns assume the two comparison errors \(e t^2 A_h\)
  and \(5\cdot10^{-8}t^2\) in \((\log L,M)\), the amplitude condition
  \((38e+5\cdot10^{-8})|t|<4\cdot10^{-13}\), and
  \(\lVert A_h\rVert_\infty\le38\). These are used to locate the
  crossing and transfer the result to the actual wave.

First bound the background derivatives, then the base bracket using
only base transport errors. Next use these limits to convert the trial
variation into the true linear column. The code evaluates both columns
in the same pass, but neither the base column nor its time derivatives
use the variation columns. The scalar checks are mandatory before
issuing the certificate. The evolution tube and the existence of the
growing vector are outside this computation.

## 1. Ray arithmetic and differentiability estimates

Use \(H_pF=\int_0^1 u^p F(uy)\,du\), \(Z=\log L,\ c=L(0)\),
\(K=H_0 L,\ R=yK,\ E=K(1),\ X=R/E,\ S=\tau-\log E\). The constraints are
\[
 U=M/L^2,\quad N=H_1(KM/L)/K^2,\quad
 g=\exp(2y^2H_1(KLN^2)),\qquad
 j=2H_2(K^2 LgN^2)/K^3,\quad d=Rj,\quad F=2RgN^3-3Nd.
\]
Write \(\mathcal D=\partial_\tau+(y-1)\partial_y\). Then
\(\mathcal D Z=-cd,\ (\mathcal D+1)M=cL^2F\). The spatial derivatives
used throughout are regular at zero,
\[
 d_y=2L(gN^2-j),\qquad
 F_y=L(U-2N)(6gN^2-3j)+NL(2gN^2+4R^2gN^4-6(gN^2-j)).
\]
These follow from \(R_y=L,\ RN_y=L(U-2N),\ g_y=2RLgN^2\).
In particular the quartic term contains precisely one factor of \(g\).

For bounds on the value, Fréchet derivative and half the second
derivative, [the scalar verifier](bounds.py) multiplies nonnegative
triples by truncated convolution. In log variables the relative triples
of \(L,R,c\) are bounded by \((1,1,1/2)\), and that of \(R^{-k}\)
by \((1,k,k(k+2)/2)\) from the chain rule. The latter is used only
inside the weighted integrals, with the axis covered by continuity.
The triple for \(U\) is bounded by
\((30,.21^{-2},0)(1,2,2)\). In the expressions for \(N,\log g,j\)
the positive integration measures have densities
\(RL/R(y)^2,\ 2RL,\ 2R^2 L/R(y)^3\), with masses
\(1/2,R(y)^2,2/3\). This follows by using \(dR=L\,dy\).
Include relative triples for each kernel factor. The logarithm of \(g\)
having derivative bounds \(a,b\), use \(7(1,a,b+a^2/2)\) for \(g\).
In products one may tighten the constant terms using the tube bounds.
This proves a source Hessian below \(6.04\cdot10^{11}<10^{16}\)
and first differential of \(cd_y\) below \(5\cdot10^8\).

At the base crossing \(S=T\). On the remaining part up to .516,
\(S_\tau=c\bar g(1)/E\le7/.21\). Thus \(S<1.845\) and \(E>1/8\).
Along the base \(E/L^2\le .21^{-2}<23\). In physical coordinates
\[
 n_X\le445/3\quad\text{in absolute value},\qquad
 |n_{XX}|\le18000/4,\qquad G_X=2Xn^2G,\quad b_{XX}=2n^2G-2b_X/X .
\]
The first two inequalities follow from \(n=H_1 f\).
Since \(b_X/X=2H_2(n^2G)\), with \(B_i\) bounding the \(i\)-th
derivative of \(b\), one can take \(B_2=2(3.84)^2(1.65)+2(5.19)\).
Orders three and four cost at most \(3\|(n^2G)'\|\) and
\(2.8\|(n^2G)''\|\) respectively. Integrate
\(\mathcal D Z=-S_\tau b_X\) along affine backward labels with slopes
at most one. Bounds for \(X_y,Z_y,\ldots\) then obey
\[
 x_1=8,\quad z_1=2B_2x_1,\quad x_2=x_1z_1,\quad
 z_2=2(B_3x_1^2+B_2x_2),\quad x_3=x_1(z_1^2+z_2),
 \quad z_3=2(B_4x_1^3+3B_3x_1x_2+B_2x_3).
\]
This gives \(z_1<1200\). Differentiate \(L=e^Z,\ M=L^2 f(X)/E\)
at fixed time to get third derivatives below \(10^{16}\).

For a unit physical wave variation, the lapse normalization gives
\(|\delta n|\le1/2,\ |\delta G|\le3.84G,\ |\delta b|\le3.84\)
by bounding the oscillation of the primitive of \(4Xn\delta n\).
Put \(s=b_X/X\). Differentiating its integral yields
\(|\delta s|\le24.1536\). Use both the axis regularization and
\(Xb_X=G-b\) to obtain
\[
 |\delta b_X|\le\min(24.1536 X,(1.65\cdot3.84+3.84)/X)<16 .
\]
This tightening matters in the slope source. In the
[physical slope equation](../../retention-independent/algebra.md)
differentiate
\[
 R_X=(6n^2G-3s)(f-2n)+2n^3G+4X^2n^5G-3b_{XX}n .
\]
The terms apart from the diagonal are bounded by
\(3.84(18000)+3(16)(445)+2B_2+2(13)|\delta b_{XX}|+|\delta R_X|
<150000\). Direct differentiation of the physical wave equation gives
\(|f_{sX}|<10^5\).

The full homogeneous slope gain is bounded by \(e^T(.817)^3<3.1\),
and each partial gain up to \(T\) by \(e^{2.8T}<130\).
For \(V-W_1\), the ray variation costs
\(r=38(105)(1.85\cdot10^{-17})<7.4\cdot10^{-14}\).
An error \(r\) of log density displaces physical radius by at most
\(2X(1-X)r\) and clock by at most \(r\), by differentiation of the
normalized integrals. The physical variation \(u\) therefore costs
at most \((23+39+134+168)r<3.3\cdot10^{-11}\).
Subtract the two signed profile equations, bound their derivative
residual and use the just-proved slope estimate. This gives
\[
 \|(V-W_1)'\|\le
 \frac{2.35\cdot10^{-13}+30(5.5\cdot10^{-14})
       +130(1.723)(150000)(3.3\cdot10^{-11})}{100.15-3.1}
 <.000012 .
\]
Over \(S\le1.845\), variation of constants gives
\(\|u_X\|\le e^{2.8(1.845)}(.000012+150000\|u\|/2.8)<.004\).
The scalar exponential bounds use \(x/8\in[0,1]\), a positive
Taylor sum through 40, one extra copy of the degree-40 term to
dominate the geometric tail, and the eighth power.

## 2. The five terminal proposals

The two raw fields on slab 128 have denominator \(2^{164}\) and
24 time powers in \(500\tau-257\). Solve for the coefficients in
amplitude \(t\) at the five nodes \(k2^{-27}\). For every output row
\(h=0,\ldots,4\) the integer stencil is checked on all five input
monomials, including the amplitude rescaling. Spatial differentiation
is exact before bounds are taken. The terminal model is
\(B+tA+t^2H\) in \(L,M\), where \(B\) is the true base and \(A\)
its variation in the actual growing direction. \(H\) is the interpolated
quadratic column widened by the coefficient masses of the cubic and
quartic columns times \(|t|\) and \(|t|^2\).

To cover the whole time bracket, evaluate each time series at a dyadic
center, paying the time radius times \(\sum_j j\|p_j\|_1\) since
the normalized time lies inside \([-1,1]\). Pay the dual transport
allowances divided by \(2^{14}\) on \(B,B_y\). For the second derivative
of the base take a one-sided difference of the first derivative in
an available direction with step \(h=10^{-19}\). With first derivative
error \(e_1\), Taylor's theorem adds
\[
 2e_1/h+h(10^{16}+\|p'''\|_1)/2 .
\]
For \(A,A_y\), use the unscaled trial errors and widen both values by
\(7.4\cdot10^{-14}\). The slope widenings of .00006 and .012 follow
from the independent base caps
\(L<.57,\ |M|<2.1,\ |L_y|<1.2,\ |M_y|<26,\ E>.29\).
Indeed \(\zeta=\delta Z\) satisfies
\((\mathcal D+1)\zeta_y=-\delta(cd_y)\), whence
\(\|\zeta_y\|\le5\cdot10^8 r\) by the triple bound.
Differentiate \(\delta L=L\zeta\) and
\[
 \delta M=M(2\zeta-\delta\log E)+
 L^2(u+f_s\delta S+f_X\delta X)/E,\qquad
 \delta X_y=X_y(\zeta-\delta\log E)
\]
using §1, with \(\delta S_y=0\). This gives the two stated slope
widenings without differentiating a value error.

## 3. Integer spatial sweep

[The kernel](bracket.cpp) uses \(N=2^{20}\) equal cells in \(y\).
For the two target polynomials, recover \(W_1,Q_2\) by applying
\(2+y\partial_y\) to the defining coefficients and use \(W_1'\) for
the first target. For these and the twelve terminal columns, use
coefficients rounded to \(2^{-50}\). Charge one half unit per entry.
At each node \(i/N\) evaluate the Chebyshev basis by the forward
recurrence in \(z=2i/N-1\), rounding down on a \(2^{-58}\) grid.
The first two values are exact. A unit residual at step \(k\) contributes
at most \(j-k+1\) units at step \(j\) since \(|U_m(z)|\le m+1\)
for the second-kind polynomial. The basis error bound is therefore
\(j(j-1)2^{-59}\) at order \(j\). Pay its dot product with the absolute
quantized coefficients. The hull of adjacent node values is widened
by \(\|p''\|_1/(8N^2)\) for linear interpolation of the quantized
polynomial. All bounds apply on **closed** cells.

Each physical interval stores signed endpoints in units \(2^{-44}\).
Products use all four corners. Quotients require a positive denominator
and take the minimizing and maximizing endpoints according to numerator
sign. All divisions use directed integer floors and ceilings.
The signed 128-bit accumulators have ample range. The coefficient sum
is checked below \(2^{62}\) in integer units and basis entries below
or equal to \(2^{59}\) in magnitude. Physical endpoints have magnitude
below \(2^{62}\), and the prefix weights below or equal to \(2^{60}\).
Signed products fit 128 bits, and the convex weights in a prefix sum
have total at most \(2^{60}\). Undefined behavior is trapped during
the run. For the nonlinear exponential use Horner terms through order 32
on \([-3,3]\), paying one lattice unit for
\(27\cdot3^{33}/33!<2^{-44}\).

For \(H_p h\) on cell \(i\), average the previous endpoint and
\(h([i/N,(i+1)/N])/(p+1)\) with weights
\((i/(i+1))^{p+1}\) and its complement. This gives the next endpoint
by splitting the integral. The hull with the preceding endpoint covers
every intermediate value since the first weight varies monotonically.
At zero use only the new cell range divided by \(p+1\).
Apply this rule to all constraints and their variations.

The base time equation is
\[
 L_\tau=(1-y)L_y-cLd,\qquad M_\tau=(1-y)M_y-M+cL^2 F.
\]
The kernel differentiates its right side in space using §1, and sweeps
the linearization twice, once on \(A\) and once on \(B_\tau\). The
variation of \(c\) is taken at the axis, the latter time derivative
using an enclosure from the whole first cell. This yields
\(A_\tau,B_{\tau\tau}\) throughout the time bracket. Each dual product
uses the product rule. For \(q=a/b\) the variation is
\((\delta a-q\delta b)/b\). Convert the density derivatives to log
variables by the exact chain rule. In particular the mixed derivative
is \(A_{L,\tau}/L-A_LL_\tau/L^2\). The same six columns
\(B,A,H,B_\tau,A_\tau,B_{\tau\tau}\) are averaged to form \(K,E\).

## 4. Crossing and remainder

The clock error at a true crossing differs from that of the corrected
proposal by at most \(4\cdot10^{-13}|t|\), because the density comparison
in log variables has that bound and averaging preserves multiplicative
bounds. Hence the mean value theorem gives
\[
 \lambda=\frac{\tau_{\rm hit}-\tau_*}{t}
 \in \frac{(A_E+tH_E)/(B_E+[0,t](A_E+tH_E))\ \pm4\cdot10^{-13}}
           {1-B_{E,\tau}/B_E}.
\]
The same inequality places the crossing strictly inside the bracket.
At a bracket endpoint, the base clock change has magnitude at least
the lower speed times \(10^{-13}\), exceeding the largest proposal and
comparison perturbation by \(|\lambda|<1\) and the amplitude cap.
The signed interval for \(t\) contains each segment from zero to an
allowed amplitude. No division by an interval containing zero occurs.

For \(L,M,K,E\), write \(U(t)=U_0+tU_1+t^2U_2\) with
\(U_0=B_*,\ U_1=A_*+\lambda B_{\tau,*}\),
\(U_2=H+\lambda A_\tau+\lambda^2 B_{\tau\tau}/2\).
The last two derivatives use every intermediate time. Set
\(\Delta U=U_1+tU_2\). The quadratic term of a product is exactly
\(U_0V_2+U_2V_0+\Delta U\Delta V\). For \(q=U/V\), use
\[
 q_0=U_0/V_0,\quad q_1=(U_1-q_0V_1)/V_0,\quad
 q_2=(U_2-q_0V_2-q_1\Delta V)/(V_0+t\Delta V).
\]
Thus \(X=yK/E,\ w=EM/L^2\) keep the entire displaced denominator.

At the base crossing \(w=-f(X)\), so
\(f'=-E^2(M_y-2ML_y/L)/L^3\), with another \(E\partial_y/L\)
giving \(f''\). Freeze \(f_0=(w_\tau+f' X_\tau)/S_\tau\).
The value and first derivatives cancel in
\(w+f(X)+\mu tV(X)+\mu^2t^2Q_2(X)-f_0(S-T)\)
by reflection, that choice of \(f_0\), and the growing vector equation.
The signed remainder divided by \(t^2\) is enclosed by
\[
 w_2+f'X_2+\tfrac12 f''(\widetilde X)(\Delta X)^2+
 \mu V'(\widetilde X)\Delta X+\mu^2Q_2(X(t))
 +f_0\big(E_2/E-\tfrac12(\Delta E/\widetilde E)^2\big).
\]
Enlarge \(f''\) by \(1210000|t\Delta X|\). Use every incident closed
profile cell for both target terms, adding .000012 on \(V'\).
All candidate images are physical radii since the corrected density
remains positive by the base, linear and higher caps. One extra grid
unit on either side covers the displacement from the corrected proposal
to the actual radius, since \(4\cdot10^{-13}|t|<10^{-25}\) in log density.
Minimize the polygonal weight over the clipped enlarged image by
including both endpoints and every contained knot. Divide by this
positive minimum before taking the maximum over the domain.

## 5. Extension and transient

At displacement \(r=10^{-9}\) in both channels, put
\(d_w=13(e^{3r}-1)+23e^{3r}r\) and
\(d_p=18000r+101|t|30+101^2t^2\,6\).
The normalized integration measure changes by factors between
\(e^{\pm 2r}\). The signed coefficients on the two pieces of the
primitive are \(w+f_0+(1-X)P'\) and \(w+f_0-XP'\).
Each has base magnitude at most \(C=13+168+445\) and changes by at
most \(d_w+d_p+445r\). Including the two local terms, the row norm
increment is bounded by
\[
 h=23(e^{3r}-1)+2d_w+C(e^{2r}-1)+(d_w+d_p+445r)e^{2r}.
\]
The crude unweighted row is below \(23+26+C+h<700\).
On component bounds 38 the extended row costs at most
\((1410+41\cdot38h)/(1-68\cdot41r)<1412\) using the weight
Lipschitz bound. The pure paths remain in this neighborhood by
the amplitude, bracket and terminal bounds. The analogous displaced
weight alone costs less than 1500 at the base.

Finally, for the transient take
\(\|z_i\|_w\le4(.0288)^i\) from the spectral estimate. Thus its
ray variation \(D_i\) costs at most \(152(.0288)^i\) and its physical
variation at most \(10^5(.0288)^i\). The derivative of the section
direction \(W_1-\alpha f_s-\beta(f+Xf_X)\) is bounded by §1 and the
two gauge caps. Dividing by \(\eta\) and subtracting \(V\) gives initial
slope below \(10^7\). The slope inequality with diagonal gain 3.1,
forcing \(130(1.723)(150000)10^5(.0288)^i\), and \(\mu>100.15\)
gives \(\|z_i'\|<10^{14}(.04)^i\).
For \(\delta M_y\), differentiate the transport equation to obtain
\[
 (\mathcal D+2)\delta M_y
  =\delta(cL^2 F_y)+2Z_y\delta(cL^2 F)+2cL^2F\zeta_y .
\]
Integrate for less than one unit of ray time, discarding damping,
and use the triples of §1 and \(|Z_y|<1200\).
Returning to the two original transport equations gives
\(\|\partial_\tau D_i\|<10^{18}(.04)^i\).
The exact rational comparisons in the certificate are conditional on
the stated inputs. No interior flow estimate follows from the terminal
packets alone.
