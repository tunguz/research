# Stage 2A proof supplement · the optical chart at the rising half-return

[Results and reproduction](README.md) · [Polynomial calculus](calculus.py) · [Assembly](assembly.py) · [Exact enclosure data](chart.json)

## Statement and premises

Let \(m=100.15346556405219474910905\) be exact and set
\[
 \|f\|_H^2=|f(0)|^2+\int_0^1 |f'(x)|^2\,dx .
\]
Use the positive physical half-duration \(T\), the optical variable \(x\)
increasing from cone to axis and the signed reversal convention of
[the manuscript](../../paper/four_stage_review/spectrum.tex).
Assume the real RT solution with the Stage 1 parities, gauge and weighted
joint correction at most \(2^{-277}\), the regular optical identities,
smooth first variation along this trial, and the half-echo symmetry.
The [ray calculation](rays/README.md) obtains \(T,\nu,\phi,\rho\) and
the two actual pulled fields with **three derivatives** from the RT table.
The [packet calculation](packets/README.md) obtains the prescribed direction
and proposals exactly. These two calculations are part of this supplement.

Let \(D=J^2W_1(Y)\) as below. Write \(r_p\) for the negative signed
residual evaluated with the **proposed** terminal variations and the
true optical coefficients. Then
\[
 \begin{split}
  6.092284682267244\cdot10^{-16}
    &<\|r_p\|_H<6.092284682267245\cdot10^{-16},\\
 \|D\|_H&<1+2.837\cdot10^{-20},\qquad
 |\ell D-1|<7.978\cdot10^{-30}.
 \end{split}
\]
The lower endpoint concerns the proposal only. If the four terminal
supremum errors in §6 hold for the same evolution, then
\(\|(A-m)D\|_H<6.101761\cdot10^{-16}\).
Only the last implication uses these terminal assumptions.
All bounds hold on the closed spatial interval, including both ends.

## 1. Function enclosures and multiplication

Write \(C_j(x)=T_j(2x-1)\), \(S=2^{320}\), \(N=1024\).
A model represents a function \(f\) by a single fixed polynomial
\(p=\sum a_j C_j/S\) of degree at most \(N\), together with
\[
 \|f^{(k)}-p^{(k)}\|_\infty\le e_k/S,\quad 0\le k\le h\le3.
\]
The constant coefficient is unhalved. Scalar models are constants in
the spatial variable, even when their scalar value is uncertain.
The polynomial derivative coefficient at index \(j\) is
\((4-2\mathbf1_{j=0})\sum_{i>j,\ i-j\ {\rm odd}}i a_i\)
by the sine formula for \(T_i'\). Thus differentiation shifts the list
of certified errors by one and consumes a derivative. The code refuses
an empty list. No regularity is inferred from a value enclosure.

The sum of absolute coefficients bounds sup norm. Write \(P_j,Q_j\)
for these bounds on the two polynomial derivatives, in physical units,
and \(E_j,F_j\) for their errors. In order \(k\) the product error before
truncation is bounded by
\[
 \sum_{j=0}^k {k\choose j}
       \big[(P_j+E_j)F_{k-j}+E_j Q_{k-j}\big].
\]
This is Leibniz applied to \(f(g-q)+(f-p)q\). A signed integer multiplies
all radii by its absolute value. Rounding \(d+1\) coefficients to the
grid costs at most \((d+1)(2d^2)^k/S\), using the shifted Markov inequality
iteratively with \(0^0=1\). Discarded coefficients cost their full mass
times the same derivative factor for the pre-cut degree. Addition uses
exact centers and adds radii. Evaluating at an endpoint takes the signed
sum of the coefficients and retains the value radius.

**Exact product check.** For a list \(a\) of degree \(d\), form the
ordinary integer polynomial
\[
 P_a(z)=z^d\left(2a_0+\sum_{j>0}a_j(z^j+z^{-j})\right).
\]
A proposed convolution \(c\) lists the middle coefficient of \(P_aP_b\)
followed by its successive positive-offset coefficients. Divide these
entries by \(4S,2S,\ldots,2S\) respectively to obtain grid units for the
product center. Short inputs use the cosine product formula. For dense
inputs the proposal packs the signed coefficients into decimal digits,
multiplies two integers with decimal rounding trapped and decodes balanced
digits. In both cases the following separate check is decisive.

Set \(H=4\sum|a_i|\sum|b_j|\). Verify the output length and
\(2\sum |c_j|-|c_0|\le H\). Read the proposed symmetric output as a
polynomial \(R\) with middle coefficient \(c_0\) used **once**. At a
power-of-256 radix \(B>2H\), also large enough for both signed inputs,
check \(P_a(B)P_b(B)=R(B)\) using Python integers. To pack signed digits,
add \(B/2\) to each word and subtract the integer made of just those
offsets. Every coefficient of \(P_aP_b-R\) has modulus at most \(2H<B\).
Reducing the identity modulo \(B\) forces the constant term to vanish.
Division by \(B\) and induction give every coefficient. This check is
deterministic and covers every convolution, including the full squares in
the norm. Correctness of the decimal proposal is unnecessary for acceptance.

## 2. Nonlocal operations and nonlinear functions

* For \(u=\int_0^x f\) or \(u=\int_x^1 f\), write \(\epsilon=1,-1\),
  respectively. The proposed polynomial \(q\) is anchored **exactly**
  to zero at the chosen end by its constant coefficient. Its other
  coefficients come from \(\epsilon(a_{j-1}-a_{j+1})/(4j)\), doubling
  \(a_0\) before this formula. Bound \(q'-\epsilon f\) as a model. Its
  full sup bound, including the center, controls \(q-u\) by integration
  over length at most one.
  Its successive caps bound all positive-order errors, including the
  possible degree-\(N+1\) loss of a primitive.
* Set \(H_p f=\int_0^1 t^p f(1-t+tx)\,dt\). The operator
  \(L_p=(p+1)+(x-1)\partial_x\) satisfies \(H_p L_p q=q\) by integrating
  \(\partial_t(t^{p+1}q(1-t+tx))\). For \(q=\sum q_j C_j/S\), the
  coefficient of \(L_p q\) in grid units is
  \[
  (p+1+j)q_j+(2-\mathbf1_{j=0})(-1)^j\sum_{i>j}(-1)^i i q_i .
  \]
  This follows by reflecting the shifted derivative formula. Solve
  downwards with rounding, retaining every signed row residual. Since
  \((H_p f)^{(k)}=H_{p+k}f^{(k)}\), divide the derivative bound for
  \(f-L_pq\) by \(p+k+1\), rounding up.
* To invert \(u\), obtain a polynomial \(q\) by Newton iteration with
  discarded proposal errors. **Recheck** \(r=1-uq\) against the entire
  input and require \(R=\|r\|_\infty^{\rm up}<1\). The input has no zero.
  Positivity follows from continuity and a strictly positive value at zero.
  With \(M=\|q\|_\infty^{\rm up}/(1-R)\) one has \(|1/u|\le M\).
  For \(v=1/u-q\), the identity \(uv=r\) gives recursively
  \[
  \|v^{(k)}\|_\infty\le M\left(\|r^{(k)}\|_\infty+
       \sum_{j=1}^k {k\choose j}\|u^{(j)}\|_\infty
                                     \|v^{(k-j)}\|_\infty\right).
  \]
* For \(e^u\) the two function inputs are anchored primitives. Thus
  \(u(a)=0\) **by definition** at the specified end \(a\). Merely testing
  that an enclosure contains zero would be insufficient. Scaling,
  Taylor approximation and repeated squaring propose \(q\). For
  \(r=q'-u'q,\ v=e^u-q\) we have \(v'=u'v-r\). Variation of constants,
  in either direction from the anchor, gives
  \[
   \|v\|_\infty\le 3^{\lceil 2(\sum_{j>0}|a_j|+e_0)/S\rceil}
              \big(|1-q(a)|+\|r\|_\infty\big)
  \]
  since the exponent bounds the oscillation of \(u\) and \(e<3\).
  Differentiating \(u'v-r\) supplies the remaining error orders.
* The scalar exponential at \(T\) uses endpoint monotonicity. Divide by
  16 to obtain \(0\le z\le1/2\). Add twice the degree-104 term to
  the degree-104 partial sum for an upper endpoint, then raise both
  endpoints to the sixteenth power exactly. For \(-\log a\), set
  \(z=(1-a)/(1+a)\). Horner evaluation of
  \(2\sum_{j=0}^{119}z^{2j+1}/(2j+1)\) with directed integer rounding
  has additional tail between zero and
  \(2z^{241}/(241(1-z^2))\). Both scalar tails follow from geometric
  series. Square roots use integer square roots and outward rounding.

## 3. Composition on the true interval

For \(F(y(x))\) first prove \(0\le y\le1\) for the true argument.
Put \(z=2y-1\). Starting with \(p_0=1\), propose \(p_1\) as the center
of \(z\), then \(p_j\) as the center of \(2zp_{j-1}-p_{j-2}\).
Each step uses the fixed preceding polynomials and the full argument
model. Keep the resulting error caps \(r_j,r'_j\) on this single step,
including multiplication, truncation and uncertainty in \(z\).
Let \(d_j=T_j(z)-p_j\). For signed residuals \(\epsilon_j\),
\[
 d_0=0,\quad d_1=\epsilon_1,\quad
 d_j=2z d_{j-1}-d_{j-2}+\epsilon_j,\qquad
 |\epsilon_j|\le r_j,\quad |\epsilon'_j|\le r'_j .
\]
The impulse response is \(U_{j-i}(z)\) for a forcing at \(i\), where
the second-kind Chebyshev polynomial satisfies
\(|U_l(z)|\le l+1\) on the closed interval by the sine formula.
Hence \(B_j=\sum_{i=1}^j(j-i+1)r_i\) bounds \(|d_j|\).
The differentiated recurrence has additional forcing
\(2z'd_{j-1}\) starting at \(j=2\), so the same sum with
\(r'_i+2\|z'\|_\infty B_{i-1}\) bounds \(|d'_j|\).
The implementation uses two cumulative sums for each recurrence.
No assumption about the range of the polynomial midpoint is needed.

Sum with the signed outer coefficients for the center, their absolute
values for both errors, and charge the final rounding. Add the outer
function's own remainder once, with its first derivative remainder
multiplied by \(\|y'\|_\infty\). This argument covers both nonlinear
changes of radius and the affine contraction.

## 4. Optical map, initial face and physical return

Write \(q_i=\omega_i(\phi-\log(1+x)/\nu,(x-1)/(x+1))\).
The optical identities give
\[
 h=q_2/[\nu(1+x)],\quad s=\exp(-\textstyle\int_0^x h),\quad
 Y=(1-x)s,\quad J=-Y'=s+Yh,\quad
 n=-q_4/[\sqrt2\,\nu(1+x)J].
\]
The reciprocal check gives \(J>0.38\) on the whole interval.
The exact endpoints \(Y(0)=1,\ Y(1)=0\) prove \(Y([0,1])=[0,1]\).
Define
\[
 w=2n-Yn'/J,\quad w_Y=-w'/J,\quad
 g=\exp(\textstyle\int_x^1 2Yn^2J),\quad
 b_0=H_0(gJ)/s,\quad g_c=b_0(0),\quad b=b_0/g_c,\quad G=g/g_c .
\]
In physical radius \(b_0=Y^{-1}\int_x^1 gJ\). Differentiate
\(gY-\int_x^1 gJ\) to get \(g'Y=-2Y^2n^2Jg\). Integrating to the
axis and dividing by \(Y^2g_c\) gives the regular identity
\[
 b_Y=(1-x)H_2(2s^2 n^2 GJ)/s^2.
\]
The model for \(n\) has three derivatives, leaving two for \(w\) and
one for \(w_Y\). This is sufficient through the last norm.

The prescribed direction is \(W_1=2N_1+yN_1'\).
At launch the exact targets are \(L=1,M=w,V=0,U=W_1\) in physical
amplitude units. For the base scalar compare the first packet's
\(M(Y)\) and \(M_y(Y)\) directly to \(w,w_Y\).
Surjectivity transfers both supremum bounds to the entire launch face.
The other comparisons use physical radius directly. Set \(D=J^2 W_1(Y)\).
In particular \(D'=2JJ'W_1(Y)-J^3 W_1'(Y)\).

Let \(\rho=e^{-2\pi\nu}\), \(Z=Y(\rho x)\), \(k=J(\rho x)\) and
\[
 a=1-Z(1),\qquad \tau=-\log a,\quad E=e^{-T}/a,\quad
 \eta=(Z-Z(1))/a,\quad \lambda=\rho e^T .
\]
The contraction and monotonicity give \(0<a<1\),
\(\eta(0)=1,\ \eta(1)=0,\ \eta'=-\rho k/a<0\). The computed
\(|500\tau-257|<.430\) places the entire event in slab 128. Evaluate
all 24 time powers there in Horner order before composing in radius.
Let \(I(\eta)=\int_0^\eta V,\ I_e=I(1)\). Take the primitive in label
space **before** composition.

For clarity, \(s_*\) now denotes the physical clock. Varying
\(E=\int_0^1 L,\ s_*=-\log(aE),\ X=E^{-1}\int_0^\eta L\) at fixed
ray coordinates gives
\[
 \delta s_*=-I_e/E,\quad\delta X=(I-XI_e)/E,\quad
 \delta(EM/L^2)= EU/L^2+w_* I_e/E-2w_*V/L.
\]
Subtract \((w_*)_{s_*}\delta s_*+(w_*)_X\delta X\) for the fixed
physical section. At the half-return \(X=Y,\ w_*=-w\),
\(L=e^{-T}J/(\rho k)\) by differentiating \(X\) in the label, and
the wave equation gives
\[
 (w_*)_{s_*}=-C+Yw_Y+w,\qquad C=bw_Y+b_Y(2w-3n)+2Yn^3G .
\]
The terms proportional to \(w I_e\) and \(Yw_Y I_e\) cancel.
Multiplication by \(J^2\), with the sign reversal defining \(A\), gives
\[
 -(A-m)D=\alpha U+\beta V+\sigma I+\chi I_e+mD,\quad
 (\alpha,\beta,\sigma,\chi)=(E\lambda^2 k^2,2\lambda Jkw,J^2w_Y/E,-J^2C/E).
\]
The code differentiates the assembled models. It also checks the endpoint
identities and coefficient consistency for \(Y'=-J,\ \eta'=-\rho k/a\)
and \(I_x=V\eta'\). For an identically zero function with uniform model
error \(e\), all center coefficients have modulus at most \(2e\) by
cosine orthogonality. This necessary condition is a diagnostic only.

## 5. Norm and normalized anchor

For \(B(f,g)^2=|f(0)|^2+\int_0^1 g^2\), enclose the anchor using
\(\max(0,|p(0)|-E_0)\) and \(|p(0)|+E_0\).
Square the polynomial center of \(g\) at full degree, without rounding
or truncation. Shifted cosine moments are zero for odd \(j\) and
\(1/(1-j^2)\) for even \(j\), by substituting \(2x-1=\cos\theta\).
In the square convolution the middle coefficient is even. Halving it
allows every moment to be summed in units \(1/(2S^2)\), flooring and
ceiling each signed division separately. Enclose the square root and
pay the sup error of \(g\) once by the triangle and reverse triangle
inequalities. Use \(g=f'\) for \(\|f\|_H\).

For the defining [anchor integers](anchor.json) let
\(s_d^2=\sum_{i=0}^{80}d_i^2\). Then
\[
 \ell D=(d_0/s_d)D(0)+\int_0^1 D'(x)
      \sum_{j=0}^{79}\frac{d_{j+1}\sqrt{2j+1}}{s_d}P_j(2x-1)\,dx .
\]
Factoring the Legendre generating function into
\((1-te^{i\theta})^{-1/2}(1-te^{-i\theta})^{-1/2}\)
and taking the coefficient of \(t^j\) gives
\[
 P_j(\cos\theta)=4^{-j}\sum_{i=0}^j {2i\choose i}
          {2j-2i\choose j-i}\cos((2i-j)\theta).
\]
This polynomial fits the grid exactly. Bound the positive normalization
factors by integer square roots, keeping the sign of each \(d_i\).
The product with \(D'\) uses §1, including the entire cut tail.
Its integrated remainder costs at most its uniform value bound.

## 6. Terminal transfer and the two sums

The four assumed sup errors on slab 128, in order
\(V,U,V_\eta,U_\eta\), are at most
\[
 (3.907\cdot10^{-22},\ 2.788\cdot10^{-21},\
   6.564\cdot10^{-21},\ 9.981\cdot10^{-20}).
\]
These are already unscaled. Let \(e\) denote the value error in \(V\).
The local part of its cost is \(B(\beta,\beta'+\sigma\eta')\)
because differentiating the primitive gives \(e(\eta)\eta'\).
The ordinary estimate adds \(B(\sigma,\sigma')+B(\chi,\chi')\).
A sharper estimate uses that the two integrals agree at the anchor.
Their remaining derivative terms are
\[
 (\sigma'+\chi')\int_0^\eta e(t)\,dt+\chi'\int_\eta^1 e(t)\,dt .
\]
By Cauchy–Schwarz in the label over the unit interval, the additional
gain is at most
\[
 \left(|(\sigma+\chi)(0)|^2+
 \int_0^1\{\eta(\sigma'+\chi')^2+(1-\eta)(\chi')^2\}\,dx\right)^{1/2}.
\]
The full integrand is formed as a function enclosure, integrated with
the signed moments, and charged its value remainder. This argument
does not require the two primitive errors to have independent signs.
The other three gains are \(B(\alpha,\alpha')\),
\(\|\beta\eta'\|_2,\ \|\alpha\eta'\|_2\).

Add each of the four error bounds times its own gain to the nominal
upper endpoint. [The fresh verifier](verify.py) uses only the displayed
hypotheses here. The [separate join](compare.py) checks the raw packet
identities, every predecessor, launch allowances for \(M,U\), initial
density jumps for \(L,V\), mesh, units, row order and all four printed
costs against the published comparison. It uses the unrounded terminal
row for a second pair of exact sums. A recorded positive slack on each
slab is only a consistency check. This supplement does not derive the
[interior residuals](../trial-independent/defects.md) or
[transport comparison](../trial-independent/transport.md) again.
