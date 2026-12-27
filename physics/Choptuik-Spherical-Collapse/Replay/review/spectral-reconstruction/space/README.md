# A direct enclosure of every low-input optical column

[Calculus](calculus.py) · [Source and transforms](optical.py) · [Driver](build.py) ·
[Certificate](certificate.json) · [Knot bounds](knots.jsonl) · [Tests](test_space.py)

## Statement

For the true rising-turn origin and each of the 1,024 knots of the
[ray reconstruction](../rays/README.md), let \(A_i\) denote the computed
\(257\times81\) real matrix, extended by zero in all further output rows.
In the anchored norm \(\|f\|_H^2=|f(0)|^2+\|f'\|_2^2\) we obtain
\[
 \max_i\|N_iP-A_iP\|_{\mathrm{HS}}<3.038151\cdot10^{-15}.
\]
Here \(P\) projects onto polynomials of degree at most 80 and \(Q=1-P\).
The Hilbert–Schmidt bound dominates the operator error, also after
complexification. The following bounds refer to the **true** operator.
Indices in both columns of the table start at zero.

| Input degrees | Upper bound for the high output norm at every knot | Maximizing knot of bound |
|---|---:|---:|
| 0–48 | 3.948058e-7 | 530 |
| 49–64 | 1.316631e-4 | 555 |
| 65–80 | 1.371498e-2 | 115 |
| 0–16 | 1.143765e-10 | 631 |
| 17–32 | 1.406417e-9 | 569 |
| 33–48 | 3.948041e-7 | 530 |

The bounds are obtained directly from the new ray polynomials, which
include the Stage 1 correction, scale and phase uncertainty. We use
the [fixed-clock linearization](../../../output/verification/reduced/continuum_source.md).
Uniformity **between** these times is proved in the
[time supplement](../time/README.md).

## The radial operator

All averages in this calculation are about the axis \(x=1\). Write
\[
 H_p u(x)=\int_0^1 t^p u(1-t+tx)\,dt,\qquad
 h=\frac{q_2}{\nu(1+x)},\quad E=\exp\left(-\int_0^x h\right),
 \quad y=(1-x)E,\quad J=-y_x=E+yh .
\]
Use \(n=-q_4/[\sqrt2\nu(1+x)J]\),
\(w=2n-yn_x/J,\ w_y=-w_x/J\) and
\[
 g=\exp\int_x^1 2yn^2J,\quad G=g/\int_0^1 Jg,\quad L=JG,\quad
 t_0=2(1-x)/E^2,\quad D_0=LE^2n^2,\quad b_y=t_0 H_2D_0 .
\]
In particular the real calculation normalizes by integrating the
physical lapse directly. For each anchored basis input \(f\) form
\[
 a=H_1(Ef/J),\qquad l=\int_x^1(4ynJ/E^2)a,\qquad
 v=l-\int_0^1 L l,\qquad
 b=H_0(Lv),\qquad d=H_2(2Ln a+D_0v).
\]
Then
\[
 Nf=cJ^2\left[\frac{w_y}E b+(2w-3n)t_0d
       +\frac{6yn^2G-3b_y}{E^2}a+2yn^3Gv\right].
\]
To check the factors, use \(u=f/J^2\) at the background label.
The physical average \(A_p z=y^{-p-1}\int_0^y r^pz(r)\,dr\)
becomes \(E^{-p-1}H_p(E^pJz)\). Thus the variations of \(n,\log g,G\)
are respectively \(a/E^2,l,Gv\), that of \(A_0G\) is \(b/E\),
and that of its physical radial derivative is \(t_0d\).
The plus sign of the \(w_y\) term comes from varying the transport
velocity on the left of the physical equation. The clock uses the
positive endpoint \(c=\nu-\omega_2(\tau,1)\). All scalar denominators
and \(J,E\) are checked positive. The \(w_y\) term uses two derivatives
of \(n\), so the final \(C^1\) enclosure requires the third radial
derivative of the background.

## Integer enclosures

Let \(S=2^{224}\) and \(T_j^*(x)=T_j(2x-1)\). A model stores
\(\sum a_j T_j^*/S\) and absolute errors \(e_k/S\) for the derivatives
of orders \(k=0,\ldots,K\), \(K\le3\). **Every** reduction to degree
256, including the initial reduction from 768, charges all removed
coefficients. For the center and discarded terms use the majorant
\(\sum |a_j|(2j^2)^k\) in integer units by iterated Markov on \([0,1]\).
At order zero the weights are one. The same bounds apply at the
endpoints. Negative scalar multipliers scale radii by their absolute
values. Differentiation shifts the errors and uses the exact coefficients
\((4-2[ j=0 ])\sum_{\ell>j,\ \ell-j\ {\rm odd}}\ell a_\ell\).
Missing derivative orders fail closed.

For multiplication, a symmetric Laurent vector with middle term
\(2a_0\) and entries \(a_j\) at both \(\pm j\) represents twice the
integer polynomial. Multiply by exact convolution in FLINT, then round
the central entry divided by \(4S\) and positive frequencies divided by
\(2S\) to nearest. Missing high coefficients are exact zeros. Charge
one integer unit per computed coefficient with the largest derivative
weight, then charge the entire discarded rounded tail. If \(A_i,B_i\)
are center majorants and \(e_i,f_i\) radii in the input units, also add
\[
 \left\lceil S^{-1}\sum_{i=0}^k {k\choose i}
 \big((A_i+e_i)f_{k-i}+e_i B_{k-i}\big)\right\rceil .
\]
This includes simultaneous errors in both factors and works for arbitrary
signs.

For either oriented integral use the shifted Chebyshev antiderivative,
with nonconstant coefficient \(\pm(a_{j-1}-a_{j+1})/(4j)\) and \(a_0\)
doubled. Set the constant by exact endpoint cancellation. Differentiate
the proposed polynomial and subtract the signed input center **before**
degree reduction. For the derivative error add the input error and
the majorant of that defect. Integrating it over length at most one
gives the value error. Higher errors follow by differentiating the same
defect.

For \(H_p\) solve \( (p+1+(x-1)\partial_x)z=u\) in descending degrees.
The diagonal is \(p+1+j\) and entry \(j,\ell\), \(\ell>j\), is
\((2-[j=0])(-1)^{j+\ell}\ell\), by the Chebyshev derivative formula.
An alternating suffix sum gives this action. Keep the actual residual
in each row after nearest integer division. Integrating the derivative of
\(t^{p+1}z(1-t+tx)\) proves that \(H_p\) inverts the operator on
polynomials. Since \(\partial_x^k H_p=H_{p+k}\partial_x^k\), divide
the input error plus residual majorant at order \(k\) by \(p+k+1\)
and round up.

The only use of transformed function values is to propose a reciprocal
or exponential polynomial. Their DFTs need no accuracy hypothesis.

* For a reciprocal proposal \(z\), enclose \(r=1-uz\).
  Require \(\|r\|_\infty<1\) and positivity of \(u(0)\).
  Then \(u\) stays positive and its inverse costs at most
  \(\|z\|_\infty/(1-\|r\|_\infty)\). Solve the differentiated identity
  \(u(1/u-z)=r\) for successive error derivatives using this same bound.
* For an exponential proposal \(z\) use \(r=z'-u'z\). Both actual
  arguments vanish at known endpoints, at zero for \(E\) and one for
  \(g\). The initial discrepancy is therefore exactly \(|1-z|\) there.
  If \(m\) is the ceiling of twice the sum of absolute nonconstant
  coefficients plus twice the value error in real units, then
  \(e^{\operatorname{osc}u}\le3^m\). Variation of constants gives value
  error at most \(3^m(|1-z|_{\rm initial}+\|r\|_\infty)\).
  Differentiate \(\delta'=u'\delta-r\) for the remaining error bounds.

## An independent basis transform

Use \(1\) and the zero-anchored primitives of
\(\sqrt{2j+1}P_j(2x-1)\), \(0\le j<80\).
Factor the Legendre generating function at \(2x-1=\cos\theta\) as
\((1-te^{i\theta})^{-1/2}(1-te^{-i\theta})^{-1/2}\). At degree \(j\)
the symmetric Fourier weights are
\[
 w_{jh}=4^{-j}{2h\choose h}{2j-2h\choose j-h},
 \qquad 0\le h\le j ,
\]
at frequencies \(2h-j\). They are nonnegative and sum to one.
Combining equal absolute frequencies and using \(\lfloor S\sqrt{2j+1}\rfloor\)
costs one unit for the square root and at most \(j+1\) for the coefficient
floors. The integral calculation then supplies both errors of the input.

For outputs take the center value at zero and expand its derivative,
of degree at most 255. Let \(I_n=0\) for odd \(n\), \(1/(1-n^2)\) for
even \(n\), from direct integration of \(T_n^*\). The unnormalized
moment at \(j,k\) vanishes for \(k<j\) by orthogonality and otherwise is
\[
 m_{jk}=\sum_h w_{jh} I_{k-j+2h}.
\]
This follows by taking the real part after multiplication by
\(e^{ik\theta}\). The integer calculation uses
\(\operatorname{lcm}(1,\ldots,512)^2\) as common denominator for the
\(I_n\). Since \(|m_{jk}|\le1\), the normalized moment rounded with
\(\lfloor U\sqrt{2j+1}\rfloor\), \(U=2^{144}\), and a final floor
has error at most \(2/U\). The check suite also compares every moment
against a separate exact three-term recurrence.

For derivative center \(v/S\), matrix multiplication in integers gives
a projected column in units \(1/(US)\). The norm error in those units is
at most
\[
 U\left\lceil\sqrt{e_0^2+e_1^2}\right\rceil+32\|v\|_1 .
\]
Here \(32=2\sqrt{256}\). The first term controls the whole error in
\(H\), including all modes beyond the finite transform, by Parseval.
For the stored arrays decode each proposed binary64 number as an
integer ratio, require its denominator to divide \(US\) and add the
upward Euclidean distance of the entire column to the integer result.
Combine columns in quadrature. The respective peak packet contributions
from the radial calculus, transform and storage are below
\(7.410\cdot10^{-31},2.621\cdot10^{-40},3.038151\cdot10^{-15}\).
The storage cost dominates at the worst knot 777.

For a band of width \(r\), take the derivative rows 80–255 **before**
binary64 conversion, floor in units \(1/U\), and arrange input vectors
as rows of an integer matrix \(C\). Charge \(\lceil\sqrt{176r}\rceil/U\)
for this floor. Exact products and five upward square roots bound
\(\operatorname{tr}((CC^\top)^{16})^{1/32}/U\), which dominates the
largest singular value after rescaling. Add the first two column costs
above in quadrature over the band. These are the six knot bounds in
the table.

## Ledger and replay

From the repository root, after generating the rays, run

~~~sh
.venv/bin/python -B review/spectral-reconstruction/space/build.py \
  --rays tmp/spectral-reconstruction/rays --out tmp/spectral-reconstruction/new-space --jobs 12
~~~

The output directory must be new. The two arrays store rows 0–80 and
81–256 in order of knot, output, input. Each line of the knot ledger
contains the knot index, packet error, six band bounds in table order
and three separate Hilbert–Schmidt component costs in the order above.
All costs use denominator \(2^{368}\). The larger regenerated column
log stores the three integer costs for every column in the same order.
The receipt binds all four outputs. The calculation trusts Python integer
operations, FLINT integer polynomial and matrix products and faithful
binary serialization. The driver checks the readback of every array.
