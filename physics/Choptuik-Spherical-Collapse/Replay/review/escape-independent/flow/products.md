# Proof of the polynomial bounds

The only numerical proposals here are integer coefficients for trial
fields. The seven residuals are evaluated in [products.cpp](products.cpp),
the amplitude dependence in [phase.cpp](phase.cpp),
[everywhere.py](everywhere.py), [prices.py](prices.py) and
[launch.py](launch.py). These programs use Python integers, rational
arithmetic and GMP. The signed-product algorithm does not use interval
scalar multiplication.

## A single tube

In a step starting at time \(\tau_0\) and of length \(\beta/h\), use
\(z=2h(\tau-\tau_0)/\beta-1\), \(x=2y-1\). Raw coefficients are in
\(z^i T_j(x)\). The coefficient sum of absolute values bounds the
function on the entire closed cell and is submultiplicative. Set
\(B=\partial_\tau+(y-1)\partial_y\), \(A_j a=\int_0^1 s^j a(sy)\,ds\).
Write \(L,M,W,K,N,G,D\) for *proposals*, \(C=L(0)\) at the axis,
\(F=(yK)_y\), \(H=2yKLGN^2\). The costs are sup bounds for

\[
\begin{array}{ll}
 K-A_0 L,&LW-M,\\
 K^2N-A_1(KW),&G-1-\int_0^y H(r)\,dr,\\
 K^2D-2yA_2(K^2LGN^2),\\
 \beta(BL+CLD),&\beta((B+1)M-CLN(H-3LD)).
\end{array}
\]

The four integrated rows have respective majorants
\[
 \|F-L\|,\quad
 \tfrac12\|K(2FN+KyN_y-W)\|,\quad
 \|G(0)-1\|+\|G_y-H\|,\quad
 \tfrac12\|K(2FD+KyD_y-H)\|.
\]
For example, differentiate \(y^2 K^2D\), subtract \(yKH\), integrate
and divide by \(y^2\). This also proves the axis statement by continuity.
Use exact differentiated polynomials **before** applying any truncation.
The transport residuals are divided by the positive minimum speed after
phase interpolation. For \(\beta=a/b\) the seven returned integers have
common denominator \(b2^{p+1}\), with \(p=140\) on the raw \(2^{-104}\)
lattice and \(p=194\) on the \(2^{-164}\) stencil.

## Products with cancellation

After substituting \(T_j=(u^j+u^{-j})/2\), use both Laurent halves,
with the central term stored once. The mass is unchanged. In particular
\(y=(u+2+u^{-1})/4\). In differentiating with respect to \(y\), each
positive frequency \(j\) adds \(4j\) times its Laurent coefficient at
the frequencies \(j-1,j-3,\ldots,1-j\). This proves the two parity
accumulators in the code. The axis sum alternates.
All differentiation, axis evaluation and shifts require zero error.

Store integer coefficients and a nonnegative mass error in units
\(2^{-p}\). Addition aligns Laurent centres. A signed scalar multiplies
the error by its absolute value. For input integer masses \(a,b\) and
errors \(e,f\), the error of the product before coefficient rounding
in output units is at most
\[
 \left\lceil ((a+e)(b+f)-ab)/2^p\right\rceil.
\]
Drop a row pair only when the sum of the two positive mass bit lengths
is at most \(p\). Pay one integer unit per pair.

Strip the common powers of two from the two input arrays, with total
shift \(s\). If the product mass is nonzero choose the first whole-byte
base \(B_0\) with bit exponent strictly above
\({\rm bitlength}(ab)-s\). The absolute mass of all retained convolution
contributions is strictly below \(B_0/2\). Encode each trimmed row as the
difference of two ordinary nonnegative digit strings. Align the products
by powers of \(B_0\) and sum at each output time degree. Extract digits
of the absolute integer from least significant to most significant.
Add the previous carry, subtract \(B_0\) and carry one exactly when
the digit reaches \(B_0/2\), then restore the common sign. The strict
half-base bound proves by induction modulo \(B_0\) that this recovers
the signed coefficients exactly. The last carry must vanish.
The integer buffers are checked for capacity and symmetry is checked
again after rounding. Restore the scale by a shift or by rounding
the quotient with ties toward positive infinity. A row of radius \(r\)
then costs at most \((2r+1)/2\), covered by \(r+1\). No sign assumption
is made about any of these fields.

[test_products.py](test_products.py) implements an independent small
rational Chebyshev algebra with the two-term product formula. It
differentiates whole products and checks the seven prices for zero,
exact, tiny and mixed-sign inputs on both lattices.

## All phases inside a chart

For the nine equidistant normalized coordinates \(x_j=(j-4)/4\),
interpolate **each field** in powers of \(x\). The integer cardinal
matrix is
\[
 8!\,\ell_j(x)=(-1)^j {8\choose j}
                  \prod_{i\ne j}(4x+4-i).
\]
All field masses now have denominator \(8!2^{104}\).
Take the absolute sum in radius and time separately for each phase
power, evaluating the axis first when \(C\) is needed. For the only
extra linear term, speed times an eighth-degree transport coefficient,
the coefficient of \(T_r\) in
\(((y-1)\partial_y+i)\sum b_j T_j\) is
\[
 (r+i)b_r+(2-\mathbf1_{r=0})\sum_{j>r}(-1)^{j-r}j b_j,\qquad
 i=0,1 .
\]
This follows by applying \(xT_j=(T_{j-1}+T_{j+1})/2\) to the
Chebyshev derivative. Here \(x\) in this identity denotes radial
Chebyshev coordinate.

For every residual \(P=\sum P_i x^i\), use
\[
 \sup\|P\|\le\Lambda\max_j\|P(x_j)\|
  +\sum_{i=9}^{65}\|P_i\|\sup|x^i-\sum_jx_j^i\ell_j(x)|.
\]
The norm for integrated rows is now the actual uniform norm, after
integration. The high coefficients are bounded by ordinary convolution
of absolute mass series. Besides the displayed linear term and the
two transport products, the nonzero majorants are
\(LW,\ K^2N+KW/2,\ KLN^2G,\ K^2D+2K^2LGN^2/3\), with symbols
denoting nonnegative mass series. The highest product has eight
degree-eight fields and one affine speed. Any trailing coefficients
past 65 in the padded speed convolution are zero.

Convert the vector of cardinal polynomials and each scalar defect
to Bernstein coefficients by homogenization on \([-1,1]\).
A Bernstein value is a convex combination of its ordinates.
For a vector bound use the largest joint one-norm of the ordinates.
Exact midpoint subdivision to depths 7 and 6 respectively gives
\(\Lambda<10.976\) and all defect constants below .588. Round the
latter upward onto a \(2^{-64}\) lattice. All final prices are integers
rounded up in units \(10^{-60}\).

For time faces, evaluate each row at \(z=\pm1\). At a change of chart
restrict the complete outgoing parent polynomial by exact rational
cardinal evaluation at the new nodes. Subtract at the coefficient level
before taking absolute values. Face jumps have degree at most eight
and therefore have zero interpolation defect. The initial post-reset
face uses the corresponding local cut polynomial on the raw lattice.
[collect.py](collect.py) binds the same integer inputs to the physical
reset and trapping calculations.

## Signed cut and zero trajectory

Let \(\theta=|t|/.0003624\) on either signed cut. Assign the first
three scalar residuals and scalar jumps to a constant part and a part
multiplying \(\theta\). The zero node alone costs at most \(\Lambda\)
times its own defect. The remaining degree-eight interpolant vanishes
at zero. After division by \(\theta\) it is the degree-seven interpolant
of \(8P_j/j,\ 1\le j\le8\), with Lebesgue bound 255 on the whole
interval including zero. Keep the entire alias allowance in the
constant column.

The first cut face receives a direct comparison with
\(L=1,\ M=P+tW_1^{\rm tr}+t^2Q_2\). Subtract the entire constant
polynomial at node zero, divide the differences by \(\theta\), and
use the same eight-point interpolation. On each of 4096 radial cells
bound the constant phase coefficient by exact endpoint evaluations
and the chord error, and add the masses of all higher powers.
For Chebyshev degree \(j\), the second derivative in the radial
Chebyshev coordinate is bounded by \(j^2(j^2-1)/3\), and by
\(2j^2/(1-x^2)\) off the ends by its differential equation.
Use the smaller bound throughout the cell. Convert the two density
charges together using \(1/(1-\delta)\) where \(\delta\) bounds
their sum. The first face is charged only once.

For the RT comparison repeat the zero node as all nine field inputs,
using the full constant prices at \(\theta=0\). Its discrepancy
from the true wave at launch is below \(2\cdot10^{-39}\), so add
\(41\cdot2\cdot10^{-39}\) times the weighted input response to the
constant response. This is below the allowance for a \(10^{-9}\)
neighborhood of the true solution inside the \(1.1\cdot10^{-9}\)
tube. The homogeneous response and the response to unit forcing
bound the corresponding linear equations there as well.
