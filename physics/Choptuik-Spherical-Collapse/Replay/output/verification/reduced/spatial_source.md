# Full spatial comparison on the RT cone

[Dyadic pullback](spatial_pullback.py) · [Integer polynomial arithmetic](spatial_algebra.py) ·
[Residual and Gram calculation](spatial_source.py) · [Summary](spatial_source.json) ·
[All shifts and errors](spatial_source.rows.gz) · [Tests](../../../tests/test_reduced_spatial_source.py)

The object estimated here is \(\|(N-BP_{80})P_d\|_{H\to H}\), with
\(\|f\|_H^2=|f(0)|^2+\int_0^1|f_x|^2\,dx\).
The output includes all polynomial degrees and the analytic remainder.
The comparison at 1,024 phases covers 82,944 input columns. All 5,120
prefix bounds are strictly below the corresponding published pointwise
budgets. The minimum difference is \(2.22607685\,10^{-9}\).
The [continuous proof](source_proof.md) uses the newly computed errors.
Its shorter replay can dispense with the published pointwise budgets.

## Pulling back the two dyadic fields

Use the [RT solution](rt_proof.md), coordinate and coefficient conventions, including
the weighted correction in [the chart](high_source.md#from-reference-bytes-to-ray-derivatives).
The reader checks the [reference](../inputs/rt/README.md) bytes, scale,
table dimensions and parity. Use the full 450 by 1,350 table for each
of fields 2 and 4 with nonnegative indices. Each nonzero index contributes
a factor of two. Use the reference scalar with radius \(\epsilon=2^{-277}\)
for \(\nu\). At
\[
 \sigma_j=1244678822333071/2^{48}+2\pi j/1024
\]
the clock is \(c=\nu-\omega_2(\sigma_j,+1)\), with the entire positive-end
trace evaluated before adding the correction. The interior fields are
\[
 q_i(x)=\omega_i(\sigma_j-\log(1+x)/\nu,(x-1)/(x+1)).
\]
For the finite fields take the 416 roots of \(T_{416}(2x-1)\).
Sum through \(m=163,n=288\) and enclose the other terms by the absolute
sum of both components of every omitted coefficient, with multiplicities.
This sum is below \(4.781\,10^{-48}\) for either field. The phase DFT
stores \(m=2h+p\) at frequency \(-h\) and restores
\(e^{i p\pi j/1024}\), where \(p=0,1\) for the even and odd fields.
Take the real part. Reflect the radial samples into a sequence of length
\(2R\), \(R=416\). Multiply DFT component \(k\) by
\(e^{-i\pi k/(2R)}\), take its real part and divide by \(R\), with a
further factor \(1/2\) on the constant. All transforms here use Arb balls.

For a Bernstein ellipse of radius \(r\) in \(2x-1\), put
\(a=(r+r^{-1})/2,\ b=(r-r^{-1})/2,\ p=(3-a)/2\).
Then \(\Re(1+x)\ge p\), \(|\arg(1+x)|\le b/(2p)\) and
\(|x|-\Re x\le a-1\) by the ellipse parametrization. The mapped point
\(\xi=(x-1)/(x+1)\) has
\[
 \left((|\xi+1|+|\xi-1|)/2\right)^2
 =1+2(|x|-\Re x)/|1+x|^2 \le h^2=1+2(a-1)/p^2 .
\]
Thus the weights per radial and time index are at most
\(h+\sqrt{h^2-1}\) and \(\exp(b/(4p\nu))\). At \(r=1.3\)
summing the entire finite series gives \(M_2<16.031,\ M_4<32.617\).
The coefficient majorant is \(2M_i r^{-n}\). At the roots each
unresolved harmonic aliases to zero or a signed lower harmonic. Both
derivatives of order \(k\) cost at most \((2n^2)^k\) by Markov's
inequality after the change of variable. The geometric ratio therefore
gives the following uniform interpolation cost for \(0\le k\le3\).
\[
 \frac{4 M_i r^{-R}(2R^2)^k}{1-(1+1/R)^{2k}/r}.
\]
At \(r_u=1.006\) the two weights fit within \(5/4,65/64\). The true
correction consequently adds \(\epsilon k!/d^k\) by Cauchy's estimate,
where \(d=(r_u+r_u^{-1}-2)/4\) is the minimum distance from the interval
to that ellipse in the physical \(x\) plane. This smaller ellipse is
essential for the unknown correction. Finally pay the individual
coefficient radii from the cosine transform with the same derivative
weights. The 256-bit calculation writes an authenticated intermediate
file in the scratch tree.

## Integer enclosures

Use one polynomial in \(T_j(2x-1)\) for a function and all its derivatives.
Each coefficient and each uniform derivative radius has unit \(1/S=2^{-192}\).
Keep degrees through 240. For any discarded coefficient \(a_j\) add
\(|a_j|(2j^2)^k\) to derivative radius \(k\). When rounding takes place
before truncation, a bound of \(u\) per slot in a row of length \(l\)
costs \(ul[2(l-1)^2]^k\), **including every discarded slot that rounds
to zero**. Use \(0^0=1\). A regression constructs a product where all
coefficients round to zero while their derivatives add at the right endpoint.

* Multiplication uses the exact convolution of the two mirrored integer
  rows with doubled central coefficients. Divide the central product by
  \(4S\) and the other coefficients by \(2S\). One unit per slot suffices.
  Apply the Leibniz rule to bound the products of each midpoint with the
  other error and the product of the two errors.
* Derivatives use the exact Chebyshev recurrence. Integration uses the
  two adjacent modes with at most two units of rounding per coefficient,
  then fixes the integration constant at the specified endpoint. Propagate
  the input value error into the primitive and shift the derivative errors.
* For a reciprocal a binary64 cosine transform and two full Newton triple
  products propose \(q\). Check the real denominator at \(0\) and
  \(\|r\|_\infty<1\) for \(r=1-pq\). This proves positivity everywhere.
  From \(e=1/p-q=(q+e)r\), move the term \(e^{(k)}r\) to the left
  and divide by \(1-\|r\|_\infty\) in increasing derivative order.
* For exponentials scale down to norm at most \(1/4\), use the Taylor
  polynomial of degree 30 in Horner form and square back. Argument
  derivative \(k\) of the omitted tail is bounded by
  \(2(1/4)^{31-k}/(31-k)!\). The ordinary chain rule propagates these
  four bounds to the radial derivatives.
* Write \(H_k a=\int_0^1 t^k a(1-t+tx)\,dt\). A backward recurrence
  proposes \(u\). Evaluate the entire residual of
  \((k+1)u-(1-x)u_x=a\) in integer coefficients. Divisibility of
  the derivative coefficients by four, or two on the constant, makes
  this check exact. On bounded functions the inverse is \(H_k\).
  Since \(\partial_x^jH_k a=H_{k+j}\partial_x^ja\), the cost at order
  \(j\) is the sum of the differentiated residual norm and input error
  divided by \(k+1+j\).

No derivative is estimated by differentiating a uniform function error.

## Physical source and basis

Set
\[
 h=\frac{q_2}{(1+x)\nu},\quad E=e^{-\int_0^x h},\quad y=(1-x)E,
 \qquad J=E(1+(1-x)h),\quad n=-\frac{q_4}{\sqrt2\,\nu(1+x)J}.
\]
Use \(w=2n-yn_x/J,\ w_y=-w_x/J\). Normalize
\(g=\exp\int_x^1 2yn^2J\,du\) by \(G=g/\int_0^1 Jg\).
Then \(b_y=2(1-x)E^{-2}H_2(E^2Jn^2G)\). For \(f=J^2\delta w\)
the [radial identities](../../../plan/centre_cone/bondi_dilation_signed_source.md#full-spatial-calculation-at-a-real-phase)
give
\[
 \begin{aligned}
 e&=E^{-2}H_1(Ef/J),& l&=\int_x^1 4ynJe\,du,\\
 D&=G(l-\int_0^1 JGl\,du),& B&=E^{-1}H_0(JD),\\
 U&=2(1-x)E^{-2}H_2(E^2J(2nGe+n^2D)),\\
 Nf&=cJ^2[w_y B+(2w-3n)U+(6yn^2G-3b_y)e+2yn^3D].
 \end{aligned}
\]
A manufactured constant \(n=1\) example checks both endpoints and the
axis derivative using \(G=e^{y^2}/\int_0^1 e^{u^2}du\).

Use \(f_0=1,\ f_1=x,\ f_j=(P_j-P_{j-2})/(2\sqrt{2j-1})\) for \(j\ge2\),
with Legendre polynomials at \(2x-1\). The nonconstant columns vanish
at zero and have orthonormal derivatives. Factoring the generating
function into \((1-zt)^{-1/2}(1-t/z)^{-1/2}\), with
\((z+1/z)/2=2x-1\), gives a direct Chebyshev expansion. Decode each
binary64 entry of comparison frame \(4j\) as a dyadic and convert the
output column by this same basis. Subtract it before making a norm estimate.

## Exact upper test for each Gram matrix

Floor the residual anchors and derivative coefficients in units
\(1/W=2^{-96}\), obtaining row \(a\) and matrix \(D\) with one row
per column. Set \(m_j=1/(1-j^2)\) for even indices, zero otherwise.
The Chebyshev product identity gives the integer proposal
\[
 M_{ij}=\lfloor Wm_{i+j}/2\rfloor+\lfloor Wm_{|i-j|}/2\rfloor,\qquad
 G=DMD^t+Wa^ta .
\]
Each moment entry has error below two units even when negative.
For every complex unit vector \(v\),
\(2\|D^tv\|_1^2\le L=2\sum_i\|D_i\|_1^2\).
Thus \((G+LI)/W^3\) bounds the Gram from above as a quadratic form.

For integer shift \(p\) with denominator \(A=10^{17}\), verify that
\[
 Q^t\big[(p^2 W^3-LA^2)I-A^2G\big]Q
\]
is symmetric with positive diagonal strictly dominating the absolute sum
of the off-diagonal entries in every row. This proves positive definiteness,
hence invertibility of \(Q\) and the same positivity before congruence.
Numerical eigenvalues and Cholesky factors only propose \(p,Q\).
The full replay can use the saved \(p\) to avoid platform-dependent last
digits. Every congruence is then recomputed with exact integers.

Finally add the square root of the sum over columns of
\((e_0+1/W)^2+(e_1+l/W)^2\), with physical derivative radii \(e_0,e_1\)
and derivative row length \(l\). This bounds the operator remainder by
Cauchy–Schwarz. The integer square root is rounded up, then rounded up
again to denominator \(A\). The largest such addition was \(10^{-17}\).
Each saved row consists of knot index, SHA-256 of the exact matrix and
five pairs of integer shift and remainder in increasing prefix order.
