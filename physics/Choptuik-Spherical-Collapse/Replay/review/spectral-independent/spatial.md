# Fresh optical source columns from raw RT data

[Code](spatial.py) · [All knot bounds](spatial.json) · [Tests](test_spatial.py) · [Changed-scale check](spatial_check.py)

At \(s_j=\phi+2\pi j/1024\), \(0\le j<1024\), the two new dyadic arrays together approximate \(N(s_j)P\) in the orthonormal anchored basis. The origin \(\phi\) is the true rising turn. Each of the 82,944 columns is reconstructed from the RT table. Neither previous samples nor a previous bound on any column enters this calculation.

For \(\|u\|_H^2=|u(0)|^2+\|u'\|_2^2\), both the Hilbert–Schmidt and operator errors of the entire \(257\times81\) array, padded with zeros, are below \(3.039\,10^{-15}\) at each knot. This includes the infinite tail. The first 81 rows are in spatial.npy. The remaining 176 are in spatial_tail.npy. Time is the first index, output the second, input the third. The files are generated locally in tmp/spectral-independent.

| Input degrees | Upper bound for \(\|QN(s_j)\Pi\|\) at every knot |
|---|---:|
| 0–48 | \(3.949\,10^{-7}\) |
| 49–64 | \(1.317\,10^{-4}\) |
| 65–80 | \(0.013717\) |
| 0–16 | \(1.144\,10^{-10}\) |
| 17–32 | \(1.407\,10^{-9}\) |
| 33–48 | \(3.949\,10^{-7}\) |

Here \(Q\) removes output degrees 0–80, and \(\Pi\) retains exactly the input degrees in each row. These are discrete-time bounds. The [temporal argument](temporal.py) is needed between knots.

## Field pullback

The assumptions are the weighted \(2^{-277}\) RT theorem with its parity conventions and the [fixed-clock identity](../../output/verification/reduced/continuum_source.md). The earlier independent [phase calculation](../trial-independent/phase.py) verifies the decompressed RT digest, parses the full table, computes \(\nu,\phi\), and forms the exact positive-endpoint clock coefficients. The earlier [trial chart](../trial-independent/chart.py) supplies only elementary Chebyshev, transform, ellipse-weight and decimal-output helpers.

Write \(q_i(x)=\omega_i(s_j-\log(1+x)/\nu,(x-1)/(1+x))\), \(i=2,4\). Evaluate the finite reference with the enclosed true \(\nu,\phi\) at 513 Lobatto nodes by radial matrix products and phase DFTs. Each nonzero time or space index contributes a factor two. For \(m=2h+p\), put the complex coefficient including the local phase \(e^{im(\phi-\log(1+x)/\nu)/2}\) at frequency \(-h\), apply the negative-exponent DFT, multiply by \(e^{ip\pi j/1024}\) and take the real part. Terms with time index above 204 or radial index above 368 cost the sum of absolute real and imaginary parts, including multiplicities. For \(c=\nu-\omega_2(s_j,+1)\), use the complete positive-endpoint trace plus the correction allowance.

On an ellipse of parameter \(r\) in \(2x-1\), put \(p=1-(r+r^{-1}-2)/4\), \(z=(r+r^{-1}-2)/p^2\). Bounds \(\Re(1+x)\ge p\), \(|\arg(1+x)|\le(r-r^{-1})/(4p)\) and
\[
 \left(\frac{|\xi-1|+|\xi+1|}2\right)^2
 =1+2(|x|-\Re x)/|1+x|^2\le 1+z,\qquad \xi=(x-1)/(x+1)
\]
give time and radial weights \(e^{(r-r^{-1})/(8p\nu)}\) and \(\sqrt{1+z}+\sqrt z\). At \(r=1.3\) sum the entire weighted reference to obtain \(M_i\). The Chebyshev coefficients cost \(2M_i r^{-n}\), and harmonics above degree 512 alias to a lower harmonic on the Lobatto grid. With \(h=513\), Markov's inequality in \(x\) bounds the interpolation error of derivative order \(0\le k\le3\) by
\[
 4M_i(2h^2)^k r^{-h}/\left(1-(1+1/h)^{2k}/r\right).
\]
For the unknown RT correction, the checked ellipse \(r=201/200\) fits the weights \(65/64,5/4\). Its minimum distance from the real interval is \(d=(r+r^{-1}-2)/4\). Cauchy's estimate adds \(k!2^{-277}/d^k\). Pointwise sample uncertainty passes through the DCT in Arb balls. Every resulting coefficient radius is charged with its own derivative weights. This uses derivatives of the interpolating polynomial, with the analytic interpolation error paid separately.

## Polynomial calculus

A polynomial is stored in \(T_j(2x-1)\) with integer coefficients in units \(1/S=2^{-192}\), plus one uniform error for each derivative in use. All error ceilings round upwards. The cap on a midpoint derivative is the absolute sum after exact differentiation. For truncations and rounding, the charge per coefficient at order \(k\) is its magnitude times \((2j^2)^k\), including all degrees above 256 and every slot rounded to zero. Derivatives consume the first error entry and shift the others.

* For products, the mirrored integer coefficients with doubled constant terms represent twice each factor on the unit circle. Convolve, divide the central result by \(4S\) and nonconstant terms by \(2S\), flooring each result. Include all Leibniz terms with at least one error factor. Signed integer scaling multiplies errors by the absolute scalar.
* For integration use coefficient \((a_{j-1}-a_{j+1})/(4j)\), with \(a_0\) doubled. Setting the constant by endpoint cancellation costs one additional unit per rounded coefficient in the value. The function error integrates over length at most one, and errors of positive derivative orders shift by one.
* For the Hardy average \(H_h u(x)=\int_0^1 t^h u(1-t+tx)\,dt\), invert \(h+1+(x-1)\partial_x\) in descending degree. Its diagonal at degree \(j\) is \(h+1+j\). Entry \((j,l)\) for \(l>j\) is \((2-\mathbf1_{j=0})(-1)^{l+j}l\), from differentiating \(T_l\). The alternating suffix sum gives the entire off-diagonal contribution. Each floor leaves residual at most \(h+j\) integer units in that row. The derivative error bound for the residual plus the input error is divided by \(h+1+k\), since \(\partial_x^kH_h=H_{h+k}\partial_x^k\).
* The reciprocal proposal \(q\) is certified by \(r=1-uq\). Require \(\|r\|_\infty<1\), giving \(\|1/u\|_\infty\le\|q\|_\infty/(1-\|r\|_\infty)\). Differentiate \(u(1/u-q)=r\) in increasing order and use this inverse cap. The chart checks signs at one endpoint as well.
* For \(q\) proposed as \(\exp u\), compute \(r=q'-u'q\) and check the initial error. Variation of constants bounds the value error by \(e^{\operatorname{osc}u}(|q(0)-e^{u(0)}|+\|r\|_\infty)\). Twice the absolute sum of the nonconstant coefficients plus twice the value error of \(u\) bounds its oscillation. Differentiate \((e^u-q)'=u'(e^u-q)-r\) for the other orders. Neither nonlinear proposal requires accuracy of its interpolation.

## Source and output norm

Using \(h=q_2/(\nu(1+x))\), \(E=\exp(-\int_0^x h)\), \(y=(1-x)E\), \(J=E+yh\), form
\[
 n=-q_4/(\sqrt2\,\nu(1+x)J),\quad w=2n-yn_x/J,\quad w_y=-w_x/J,\quad
 g=\exp\int_x^1 2yn^2J,\quad G=g/\int_0^1 Jg.
\]
For each input \(f\), define \(t=2(1-x)E^{-2}\), \(a=E^2J\), \(b_y=tH_2(an^2G)\), and
\[
 e=E^{-2}H_1(Ef/J),\quad l=\int_x^1 4ynJe,\quad
 D=G(l-\int_0^1 JGl),\quad B=E^{-1}H_0(JD).
\]
The source is
\[
 Nf=cJ^2\{w_y B+(2w-3n)tH_2(a(2nGe+n^2D))+(6yn^2G-3b_y)e+2yn^3D\}.
\]
The basis consists of 1 and the zero-anchored primitives of \(p_j=\sqrt{2j+1}P_j(2x-1)\), \(j=0,\ldots,79\), built by the Legendre recurrence. For each output polynomial take its value at zero and the first 256 Legendre coefficients of its derivative. This is exact in dimension because the derivative has degree at most 255. The unnormalized moments \(m_{jk}=\int_0^1 P_j(2x-1)T_k(2x-1)\,dx\) start at \(m_{0k}=1/(1-k^2)\) for even \(k\), zero otherwise. The same recurrence gives
\[
 2(j+1)m_{j+1,k}=(2j+1)(m_{j,|k-1|}+m_{j,k+1})-2jm_{j-1,k}.
\]
Every normalized moment is checked within two integer units at scale \(U=2^{120}\). Thus for derivative integer vector \(v\), the vector error from moments is at most \(2\sqrt{256}\|v\|_1/(US)\). Add the Euclidean combination of anchor and derivative uniform errors, and the exact dyadic conversion error of the proposed binary64 column, read back by integer ratios. Combining column bounds in quadrature yields the full packet allowance. No accuracy model for binary64 addition or matrix products is used.

To bound \(QNP\) on a band, restrict the transformed derivative to modes 80 through 255 and floor in units \(1/U\). Charge \(\sqrt{176\,b}/U\) for \(b\) columns. For the integer matrix \(C\) with input rows, compute \(\operatorname{tr}((CC^\top)^8)^{1/16}/U\) by exact matrix products and four upward integer square roots. This dominates the largest singular value. Add the column errors in quadrature for the band. The JSON rows contain full packet error first, then these band bounds, all in units \(1/(US)\).

## Replay and limitations

Run from the repository root.

~~~sh
.venv/bin/python -B review/spectral-independent/spatial.py --workers 10
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/spectral-independent/test_spatial.py
.venv/bin/python -B review/spectral-independent/spatial_check.py
~~~

The six tests passed. They cover \(n=f=1\) on the identity chart with analytic endpoint derivatives, independent direct RT evaluation at two radii and one off-origin phase, all basis vectors, Hardy eigenpolynomials, inadequate derivative order, discarded modes under negative scaling and failed denominator separation. The changed-scale run used degree 304, a 577-point Lobatto grid, 224-bit fixed-point coefficients, 136-bit moments and longer RT sums. It compared every entry at 16 evenly spaced phases, including the extra modes, against the sum of the two certified Hilbert–Schmidt allowances. All 16 passed. This is a consistency check within the same implementation.

The conditional certificate trusts Python, FLINT exact polynomial and matrix arithmetic, Arb enclosures and the binary data conversions including NumPy serialization. It does not establish the RT correction theorem, a uniform bound between knots or the infinite high-input estimate.
