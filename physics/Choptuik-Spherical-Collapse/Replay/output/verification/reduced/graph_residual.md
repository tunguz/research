# Graph and clock for the finite predecessor returns

[The independent calculation](graph_residual.py) bounds every coefficient
and gain returned by `entry.graph_data()`. It uses the same five rational
ray proposals and terminal field envelopes as the
[signed comparison](signed_transfer.md#finite-launches-and-the-reflected-templates).
It builds its own clock proposal and works in a different radial algebra.
The archived graph enters only in the final comparison.

| Quantity | Reconstructed upper bound | Budget in entry |
|---|---:|---:|
| Weighted wave coefficient at zero | \(4.947\,10^{-33}\) | \(4.964\,10^{-33}\) |
| Weighted cubic coefficient | 13366.451 | 13451.965 |
| Wave on the complex disk | 73.633 | 74 |
| Exponential clock defect on the disk | 0.599205 | 0.60 |
| Weighted input gain \(A\) | 1489.566 | 1490 |
| Forcing gain \(F\) | 0.013786 | 0.013799 |
| Unit pair gain \(D\) | 462.840 | 463 |
| Clock gain | 131.036 | \(D\) |
| Anchored embedding with the RT chart | 104.235 | 106 |

The table rounds up for display. The [full output](graph_residual.json)
lists both ten-term rows, the proposal as dyadics \(n\,2^e\), and the
input digests. The checker compares its outward decimal endpoints with
the actual archived coefficient and gain bounds, including the one-spacing
allowance used by [entry](entry.py). It checks the two disk constants
against the caps used for the tail. No smaller constant is needed in the
[two cut cubics](entry.md#recomputing-the-two-cubics).

## Polynomial identities

Write \(r\) for nominal amplitude and \(y\in[0,1]\) for the ray label.
Slab 128 uses \(z=500\tau-257\). The
[five raw payloads](graph_residual.rays.gz) are the original decompressed
JSON rows separated by a newline, in order \(-2,-1,0,1,2\). Each digest
must agree with the final record of the [shape reconstruction](shape_residual.md).
Invert the integer-node Vandermonde matrix over the rationals and multiply
degree \(i\) by \(2^{27i}\), since the nodes are spaced \(2^{-27}\).
The data for \(L,M\) are in units of \(2^{-164}\). After multiplying
order \(i\) by \(2^{-14i}\), all radial Laurent coefficients agree
exactly with the separate integer calculation for the shape proof.
The same check applies to the three launch profiles
\(G(r)=P+rW_1+r^2 Q_2\), with \(W_1,Q_2\) obtained from their own
dyadic \(N\) by \(2N+yN'\).

The radial average \(K\) is checked by \(K+yK_y=L\). Thus \(E=K(1)\)
and \(X=yK/E\) use the true primitive of the polynomial. Define
\[
 W=EM/L^2,\qquad S=\tau-\log E,\qquad R=W+G(mr)(X)
\]
with the reflected sign and the rational multiplier \(m\) from entry.
In the algebra of series modulo \(r^{10}\) the code takes seven Newton
steps for \(E-\exp(\tau-T)\), using the RT duration ball directly.
The dyadic midpoint polynomial \(a(r)\) is a proposal only. Both \(R\)
and \(E-\exp(\tau-T)\) are then evaluated afresh at \(a(r)\). On
\(0\le r\le3.63\,10^{-6}\) the proposal lies more than \(10^{-7}\)
inside \([.513137,.513141]\). Across this whole rectangle,
\(L>.21,\ E>1/4,\ \exp(\tau-T)>1/4,\ E_\tau<0\).
In particular \(S_\tau>1\) and the clock conversion costs at most 4.

### Enclosing the joint expansion

Scalar substitution uses 384-bit Arb series. Radial series use
[symmetric integer Laurent polynomials](../audit/signed/section_laurent.py)
through degree 768 in units of \(2^{-340}\). Each multiplication includes
the absolute sum of every omitted or rounded coefficient and the two
propagated input errors with their product. For a candidate reciprocal
\(b\) of \(L_0\) the measured integer defect \(d\ge\|L_0 b-1\|_\infty\)
must satisfy \(d<1\). Inflate \(b\) by \(\|b\|_1d/(1-d)\) and obtain
positive orders by equating coefficients of \(L L^{-1}=1\).
This also controls the effects of truncating the FFT and Newton proposals.

For the target, evaluate \(m^kG_k^{(j)}(X_0)/j!\) for \(j+k\le9\).
The true \(X_0\) lies in \([0,1]\) by positivity. The error response of
the Chebyshev recurrence after \(i\) steps is bounded by
\(\|U_i\|_\infty=i+1\). Horner substitution in \(X-X_0\), whose
constant coefficient is exactly zero, gives the coefficients of
\(G(mr)(X)\). The code adds the signed \(W\) row before taking
absolute values. To retain small cancellations it divides each midpoint
row by its coefficient norm before the binary64 range test, then restores
the norm and adds the Laurent error.

For \(d_*=.00075\) put \(z_0=500a_0-257\) and
\(h=500\sum_{j>0}|a_j|d_*^j\). The change of \(H=L,M\) on that disk
is bounded by
\[
 d_H=\sum_{ij}\|H_{ij}\|_1 d_*^i
 \left((|z_0|+h)^j-\mathbf1_{i=0}|z_0|^j\right).
\]
The norm sums absolute radial coefficients of \(r^iz^j\).
Both \(1/\|1/L_0\|_\infty-d_L\) and \(E_0-d_L\) are positive.
Averaging gives \(|X-X_0|\le b=2d_L/(E_0-d_L)\).
The sum of distances from \(2X-1\) to \(\pm1\) is then at most
\(2+4b\), giving the Chebyshev majorant
\((1+2b+2\sqrt{b(1+b)})^j\) in degree \(j\).
Cauchy's estimate gives tails of \(74\) and \(.60\) times
\((r/d_*)^{10}/(1-r/d_*)\) for the unweighted wave and exponential
clock. This complex argument concerns only the explicit polynomial
comparison. Use \(1/q<41\) for the wave tail.

## Gains at the physical cut

A 32768-cell mesh covers the entire ray interval. The
[slab ranges](../../../plan/centre_cone/bondi_stage4_ray_signed.py)
use the two time endpoints and radial endpoints with the sum of the
two second derivative interpolation errors. Each error is the second
derivative norm times the squared interval length divided by eight.
Interval Horner evaluation spans all nominal labels. The
[pointwise polynomial routine](../../../plan/centre_cone/bondi_stage4_capture_witness.py)
encloses the binary64 Chebyshev recurrence and dot product at the
midpoint with \(2^{-48}(n+1)^2(1+\|c\|_1)\) padding. Indeed each
recurrence defect is at most \(12\,2^{-53}\) while the computed basis
has modulus at most two. The \(U_i\) bound closes that induction for
\(n\le768\), leaving room for coefficient and summation rounding.
The same procedure for the first derivative and the coefficient norm
of the second derivative give a Taylor enclosure on each closed cell.

For the unknown cut take
\(f=(W_\tau+G'(X)X_\tau)/(1-E_\tau/E)\) on the polynomial,
where \(G'=G(mr)'\) denotes the radial derivative. The
[fixed-time differential](signed_transfer.md#finite-launches-and-the-reflected-templates)
holds \(f\) fixed, so the two integrated coefficients are
\(W+f+(1-X)G'\) and \(W+f-XG'\).
Along a segment with \(|\Delta\log L|,|\Delta M|\le10^{-9}\),
relative changes of \(L,E\) are below \(2\,10^{-9}\) and
\(|\Delta X|<3\,10^{-9}\). The weight and radial derivative use this
whole image. For each nonnegative input pair \((u,v)\) bound
\[
 \frac1{q(X)}\left(\frac E{L^2}v+2|W|u+
 \frac{|W+f+(1-X)G'|\int_0^y Lu+|W+f-XG'|\int_y^1 Lu}{E}\right).
\]
Both outward prefix sums include the whole current cell. The code
checks the two pinned terminal tables and a unit pair, as well as
\(|f|/q\) separately. It verifies the dual scaling on every slab as
an exact comparison of binary64 values. The terminal base errors
are below \(.20\,10^{-28}\) and \(10^{-28}\), so the density floor
pays the logarithmic conversion.

The same polynomial routine checks \(\|W_1\|_q<3.09\) and
\(\|Q_2\|_q<1\). With the optional raw RT chart it encloses
\(\sqrt{2}/(J^2q(Y))\) using the
[signed optical geometry](../audit/signed/section.py). The anchored
inequality \(|v(x)|\le\sqrt{1+x}\|v\|_H\) supplies \(\sqrt2\).
This check assumes the RT enclosure and chart construction and the
validity of the signed transport envelopes. It shares interval primitives
with the ray code. The later scaled cut has its own graph.

## Reproduction

The first command uses only the archived payloads, shape arrays and
repository sources. The second reproduces the recorded run including
the embedding. It requires the five raw last slabs under
`tmp/stage4-shape/lin` and `tmp/track2-cert/RefAplusB.dat`.
The `--write` flag includes `--optical` to keep the saved report complete.
Use `--rebuild` only to repack the raw slabs.

~~~sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
.venv/bin/python -B output/verification/reduced/graph_residual.py
.venv/bin/python -B output/verification/reduced/graph_residual.py --rebuild --optical --write
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_graph_residual.py
~~~
