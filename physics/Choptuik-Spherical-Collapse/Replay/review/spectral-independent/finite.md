# Finite spectrum by polynomial identities

[Implementation](finite.py) · [Certificate](finite.json) · [Exact count](rational.py)

Use the [new panel integrator](evolution.md) at the true cut.
Let \(\Phi\) denote the weighted finite propagator,
\(L=2\pi\), \(F=\Phi(L,0)\), \(q=e^{T-2\nu L+\lambda L}\).
The signed finite return is \(-qF\). There are 256 time blocks
\([a_i,b_i]\). Multiply each unweighted block transition by
\(e^{-\lambda L/256}\). Keep the upper Grams and squared causal costs.
The within-block observation and control maps acquire scalar weights of
modulus at most one on their respective time spaces. The direct causal
kernel likewise decreases pointwise in Hilbert–Schmidt norm.
Both computations of \(qF\) must overlap entrywise. The largest radius
in \(F\) is below \(1.45\cdot10^{-29}\) at \(\lambda=.715\) and
\(9.75\cdot10^{-28}\) at \(\lambda=.045\).

## A common Gram calculation

Fix one of the three observation projections and one of the two controls
\(I,e\). Write \(O_i,C_i\) for upper Grams on block \(i\), respectively
referred to its start and end. For an endpoint condition
\(p(L)=-zp(0)/q\) the correction to the solution with zero initial value
is \(-\Phi(t,0)V\) times its causal endpoint, with
\(V=q(zI+qF)^{-1}\). Separate the direct causal action on the same
block. In the rest of the kernel the middle matrix between output block
\(i\) and input block \(j\) is
\[
 D_{ij}=D^0_{ij}-A_i V B_j,
 \qquad A_i=\Phi(a_i,0),\quad B_j=\Phi(L,b_j),
 \qquad D^0_{ij}=\mathbf1_{i>j}\Phi(a_i,b_j).
\]
The last term is defined to be zero for \(i\le j\), so no backward
evolution is needed. The Hilbert–Schmidt square on this rectangle is
bounded by \(\operatorname{tr}(O_i D_{ij} C_j D_{ij}^*)\). This follows by
cyclicity applied to the exact observation and control operators.
The trace is monotone in each positive Gram separately, because its
increment is a squared Hilbert–Schmidt norm. Use the **same upper Grams
before expanding the square**, preserving the signed mixed term.

For a concatenation keep
\[
 O=\sum A_i^*O_i A_i,\quad C=\sum B_j C_j B_j^*,\quad
 H=\sum_{i>j}\operatorname{tr}(O_iD^0_{ij}C_j(D^0_{ij})^*),\quad
 X=\sum_{i>j} B_j C_j(D^0_{ij})^* O_i A_i.
\]
Here endpoints are local to the concatenation. A single block has
\(H=X=0\). In joining earlier and later intervals with transitions
\(F_1,F_2\), split the sum into the two internal parts and the rectangle
crossing the join. This gives
\[
 \begin{aligned}
 F&=F_2F_1,& O&=O_1+F_1^*O_2F_1,& C&=C_2+F_2C_1F_2^*,\\
 H&=H_1+H_2+\operatorname{tr}(C_1O_2),&
 X&=F_2(X_1+C_1O_2 F_1)+X_2 F_1 .
 \end{aligned}
\]
The direct within-block maps form a direct sum with norm bounded by
\(\sqrt{h_*}\), where \(h_*\) is the largest of their local squared
bounds. A valid gain is therefore
\[
 \sqrt{H-2\Re\operatorname{tr}(XV)+\operatorname{tr}(OVCV^*)}
       +\sqrt{h_*}.                                            \tag{1}
\]
The first radicand is the sum over all block pairs above. Purely forward
gains use \(V=0\). One cannot bound the mixed term independently by
monotonicity.

For forward estimates we also need \(\|MF\|\),
\(\|MCM^*\|^{1/2}\) and \(\|O\|^{1/2}\) with
\(M=I\) or the orthogonal complement of the fixed integer anchor.
The control bound is obtained from the operator times its adjoint, the
observation bound from the adjoint times the operator. We bound the norm
of each matrix \(A\) by \(\operatorname{tr}((A^*A)^{16})^{1/32}\).
The decimal ceilings in the run record include all rounding.

## Eliminate the rational denominators

At \(\lambda=.045\) set \(z=0.9u\), \(|u|=1\), and
\[
 B(u)=uI+(q/0.9)F,\qquad p(u)=\det B(u),\qquad
 V=(q/0.9)B(u)^{-1}.
\]
The polynomial \(p\) is monic, real and of degree 81. On the unit
circle \(D=|p|^2\) is a real trigonometric polynomial of degree at
most 81. Multiply the first radicand of (1) by \(D\), giving six real
functions \(Y\). Each extends to a trigonometric polynomial of degree
at most 81. Indeed \(pV=(q/0.9)\operatorname{adj}B\) has degree at
most 80, so products with conjugated factors have frequencies between
\(-81\) and \(81\). This identity is valid without an a priori
nonvanishing assertion on the whole circle.

Evaluate all these polynomials by ball arithmetic at the 192 roots of
unity. Only 97 determinant and inverse evaluations are required because
the endpoint and Grams are real. Each sampled determinant must exclude
zero. The discrete Fourier transform divided by 192 gives the coefficients
exactly up to arithmetic enclosure by the sum of roots of unity, since
\(192>162\). Check reality, unused frequencies and the leading coefficient.
The trigonometric reconstructions in the second DFT run clockwise, which
covers the same circle.

For any reconstructed real polynomial \(f\) on the circle, on each of
8,192 equal arcs its difference from **linear interpolation in the angle**
between endpoint values is bounded by
\[
 d_f=\frac{\pi^2}{2(8192)^2}\sum_k k^2 |\widehat f_k|.
\]
This uses the scalar interpolation error and the Fourier bound for the
second derivative. Check \(D_i-d_D>0\) on the grid. The maximum of
\((Y_i+d_Y)/(D_i-d_D)\) over the grid then bounds \(Y/D\) everywhere.
Indeed the numerator is bounded above by a convex combination of its two
inflated endpoint values and the denominator below by the same combination
of the deflated values. This proves both nonvanishing and (1) on **closed
arcs**, without interpolation of the inverse matrices.

The resulting gains are bounded as follows. The local direct term has
already been added.

| Observed degrees | Twisted bulk | Twisted trace | Causal bulk at .715 | Causal trace at .715 |
|---|---:|---:|---:|---:|
| 0–48 | 3891.357 | 20.619 | 141.045 | 10.327 |
| 49–64 | 12.586 | 18.979 | 6.891 | 10.497 |
| 65–80 | 7.523 | 22.144 | 5.438 | 16.548 |

## Count with a strict margin

For the new comparison the grid test gives \(D>1300.38\) everywhere.
In the first attempt at Schur reduction, interval widths grew too large
to decide all the comparisons. We instead round the coefficient centers
of \(p\) in steps of \(1/1024\), producing the exact polynomial
\[
 \widehat p(u)=\frac{u^{74}}{1024}\left(
 -1-147u-8094u^2-118522u^3-250387u^4
 +457241u^5-118041u^6+1024u^7\right).
\]
Using the original DFT balls, the **sum** of absolute coefficient
differences is below 0.001347. This bounds the perturbation on the
circle and is strictly smaller than the lower bound on \(|p|\).
The straight-line homotopy thus preserves the root count with multiplicity.

For a real polynomial \(a\) of degree \(n\), write
\(a^*(u)=u^na(1/u)\). If \(|a_0|<|a_n|\), replace it by
\((a-(a_0/a_n)a^*)/u\), recording one interior root. If
\(|a_0|>|a_n|\), replace it by \(a-(a_n/a_0)a^*\), recording none.
On the circle \(|a|=|a^*|\), so the homotopy to the numerator avoids
zero and division removes exactly one zero in the first case. Each
comparison must be strict, and the last constant must be nonzero.
The first reduction occurs 78 times, the second three times.
The smallest gap \(1-|\text{ratio}|\) exceeds 0.01264.
[Integer arithmetic](rational.py) also checks the reduction using only
integer combinations and removal of common content. Hence the finite
signed return has exactly three dimensions outside radius 0.9.
