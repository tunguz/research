# From 1,024 knots to the continuous optical source

The [checker](strip_source.py) reconstructs the complex bounds from the
dyadic RT file in 192-bit Arb. Its [report](strip_source.json) verifies
the [archived ceilings](../../../plan/centre_cone/results/bondi_dilation_spatial_source.log)
at their original degrees. The same calculation at twice the strip width
gives the following stronger upper bounds, conditional on the same real
knots and Fourier fit.

| Input | Sample maximum | Cutoff at width 0.60 | Uniform upper bound |
|---|---:|---:|---:|
| \(V_{16}\) | 0.000002510132 | 163 | 0.00000320121 |
| \(V_{32}\) | 0.000002534125 | 163 | 0.00000322855 |
| \(V_{48}\) | 0.000002568542 | 163 | 0.00000326777 |
| \(V_{64}\) | 0.000166503775 | 156 | 0.00018836734 |
| \(V_{80}\) | 0.016786783094 | 148 | 0.01873451184 |

The strip calculation uses the [RT solution](rt_proof.md), the coordinate identities
in [the optical chart](operator_transfer.md#1-two-clocks-and-the-radial-gain),
and the RT error \(\epsilon=2^{-277}\) for \(\mu\) and each field in the
weighted coefficient norm with weights \((65/64)^m(5/4)^n\), including
the mode multiplicities. The time comparison additionally uses the
[5,120 spatial enclosures](../../../plan/centre_cone/results/bondi_dilation_spatial_knots.log.gz)
and the [independent Fourier fit](spectral_kernel_time.py). The checker
pins these inputs, verifies the knot ordering, reads each decimal as
an integer times \(10^{-12}\) and uses the full \(V_{80}\) fit for every prefix.
The [independent spatial check](spatial_source.py) supplies the knot
enclosures in a separate calculation.

## An auxiliary metric from two fields

Use optical time \(s\) with the fixed phase origin absorbed into it. Set
\[
 z=\frac{1-x}{1+x},\quad
 q_i=\omega_i\left(s-\frac{\log(1+x)}{\mu},-z\right),\quad
 c=\mu-\omega_2(s,+1),\qquad
 H=1+zq_2/\mu.
\]
In particular the clock uses the positive endpoint. Write
\[
 I(z)=\int_z^1\frac{q_2(u)}{\mu(1+u)}\,du,\quad
 E=e^{-I},\quad J=EH,\quad y=(1-x)E,\quad
 n=-\frac{q_4}{\sqrt2\,\mu(1+x)J}.
\]
Then \(J=-y_x\). On the real solution \(g_y/g=2yn^2\), \(g(0)=1\)
at the axis and \(c=\mu J(1)(A_0g)(1)\) with \(J(1)=e^{-I(0)}\).
Substitution of \(dx/dz=-2/(1+z)^2\) gives
\[
 P(z)=\int_0^z\frac{u}{1+u}\frac{q_4(u)^2}{\mu^2H(u)}\,du,\qquad
 G=\frac{\mu}{c}\exp(P(z)-I(0)).
\]
Use these expressions as definitions on auxiliary fields. They avoid
the separate real metric certificate and use only \(\omega_2,\omega_4\).
The full replay also checks the
[earlier auxiliary](../../../plan/centre_cone/bondi_dilation_signed_source.md#cover-between-sample-times)
by direct integration of
\[
 \widetilde P(z)=\int_0^z\frac{2q_3(u)-q_2(u)}{\mu(1+u)}\,du,\qquad
 \widetilde G=\frac{\mu}{cH}\exp(\widetilde P(z)-I(0)).
\]
This verifies that the bounds on \(|G|,|G_x|\) cover
\(|\widetilde G|,|\widetilde G_x|\) too. For the latter derivative use
\(|\partial_x\log\widetilde G|\le
(2|q_3|+|q_2|)/\mu+(2|q_2|+|q_{2,x}|)/(\mu |H|)\).
The two-field argument works independently of this additional identity.

## Two complex parameters

Keep \(\mu\) at its true real value throughout. In the first family use
the finite fields for \(|\Im s|\le d\). In the second family use real \(s\)
and add \(\zeta\) times the true field correction divided by \(\epsilon\),
with \(|\zeta|\le\eta=10^{-3}\). Bounds below cover their union.
The unknown correction is evaluated only at real coordinates.

For a pair of conjugate modes at frequencies \(\pm m/2\), \(m>0\), the
sum of the moduli of the exponential factors is at most \(2\cosh(md/2)\).
Use this weight for both values and derivatives. Each positive radial
mode has multiplicity two. Check the even time parity of fields 2 and 3
and the odd parity of field 4 on every nonzero entry used. At the cone,
sum all radial modes of each frequency before applying the time bound.

For the real radial variable use \(z=\sin\theta\) on 256 equal cells of
\([0,\pi/2]\). Hence \(T_n(-z)=\cos(n(\pi/2+\theta))\). Sum the terms with
\(m<96,n<128\) at each midpoint by complex ball matrix multiplication.
The weighted sum of their moduli times \(n\pi/(4\cdot256)\) covers
angular variation. Add every omitted modulus with its weight and add
\(\eta\). Centering on the constant time mode encloses \(\Re q_i\)
and separately bounds \(|q_i|\) without sampling time.

Each radial cell \([a,b]\) has positive integration weights
\(\lambda=\log((1+b)/(1+a))\) for \(I\) and \(b-a-\lambda\) for \(P\).
Enclose partial integrals by the hull of zero and the cell bound.
The lower bounds on \(\Re H,\Re c\) also bound the corresponding moduli
from below. For \(\Re P\) majorize \(|q_4|^2/(\mu^2\Re H)\) cell by cell.
For the derivative use
\(G_x/G=-(1-x)q_4^2/(\mu^2(1+x)^2H)\).

## Source and tail

Through order three the derivative factors for the Chebyshev basis are
\(1,n^2,n^2(n^2-1)/3,n^2(n^2-1)(n^2-4)/15\). The endpoint bounds follow
by differentiating the nonnegative Chebyshev expansion of \(T_n'\).
For an unknown mixed derivative of orders \(a,b\), charge
\[
 \frac{\eta}{2^a(2b-1)!!}
 \sup_{m\ge0}m^a(64/65)^m\ \sup_{n\ge0}n^{2b}(4/5)^n.
\]
The integer maxima follow from the decreasing successive ratios.
Use the ordinary chain rule with derivative bounds
\((1/\mu,2),(1/\mu,4),(2/\mu,12)\) for the pair of arguments of
\(\omega_i\). The checker propagates ordinary derivatives with binomial
product coefficients. For the Hardy average \(H_k\), derivative \(j\)
costs the input derivative bound divided by \(k+j+1\).

Use \(w=2n-(1-x)n_x/H,\ w_y=-w_x/J\) and the
[four variation formulas](../../../plan/centre_cone/bondi_dilation_signed_source.md#full-spatial-calculation-at-a-real-phase)
as explicit expressions on both families. With the anchored norm,
\(|f|\le\sqrt2,\ |f'|\le80\) on the \(V_{80}\) unit ball by
Cauchy–Schwarz and \(\sum_{i=0}^{79}(2i+1)=80^2\). In the bound for
\(l\), integrate the factor \(1-x\) in \(y\) exactly, giving \(1/2\).
The normalized variation subtracts a constant in \(x\). The Euclidean
norm of the value and derivative bounds controls the anchored output.

All these operations are holomorphic in the relevant parameter, including
the bounded averages. The source has period \(2\pi\) since the factors
odd in field 4 occur in pairs. If \(M\) is the operator bound, Cauchy
in \(\zeta\) gives \(D=M\epsilon/(\eta-\epsilon)\) as the error at real
time. At \(d=0.30\), \(M<1.241\,10^{27}\) and \(D<5.11\,10^{-54}\).
At \(d=0.60\), \(M<3.911\,10^{33}\) and \(D<1.611\,10^{-47}\).

The Fourier coefficients are bounded by \(Me^{-|j|d}\) by contour shift.
For split Nyquist interpolation on 1,024 knots, each alias has modulus at
most one. The cardinal kernel at angular distance \(r\le\pi\) is bounded
by \(\min(1,\pi/(1024r))\) from its cotangent formula. Count the nearest
knot once and at most two at each index distance \(j\) from it, with
\(r\ge 2\pi(j-1/2)/1024\). This gives
\(\Lambda\le 1+\sum_{j=1}^{512}1/(j-1/2)\) and interpolation error at most
\(4Me^{-512d}/(1-e^{-d})+(1+\Lambda)D\).

For the comparison against the quadratic proxy, use Fourier truncation
at \(100\le k<512\) and set \(b_k=D+2Me^{-(k+1)d}/(1-e^{-d})\).
Subtract the degree-100 Fourier fit. A real norming functional at a
maximizer reduces the difference to a scalar trigonometric polynomial.
Bernstein's inequality bounds the angular change of the arccosine of
its normalized value by \(k\) times the distance to the nearest knot.
Thus for spatial maximum \(e\), nodal fit error \(a\) and full phase fit
error \(b\), the continuous source discrepancy is at most
\[
 b+b_k+\frac{e+a+b_k}{\cos(\pi k/1024)}.
\]
The report gives this bound at the archived cutoff and the smallest
upper bound found across the allowed integers.

## A shorter spatial replay

For the original ceilings it suffices to enclose only the 512 spatial
knots at indices \(0,8,\ldots,4088\) in the comparison packet. The
[half-grid check](../../../tests/test_reduced_strip_source.py) takes
\(d=0.60\), the rounded \(M,D\) above and cutoffs
\(160,160,160,153,145\) in increasing prefix order. With
\(\cos(\pi k/512)\) and even the larger set's maxima, it verifies all
five original ceilings. For \(V_{48},V_{64},V_{80}\) the respective
upper bounds are \(0.00000501182,0.000285652,0.02706662\).
This is a scalar check on the full grid's maxima. A replay can halve
the spatial comparisons by using the retained knots with the same phase
origin and checking their matrix identities. The Fourier fit still uses
all 4,097 comparison matrices.

## Replay

Run from the repository root with the pinned RT file available.

~~~sh
.venv/bin/python -B output/verification/reduced/strip_source.py --write
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_strip_source.py
~~~

The function `operator_bounds(hundredths=60)` needs only the RT file.
It returns Arb upper endpoints for \(M,D\) and defaults to width 0.30
when called without arguments.
