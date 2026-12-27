# The eight signed fields of the two small-return comparisons

The [check](shape_kernel.py) starts with the zero-amplitude integer
proposals and reconstructs the constrained fields throughout a closed
neighborhood of exact RT. It checks the arrays actually passed to the
signed derivative in the homogeneous and forced computations.
The [report](shape_kernel.json) covers 129 slabs, eight time intervals
per slab and 1024 radial cells per interval. This gives 7,397,376 input
intervals and 8,454,144 constrained intervals. The two consumers used
byte-identical arrays, so the constrained intervals are counted once.

All input data and both streams must match their digests. The native
check tests both ends of every interval. All upper endpoints fit
strictly. Equality at a lower endpoint is allowed only for the exact
nonnegative lower bound zero of \(J\). The least clearance for \(R\)
is the smallest positive binary64 value, at the axis. No positive
clearance in these two fields is needed for a closed interval enclosure.
The other six fields all have clearance greater than \(3.8\,10^{-8}\).

## Center and radii

Use the [integer corner and interpolation bounds](shape_residual.md#a-direct-check-of-the-rt-center)
on the degree-23 time and degree-272 radial proposals with denominator
\(2^{164}\). Recompute them at the zero node of each slab. The signed
dual error table supplies the absolute bounds on the two evolved
fields \(l,m\). The exact rational constraint reconstruction then
supplies all seven central fields. This step assumes the validity of
the signed dual errors and the [shape coefficient bounds](shape_residual.json).
It does not require the older 96-bit reference packets.

For each polynomial the integer charge consists of the interpolation
and lattice allowance plus the ceiling of the algebraic error in the
same units. Shift the corner integers down to the lattice \(2^{-44}\)
using floor division, add one unit at the upper end and round the
charge up. The retained integers stay below \(2^{53}\) in absolute
value. All four corners contribute to the range on a closed cell.

The required log-density and scalar radii about exact RT are both
\(r=10^{-4}\) by the [positive comparison](signed_transfer.md#small-returns-with-a-variable-error-coefficient).
Since the exact center satisfies the radial constraints, its algebraic
defects vanish. The test keeps the full extra amounts used by
[midfields](../../../plan/centre_cone/bondi_stage4_ray_signed.py#L143)
and a further \(10^{-14}\) for endpoint conversions. Its outward
parameters are at least
\[
 z=r+10^{-7}+10^{-14},\qquad
 \mu=r+2\,10^{-7}+10^{-14},\qquad \delta=10^{-8}.
\]
In particular this covers the narrower allowances in
[the previous field comparison](../audit/signed/fields.py).

## Direct constrained reconstruction

Lowercase \(l,m,w,k,n,g,d\) denote the center. Capital letters
denote arbitrary states in the segment. Let \(A_jf(y)=\int_0^1
t^jf(yt)\,dt\). All sums below are bounds on nonnegative quantities
when estimating errors \(e_f\). Use absolute upper endpoints for
their factors. With \(B=e^z\), enclose
\[
 L\in l[1/B,B],\quad K\in(k+[-\delta,\delta])[1/B,B],
 \quad W\in(m+[-\mu,\mu])/L.
\]
Positivity of \(L,K\) is checked. Telescoping \(LW=M\) and
\(K^2N=A_1(KW)\) gives
\[
 e_l=l(B-1),\quad e_k=k(B-1)+B\delta,\quad
 e_w=(\mu+\delta+|w|e_l)/L,
\]
\[
 e_n=(A_1(Ke_w+|w|e_k)+|n(K+k)|e_k+\delta)/K^2.
\]
Set \(N\in n+[-e_n,e_n]\). For the metric logarithm the exponent
changes by at most
\[
 h=2y^2 A_1\big(N^2(Ke_l+le_k)+lk|N+n|e_n\big).
\]
Use the inverse Volterra bound
\(\rho=[e^{-h},e^h]/[1-\delta,1+\delta]\),
\(G\in g\rho,\ e_g=g|\rho-1|\). The remaining product change and
quotient satisfy
\[
 v=N^2\big[K^2(Ge_l+le_g)+lg(K+k)e_k\big]+k^2gl|N+n|e_n,
\qquad
 e_d=(2yA_2v+|d(K+k)|e_k+\delta)/K^2 .
\]
Put \(D\in d+[-e_d,e_d]\), \(R=yK\) and
\(J=2A_2(K^2GN^2L)/K^3\). Intersect \(J\) with \(D/R\) off the
first radial cell. The integral enclosure remains valid on the axis.
The eight checked rows are
\[
 L,\quad N,\quad G,\quad R,\quad J,\quad A_0(W)/K,\quad
 W/L,\quad G-RD .
\]

The [native implementation](shape_kernel.cpp) uses the explicit
[directed endpoints](../audit/annulus/boxes.hpp) without the Python
field routines. At radius \(i/1024\) the moment weights of preceding
cells \(j\) are
\(((j+1)^{p+1}-j^{p+1})/((p+1)i^{p+1})\).
For piecewise constant lower or upper data the moment varies
monotonically between endpoints, including the first constant cell.
For exponentials on \([-8,8]\) divide by 64, evaluate through degree
12 with remainder bounded by \(2(1/8)^{13}/13!<2^{-69}\), and square
six times. The [machine assumptions](machine_kernel.md) still apply.

The resulting tape hash joins the [Jacobian calculation](jacobian_kernel.py).
This check covers its input ranges. It assumes the propagated errors and
does not establish the derivative formula or the separate dual comparison.

## Reproduction

Run after capturing `shape.fields` and `weight.fields` under
`tmp/reduced-jacobian-kernel` and generating the raw zero proposals
under `tmp/stage4-shape/lin/0`.

~~~sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
.venv/bin/python -B output/verification/reduced/shape_kernel.py --workers 2 --write
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_shape_kernel.py
~~~
