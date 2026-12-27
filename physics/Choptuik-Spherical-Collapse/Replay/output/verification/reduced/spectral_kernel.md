# Independent finite spectral calculation

[Panel integration](spectral_kernel_panels.py) · [Contour and forward checker](spectral_kernel.py) · [Weighted matrices](spectral_kernel.grams.gz) · [Run record](spectral_kernel.json) · [Tests](../../../tests/test_reduced_spectral_kernel.py)

This alternative starts from the 4,097 exact binary matrices of the
time-dependent source. It integrates the boundary control column
directly. It counts finite eigenvalues using the continuous argument
increment of the determinant over 256 closed arcs. The historical
seed matrix, Schur count, signed Green output and dominant-line
forward packet are independent of this check. See
[operator transfer](operator_transfer.md) for the full-space proof.

The [independent source replay](source_proof.md) supplies the remaining
numerical inputs listed under scope and repeats the contour and the
forward estimate with sharper bounds. The figures here describe the
original finite calculation.

The [192-bit evaluation](spectral_kernel.json) enclosed the finite
winding in \(78\pm .000081\), hence the exterior rank is three.
It required powers only through eight. The high-energy feedback
bound is below .822788, using an energy rate above .10092079548.
The maximum panel tail bounds were \(1.07\,10^{-34}\) for the
endpoint and \(3.99\,10^{-24}\) for observability. The forward
feedback is below .246626. Upper bounds after the small phase
adjustment are

| Output | Low input | High input |
|---|---:|---:|
| Full norm | 2005.632 | 1116.183 |
| Projected norm | 52.003 | 254.744 |
| High projected norm | 1.637 | 14.261 |

## Scope and replay

For a short check from the two weighted matrix tuples, run

~~~sh
.venv/bin/python -B output/verification/reduced/spectral_kernel.py --workers 6
.venv/bin/python -B output/verification/reduced/spectral_kernel_time.py --workers 6
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_spectral_kernel.py
~~~

The matrix packet contains transfer and integral enclosures. It contains
no winding count, arc norms, forward bounds or test outcome. For a fresh
calculation from all source samples, choose an unused scratch directory.

~~~sh
.venv/bin/python -B output/verification/reduced/spectral_kernel.py \
    tmp/reduced-spectral-kernel/new-blocks --rebuild --workers 6
~~~

Supplying the recorded block directory without `--rebuild` checks its
ordered digest before aggregation. Use `--save-packet` with a block
directory to write the two weighted tuples and `--write` for the JSON
report. The run uses panel order 23, 144-bit Arb through a block, then
192 bits for aggregation and the remaining calculation. Each worker
uses one internal FLINT thread.

The premises include the RT constants and chart, spatial source
enclosures, complex strip bounds, whole and high-input
source norms, and the high-source logarithmic norm. The dominant-line
conclusion also needs the phase offset and trial estimates in
[dominant](dominant.md). The arithmetic here checks the finite
comparison and its interface to those premises. It does not establish
the background, re-integrate the spatial RT fields or reprove the
signed trial residual.

## Inputs and arithmetic

The proposal bytes are deinterleaved and the fourth differences inverted
with integer operations modulo \(2^{64}\). Each entry is an exact
dyadic. Its sign, exponent and mantissa are decoded by integer shifts
into Arb, including the subnormal case. Exponent 2047 is rejected.
The checker validates both the full array digest and the ordered knot
digest for the spatial comparison. The independent finite comparison
requires no NumPy, FFT, host floating-point matrix product, native
rounding mode or binary64 arithmetic. The trusted arithmetic includes
Python, python-flint and the underlying FLINT/Arb installation.

### Temporal fit without floating-point products

The [temporal checker](spectral_kernel_time.py) authenticates all 201
binary Fourier matrices and all 4,097 source samples independently
of the block integration. It uses the full 81 columns for all three
input restrictions. For \(U=2^{60}\), it truncates matrix entries
toward zero after multiplication by \(U\), rejecting inputs of
magnitude at least 1024. It rounds each trigonometric factor to an
integer with absolute error below one after scaling by \(U\), checked
with Arb. It samples the derivative of order three separately at
2,048 equally spaced points using the exact integer factor \(k^3\).

For a fixed sample, combine the scaled signed entries at positions
\(i\) as the integer \(\sum_i x_i 2^{160i}\). Form all matrix linear
combinations by integer addition and multiplication by signed scalars.
This works by linearity even for negative entries. Each signed result
is smaller in magnitude than
\(202\cdot1024\cdot U^2\cdot100^3<2^{159}\).
Adding \(2^{159}\) at every position therefore makes all digits lie
in the ordinary unsigned range. Subtract that offset from each decoded
digit and sum the integer squares. There is no carry ambiguity.

Write \(C\) for the sum of squares of all truncated coefficient
integers. A joint error bound for the Frobenius norm of a nodal
residual after division by \(U^2\) is
\[
 \eta=\frac{81\cdot202}{U}+\frac{\sqrt{201 C}}{U^2}.
\]
The first term covers truncation of 201 coefficient matrices and
one sample. The second uses Cauchy–Schwarz for the trigonometric
rounding against the truncated matrices. For derivative samples use
\(100^3\eta\). The resulting maximum bound for the third derivative
at the sampled phases divided by \(\cos(100\pi/2048)\) gives a global
bound \(D_3\). Indeed apply the real Bernstein inequality
\(|p'|^2\le n^2(\|p\|_\infty^2-p^2)\) to a norming functional of a
degree \(n\) trigonometric polynomial at its absolute maximum, and
integrate to the nearest sampled phase.
With \(b\) the nodal residual cap, interpolation over each panel of
length \(\Delta\) costs at most
\[
 c=5b/4+D_3\Delta^3/(72\sqrt3).
\]
These factors are the quadratic Lebesgue constant and the maximum
of the cubic nodal product divided by \(3!\). The same argument
applies to the matrix by testing against unit linear functionals.
The [integer run](spectral_kernel_time.json) gives \(b<7.172\,10^{-10}\)
and \(D_3<1343.845\), so \(c<3.121\,10^{-7}\). Both fit the archived
allowances \(7.293\,10^{-10}\) and \(3.331389\,10^{-7}\).
The first replay command consumes these allowances. The second
checks them against the actual coefficient and sample bytes.

### Continuous source comparison

For each of degrees \(48,64,80\) take the maximum \(e\) of exactly
1,024 distinct [source error enclosures](../../../plan/centre_cone/bondi_dilation_signed_source.md).
Let \(M\) be the strip cap, \(r_*\) the RT correction cap, and \(b,c\)
the nodal and whole-phase temporal fit errors. Recomputing
\[
 a_j=2M e^{-.3(j+1)}/(1-e^{-.3})+r_*,\qquad
 a_j+c+\frac{e+b+a_j}{\cos(\pi j/1024)}
\]
at \(j=327,313,298\), respectively, verifies the three full-output
discrepancies used with the disjoint spatial bands.

One upstream binary64 conversion selects the Hardy mesh ranges in
[the joint source calculation](../../../plan/centre_cone/bondi_dilation_joint_source.py#L328).
The test compares every one of the 384 index pairs to independent
integer decisions. The mesh coordinate of edge \(j\) is
\(r_j=4096\sqrt{2-2^{1-j/384}}\). For a rational \(l/2^{24}\) between
0 and 4096, put \(m=4096\cdot2^{24}\). Then
\[
 l/2^{24}<r_j\quad\Longleftrightarrow\quad
 (2m^2-l^2)^{384}>2^{384-j}m^{768}.
\]
For every interior edge the checker proves separation greater than
\(2^{-24}\) mesh units from either neighbouring integer. The endpoints
are exact. The production floor and ceiling proposals with their extra
cells agree with all these decisions. The NumPy iteration in the
older high-energy script proposes a positive vector for a separate
periodic Green bound. It is unused here. For the integrated energy take
the optical logarithmic norm cap .028232744 and subtract it from
\(9/200+\nu/2\) with \(\nu=\mu_{\rm RT}\), avoiding any subtraction
of rounded rates in opposite directions.

## Panel equations

Use the anchored polynomial basis of dimension 81. Write \(e\) for the
trace vector with entries \(0,1,\sqrt3,\ldots,\sqrt{159}\) and \(D\)
for the exact dilation generator. Its constant row and column vanish.
Indices \(1\le i<j\le80\) give \(D_{ij}=-\nu e_i e_j\), and
\(D_{jj}=-\nu j\). Let \(U\) solve the unweighted finite generator
\(D+B(t)\), with \(B\) quadratic on each panel of length
\(\Delta=2\pi/2048\). For the panel ending at \(t_b\), use
\(r=(t_b-t)/\Delta\), \(H(r)=\Delta(D+B(t_b-r\Delta))\).
The samples \(l,m,r_b\) in chronological order give coefficients
\[
 H_0=\Delta(D+r_b),\quad H_1=\Delta(4m-l-3r_b),\quad
 H_2=2\Delta(l+r_b-2m).
\]
For \(V(r)=U(t_b,t_b-r\Delta)\), \(V(0)=I\) and \(V'=VH\).
For band \(i\) with orthogonal projector \(P_i\), put
\[
 O_i(r)=\int_{t_b-r\Delta}^{t_b}
 U(t,t_b-r\Delta)^*P_i U(t,t_b-r\Delta)\,dt .
\]
Then \(O_i(0)=0\), \(O_i'=H^*O_i+O_iH+\Delta P_i\).
For either Taylor series let \(a_j\) be its coefficients, \(p=23\),
and \(b_k=\|H_k\|_F\) for \(V\) or \(2\|H_k\|_F\) for \(O_i\).
The omitted sum of coefficient norms is bounded by
\[
 E=\frac{\sum_{k=0}^2 b_k\sum_{j=p-k}^{p}\|a_j\|_F}
         {p+1-\sum_{k=0}^2 b_k}.
\]
Indeed sum the recurrence through any finite number of tail terms,
bound every denominator below by \(p+1\), and move the contribution
of those tail terms to the left. The denominator must be positive.
Add a symmetric entrywise error of size \(E\) to \(V(1)\), and add
\(EI\) in quadratic form order to both \(O_i(1)\) and
\(\int_0^1 O_i(r)\,dr\).

The bulk control has upper Gram \(\Delta e^{2\Delta b}I\), where
\(b\) bounds the Frobenius norms of the symmetric parts of
\(l,2m-(l+r_b)/2,r_b\). These are the quadratic Bernstein
coefficients. Dilation is dissipative and the convex hull therefore
bounds the logarithmic norm. For the trace control put
\(w_j=V_j e,\ S=\sum_{j=0}^p\|w_j\|_2,\ R=80 E_V\).
Since \(\|e\|_2=80\), a direct upper Gram is
\[
 C_e=\Delta\left(\sum_{i,j=0}^p\frac{w_i w_j^*}{i+j+1}
                       +R(2S+R)I\right).
\]
The last term bounds the difference in norm of the two outer products
uniformly on the panel. This direct expression avoids the homogeneous
innovation covariance and its subsequent exponential rescaling.
For \(\overline O_i=\int_0^1 O_i(r)\,dr\), the squared local causal
Hilbert–Schmidt costs are bounded by
\(\Delta\operatorname{tr}\overline O_i\) and
\(\Delta e^*\overline O_i e\), respectively.

## Weighted controls and the contour

Combine 16 panels sequentially into each block. For an earlier and later
interval with endpoint maps \(F,G\), control Grams \(C,D_c\) and
observation Grams \(O,P\), concatenate by
\[
 F_{\rm new}=GF,\qquad C_{\rm new}=D_c+GCG^*,\qquad
 O_{\rm new}=O+F^*PF .
\]
Each squared causal cost gets the sum of the two local values and
\(\operatorname{tr}(PC)\). At the next level start the 128 blocks
with inter-block causal square zero, keep the maximum intra-block
causal square separately and combine in a balanced tree. The latter
maximum suffices because the omitted direct kernel is a direct sum.
For each weight \(\lambda\), scale the block endpoint by
\(e^{-16\lambda\Delta}\). Within-block control, observation and local
causal bounds remain valid under the smaller forward weights.

For the contour only, keep mixed matrices \(X\), initialized to zero.
For left and right mixed values \(X_l,X_r\) their combination is
\(G(X_l+CPF)+X_r F\). As in
[the signed Green identity](../../../plan/centre_cone/bondi_dilation_signed_green.md#signed-endpoint-realization),
let \(F\) now denote the whole weighted endpoint,
\(q=e^T\rho^2e^{2\pi\lambda}\), \(R(z)=(zI+qF)^{-1}\) and \(h\) the
whole inter-block causal square. For each band and input a squared
bound for the signed kernel before the local direct term is
\[
 h-2q\operatorname{Re}\operatorname{tr}(X R(z))
       +q^2\operatorname{tr}(O R(z)C R(z)^*) .
\]
For each ordered pair of blocks this expands the square with the signed
propagation matrix between its control and observation Grams. Replacing
both Grams by positive upper bounds **before** expanding preserves the
inequality. Signed mixed terms alone have no such monotonicity.

Use 256 equally spaced centers \(z_c\) on radius .9 and arc half-width
\(\delta=\pi(.9)/256\) in length. Put \(T_c=\delta R(z_c)\).
For each arc find \(j\le24\) with \(\theta=\|T_c^j\|_F<10^{-6}\).
Then \(I+w T_c\) is invertible for \(|w|\le1\) by grouping the inverse
series into sets of \(j\) terms. To the square root of the center bound add
\[
 \frac q\delta\sum_{k=2}^j\|O^{1/2}T_c^k C^{1/2}\|_F
 +\frac{q\|O^{1/2}T_c^j\|_F}{\delta(1-\theta)}
        \sum_{k=1}^j\|T_c^k C^{1/2}\|_F ,
\]
then the square root of the maximum local cost. The first sum is the
retained variation of the resolvent. Factoring out \(T_c^j\) and
grouping the remaining powers gives the second sum. Matrix costs are
evaluated through trace identities. Conjugate arcs have identical bounds
since all data are real.

### Count without a seed

On the same arc let \(w_\pm=(z_\pm-z_c)/\delta\) at the two angular
endpoints. A continuous logarithm difference of the determinant is
\[
 \sum_{k=1}^j\frac{\operatorname{tr}(T_c^k)}{k}
             ((-w_-)^k-(-w_+)^k)+E_c,\qquad
 |E_c|\le \frac{2\cdot81\theta\,\tau}{(j+1)(1-\tau)},\quad
 \tau=10^{-6/j}.
\]
Indeed factor at \(z_c\) and expand the logarithm of each factor
\(1+w\lambda_i(T_c)\), counting algebraic multiplicities.
Every \(|\lambda_i|^j\le\theta\), including for nondiagonalizable
matrices. The sum of their powers is the trace of the corresponding
matrix power. Both endpoint tails are included. The imaginary increment
is the same for a conjugate arc traversed in the positive direction.
Add the 129 values on and above the real axis with weight two except
at the two real centers, and divide by \(2\pi\). This encloses the
integer winding of \(\det(zI+qF)\). The ball must contain exactly the
integer 78. The weighted endpoint has the same signed matrix as the
unweighted one because its scalar weight cancels the extra factor in
\(q\). This verifies the exterior dimension before the homotopy.

## Forward estimates and failure tests

For \(\lambda=.715\) use only the forward transfer, control and
observation Grams and causal squares. All matrix norms are bounded by
\(\operatorname{tr}((M^*M)^{16})^{1/32}\). Project orthogonally
using \(I-dd^*/(d^*d)\) for the exact integer anchor. Re-evaluate
the free and forced high ellipses, feedback, finite backward lift,
short final interval and tilt as in
[the forward proof](operator_transfer.md#3-forward-columns-from-the-true-turn).
The six bounds are tested directly against the sharper caps of
[dominant](dominant.md). The high-energy estimate used in the
.9 homotopy is separate from this forward implication.

The tests include exact polynomial solutions with a time-dependent
nilpotent generator, an independent sum over impulses for three
noncommuting blocks, subnormal input decoding, changed midpoints,
a singular contour, an incorrect winding count and missing or repeated
arcs. They also change the actual weighted endpoint, source bounds,
energy rates and packet bytes. The temporal tests include mixed signs
in adjacent integer digits, a single harmonic with an exact third
derivative and altered squared norms. All 13 tests passed. Digest
rejection and failure of the mathematical inequalities are tested
separately.

A second evaluation of the weighted tuples at 128 bits returned the
same winding interval, maximum power and six forward caps, again with
feedback below .822788. This changes the precision of the arc,
energy and forward arithmetic. The panel integration and weighted
tuples are shared by the two evaluations.

~~~sh
.venv/bin/python -B output/verification/reduced/spectral_kernel.py --workers 6 --bits 128
~~~
