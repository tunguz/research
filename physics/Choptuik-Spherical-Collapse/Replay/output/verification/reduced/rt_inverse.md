# A rectangular right inverse for each full RT operator

[Driver](rt_inverse.py) · [Column generation](rt_matrix.py) ·
[Recurrence](rt_matrix.cpp) · [Integer products](rt_products.cpp) ·
[Record](rt_inverse.json) · [Independent tests](../../../tests/test_reduced_rt_inverse.py)

The operators and the weighted real coefficient spaces are those in
[the contraction proof, §§1–2](rt_contraction.md). The only numerical
input to these low columns is [RefA.dat](../inputs/rt/RefA.dat).
We work with the entire linearization at that reference. This lets the
finite solve use **different input and output rectangles**.

| System | Low input \(m<M,n<N\) | Columns | All possible output rows | Component weights \(H\) |
|---|---|---:|---:|---|
| Primary | \(58,174\) | 34,887 | 93,297 | \(20,60,6,25\) |
| Sharp | \(26,78\) | 2,925 | 17,355 | \(1,1\) |

The output rectangle is \(m<M+40,n<N+100\). All coarse convolutions
are supported there, regularized division and transport inversion only
lower the radial index, and the parameter column is supported on the
coarse grid. Include **every** allowed real and imaginary coordinate in
this output rectangle, placing the low coordinates first. Field numbers
in the code start at zero. In mathematical formulas below they start at
one. On the primary domain replace the real part of field 4 at \((1,0)\)
by a free real parameter, with no mode multiplier. On the range the
corresponding coordinate stays unchanged. The sharp domain has no
gauge replacement.

Normalize each field coordinate by
\(c_m c_n t^m R^n\) where \(c_0=1,c_{j>0}=2,t=65/64,R=5/4\).
After this identification the norm is the ordinary real 1-norm. The
component weights \(H\) are additional, on the **range only**. Write
\(U\) for either full preconditioned operator and \(U_L\) for its low
columns. Let \(X\) be a dyadic square matrix from low range to low domain,
and \(V=\operatorname{diag}(X,I)\). The low defect is the norm of
\(H(E-U_L X)H_L^{-1}\), with rectangular inclusion \(E\). On every other
input the defect reduces to the field term estimated in
[the exterior proof](rt_exterior.md). Taking the larger bound is exact
for the induced 1-norm. The proof of invertibility uses the finite
square structure of \(X\) and a right inverse defect strictly below one.

## Enclosing the rectangular operator

Set \(P=2^{48}\), \(\mu=722873400/2^{32}\). For a field input at
\((m,n)\), one row of the forcing at \((f,j)\) uses the translated
kernel at \((a,b)=(f-m,j-n)\). The [seven primary and three sharp
stencils](rt_exterior.md#source-for-one-column) include the primary
factor of two and have integer coefficients in units \(2^{-71}\).
The driver uses a separate table in [rt_residual.py](rt_residual.py).
It expands each complex part into a profile multiplied by \(t^aR^b\)
and rounded down in units \(1/P\). For \(a=0,b=-1-2l\) add
\(2\gamma\mu(-1)^l R^b\) rounded toward zero. The division coefficient
\(\gamma\) is given in the exterior proof. All input radial indices
are below 256, so the negative shifts stored suffice.

For \(n>0\) add the translate at \(j+n\) multiplied by \(R^{-2n}\).
For \(m>0\) add the analogous time translate at \(f+m\) multiplied
by \(t^{-2m}\), including its radial reflection. For imaginary input
subtract the time translate and multiply the result by \(i\). The
time-zero imaginary output vanishes by reality. This implements both
reflections without an erroneous doubling on the axes. Neither reflected
term contains a division contribution since its radial shift is positive
or its time shift is nonzero.

In units \(1/P\) the direct term has complex 1-error at most 3, two
floors and one division rounding. An individual stored real or imaginary
part has modulus below 4 in ordinary units. Each reflection multiplier
is rounded down with error at most \(1/P\), then the product is truncated
toward zero. The radial translate costs at most \(2+8+2=12\) error units.
The unscaled time translate including its radial reflection costs at
most \(2+12=14\). Its computed complex 1-norm is at most 16, so the time
scaling adds at most \(16+2\) units. The total is at most 47. We allow
64. All estimates concern the exponentially rescaled coefficients before
multiplying by the axis factors.

Let \(h=2\) in row 1 and \(h=1\) in the remaining rows. The triangular
system for the rescaled output is
\[
 (\mu(j+1)+if/2)v_j+
 R^{-h}(\mu(j+h-1)-if/2)v_{j+h}=w_j-R^{-h}w_{j+h}.
\]
Start with zero above the support and descend, using odd \(j\) in row 1.
Binary64 proposes the integers \(Pv_j\). The recurrence residual against
the stored forcing is checked on **every step** by clearing \(2^{32}\)
and \(5^h\) and summing both absolute integer parts. Let \(e/P\) be the
largest resulting bound. The exact forcing contributes at most
\(128/P\) further error. The propagation ratio in complex modulus is
at most \(4/5\) since \(j+h-1\le j+1\). At each later step the
reciprocal diagonal is at most \(1/(\mu(j+1))\) for the starting
index \(j\). The geometric sum and the conversion back to complex
1-norm cost at most \(\sqrt2/(1-4/5)<8\).

Multiply by \(c_fc_j/(c_mc_n)\le4\). The computed factors are powers of
two, and the identity is added exactly on the diagonal because there
the factor is one and the numerator after addition has at most 53 bits.
Thus every such column of the stored rectangular matrix \(A_0\) differs
from \(U_L\) by at most
\[
 \eta_0=4(M+40)\cdot4\cdot 8\,\frac{e+128}{\mu P}
               \sum_{l=1}^{N+100}\frac1l .
\]
The first 4 counts fields, including a harmless overestimate in the
sharp case. Here \(e=49\) in the primary and \(32\) in the sharp check.

In the primary case replace the gauge column completely by
\(J^{-1}(\dot J+G)\omega_A\). The derivative contribution before
inversion is \((j+1)v_j+2\sum_{l>j}l v_l\), with the appropriate
odd support for row 1. Use the same division formula and transport
solve in complex balls at 256 bits, then apply the full output weight.
Each stored real component is checked within \(2^{-44}\) of its target.
Allow \(\eta=\eta_0+8(M+40)(N+100)2^{-44}\) in the primary case and
\(\eta=\eta_0\) in the sharp case. No scalar column acts on high inputs.

## Integer right inverse check

The proposal is a floating point inverse of the low square part of
\(A_0\). Only a rounded integer candidate is used in the proof. No error
model for the factorization, inverse, or floating point matrix multiply is
needed. Put \(D=2^{50}\). Check \(DA_0\) has integral entries, choose row
shifts \(s_i\), and set
\[
 B_{il}=\operatorname{round}(D(A_0)_{il}/2^{s_i}),\qquad
 L_l=\sum_i H_i|D(A_0)_{il}-2^{s_i}B_{il}|.
\]
Ties go toward positive infinity. For candidate column \(j\), choose a
power \(p_j\), round its entries to \(Q_{lj}/2^{p_j}\), and take this
as the **definition** of \(X\). Put \(q_j=\sum_l|Q_{lj}|\).
There is no claim that this vector approximates any prescribed vector.
Require \(|B_{il}|\le2^{26}\) and \(0<q_j\le2^{26}\).

Form \(Y=BQ\) by signed integer accumulation over every nonzero entry,
with no numerical threshold. Each partial sum has modulus at most
\(2^{52}\). Define \(C=\lceil D\max_i H_i\,\eta\rceil\) and
\(d_j=D2^{p_j}H_j\). The tested defect column is bounded by
\[
 \frac{\sum_i H_i |2^{s_i}Y_{ij}-D2^{p_j}E_{ij}|}{d_j}
 +\frac{Cq_j+\sum_l L_l|Q_{lj}|}{d_j}.
\]
This follows by the triangle inequality applied first to \(U_L-A_0\)
and then to the row quantization. Both terms are rounded up separately
to multiples of \(2^{-40}\) and summed **in each column** before taking
the maximum. The norms of \(X\) and \(X H_L^{-1}\) use the same upward
rounding on \(q_j/2^{p_j}\) and \(q_j/(2^{p_j}H_j)\).
The [record](rt_inverse.json) includes the largest defect column, its
two costs and a digest of the four integer bounds for every column.
The high identity is charged separately in [full_inverse](rt_contraction.py).

## Arithmetic and reproduction

The native recurrence uses signed 64-bit stored values and signed
128-bit products. Its largest shifts have \(f<168,j<356\). Each scaled
forcing component is at most \(16P\), each proposed solution part has magnitude
at most \(2^{52}\) in integer units, and the cleared recurrence products
and sums are below \(2^{105}\). Residual parts are checked below
\(2^{58}\) before narrowing. The profile scaling products are below
\(2^{103}\). All matrix byte offsets use the checked dimensions and
64-bit indexing for the large arrays.

The product code checks at most 160,000 rows and 80,000 columns, weights
in \([1,100]\), \(0\le s_i\le35\), \(14\le p_j\le33\) and
\(|D(A_0)_{il}|\le2^{58}\). Rounding loses at most \(2^{34}\) units
per entry, so \(L_l<2^{59}\). The second numerator is below \(2^{87}\)
using \(C<D\), and the first below \(2^{113}\) using the dot product
bound. All subsequent sums and ceilings fit signed 128 bits. The
denominators are divisible by \(2^{40}\). Native calls assume standard
contiguous NumPy storage, binary64, little-endian 32-bit int and 64-bit
integer data, C++20 signed shifts and the compiler's signed 128-bit integer
extension. The ball comparisons use python-flint.

Run from the repository root with a 64-bit Python, NumPy, SciPy, python-flint,
and clang++.

~~~sh
.venv/bin/python -B output/verification/reduced/rt_inverse.py --check
.venv/bin/python -B output/verification/reduced/rt_inverse.py --workers 16
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_rt_inverse.py
~~~

The first command authenticates the stored summaries and joins them to
the exterior certificate. The second generates and verifies new candidates
using the saved exterior parameters. The dense primary matrices require
about 26 GB and 10 GB respectively, plus temporary storage and the integer
sparse columns. Allow at least 64 GB of available RAM. The [combined
rebuild](rt_proof.md) regenerates the exterior bounds too. A different
floating point proposal can yield different certified bounds. Test the
inequalities again in that case. The archives do not contain the dense
candidate matrices.
