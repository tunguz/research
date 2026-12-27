# Finite columns with all output modes retained

[Column construction](matrix.py) · [Native recurrence](matrix.cpp) · [Proposal](propose.py) · [Error enclosures](check.py) · [Integer products](dot.cpp) · [Certificate](certificate.json)

The operators \(U,U^\sharp\), coordinate weights and gauge are defined in
[the contraction proof](../contraction.md). We work on real coordinates,
absorbing their basic weights \(w_{mn}=c_m c_n t^m R^n\) into the
coordinates. The domain scalar has weight one. The separate component
weights \(H\) act on the range when testing the right inverse.

| System | Input cut \(m<M,n<N\) | \(H\) | Columns | Output rows | Upper bound for low defect |
|---|---|---|---:|---:|---:|
| Primary | 58, 174 | 20, 60, 6, 25 | 34,887 | 93,297 | .457806 |
| Sharp | 26, 78 | 1, 1 | 2,925 | 17,355 | .513380 |

Outputs obey \(m<M+40,n<N+100\). This follows from the support of
the coarse table, frequency addition and the fact that division,
transport inversion and the radial derivative in the scalar column
only decrease or preserve the radial degree. Both axes are included.
The low range comes first in the output order, followed by all remaining
rows. Within each part sort by field, time, radius and real part before
imaginary. A column at positive time frequency has two real choices.
The primary domain replaces exactly the real coordinate at field four,
time one, radius zero by the parameter. Its range counterpart stays.
This gives a square low block even though the full calculation is rectangular.

## From the equations to columns

For a field input \((m,n)\), let \(C_{a,b}\) be the kernel of one
row of the derivative \(2B(\omega_A,\cdot)\), or the corresponding
sharp bilinear term \(B^\sharp(\omega_A,\cdot)\), for that input
sector. See [the explicit polynomials](../exterior/README.md).
The driver uses twice the multipliers on integer table coefficients
and hence units \(2^{-71}\). It checks symmetry in the primary inputs.
The proof join compares both implementations of the stencils with
the polarizations of the equations. Use even radial reflection,
time conjugation and zero extension. At output \((f,j)\) start from
\[
 P_\pm=C_{f\mp m,j-n}+\mathbf1_{n>0} C_{f\mp m,j+n}.
\]
Use \(P_++\mathbf1_{m>0}P_-\) for a real input and \(P_+-P_-\)
for an imaginary one. For \(f=m\) and positive odd \(n-j\), add
\(2\mu_A\gamma(-1)^{(n-j-1)/2}\), where \(\gamma\) is the signed
coefficient in the row of the division numerator. Finally multiply
the imaginary case by \(i\). This accounts for both signed time
partners, including any overlap at zero. Denote each resulting
integer part by \(z\).

Use \(S=2^{48}\) and the exact integer
\(W=\lfloor S t^{f-m}R^{j-n}\rfloor\). The scaled forcing is
approximated by \(\widehat w_j=\lfloor zW/2^{71}\rfloor\)
componentwise. The error relative to the true scaled value is at
most \(b+1\) in each part, where \(b\) is the column maximum of
\(\lfloor |z|/2^{71}\rfloor+1\). The code implements signed floor
also for negative numerators. Multiplicities are applied later.

For fixed \(f\) put \(h=2\) on the first row and 1 on the others,
\(\sigma=R^{-h}\), \(D_j=\mu_A(j+1)+if/2\) and
\(E_j=\mu_A(j+h-1)-if/2\). The first row uses just odd \(j\).
The exact scaled solution satisfies
\[
 D_j v_j+\sigma E_jv_{j+h}=w_j-\sigma w_{j+h}.
\]
Start with zero above \(n+100\). Each approximate Gaussian integer
is tested by substituting it back, clearing \(5^h 2^{32}\), and
evaluating the residual in the complex 1-norm entirely with integers.
The largest floor of that norm plus one, plus \(4b\), is saved as
the column loss. The checker adds **four more units**. This pays
for both forcing errors in both parts since \(2(1+\sigma)(b+1)
\le 4b+4\).

In complex modulus the propagation factor is at most \(\sigma\),
since \(|E_j|\le |D_j|\). In the descending recurrence every
preceding denominator is at least \(\max(\mu_A(j+1), f/2)\).
Convert the sum of the geometric series to complex 1-norm once,
using \(\sqrt2/(1-4/5)<8\). Before axis multiplicities the combined
real and imaginary error at each node, in physical units, is at most
\[
 \frac{8(\mathrm{loss}+4)}{S\max(\mu_A(j+1),f/2)}.
\]
Multiply by \(c_f c_j/(c_m c_n)\le4\).
With \(D=4S=2^{50}\), the integer proposal times four times this
multiplicity ratio is integral. Add \(D\) on the identity coordinate.
The checker sums upward-rounded bounds in units of \(1/D\), weighted
by \(H\), counting both parts together once per complex node. It
overestimates by including even zero lines.

For the scalar column form \((\dot J+G)\omega_A\) directly using
the diagonal \(j+1\), suffix sums of \(2k\,\omega_{A,k}\) for
\(k>j\) in the row, and the alternating division formula. Solve the
original triangular equation by rational complex arithmetic. Each
substitution is checked. Apply \(w_{fj}\) at the output and round
to the nearest integer in the same units \(1/D\), charging one unit
per real coordinate. This column has no identity term.

Thus the integer matrix \(A\) and the vector of error budgets
\(\eta\) satisfy, for every low domain coordinate \(\ell\),
\[
 \|H(U e_\ell-A_{\cdot\ell}/D)\|_1\le\eta_\ell/D
\]
in normalized coordinates, and likewise for the sharp operator.

## Testing the proposal

LAPACK supplies a proposal from the square low block. Its rounded
columns \(X_{\ell j}=q_{\ell j}/2^{p_j}\) are arbitrary candidates
for the proof. For efficiency choose a second integer matrix
\(B_{k\ell}=\lfloor(A_{k\ell}+2^{22})/2^{23}\rfloor\).
Omit zeros in this matrix and charge **all** changes by
\[
 e_\ell=\sum_k H_k |A_{k\ell}-2^{23}B_{k\ell}|.
\]
The exact sparse products \(Y=Bq\) include every output row.
For \(E\) the inclusion of the low range into all rows, set
\[
 d_j=
 \left\lceil\frac{\sum_k H_k|Y_{kj}-2^{27+p_j}E_{kj}|}{2^{27+p_j}H_j}\right\rceil_*
 +\left\lceil\frac{\sum_\ell e_\ell|q_{\ell j}|}{2^{50+p_j}H_j}\right\rceil_*
 +\left\lceil\frac{\sum_\ell \eta_\ell|q_{\ell j}|}{2^{50+p_j}H_j}\right\rceil_* ,
\]
where \(\lceil x\rceil_*=2^{-40}\lceil 2^{40}x\rceil\).
The triangle inequality bounds the normalized column of
\(H(E-UX)H^{-1}\) by \(d_j\). The two runs accumulate 2,061,742,285,474
and 27,259,647,414 nonzero products respectively.

Each of [primary.xz](primary.xz) and [sharp.xz](sharp.xz) expands to
six little-endian signed 64-bit integers per low column. The first
three are the terms of \(2^{40}d_j\). The next two are the upward
rounded normalized and raw column 1-norms of \(X\) on the same
lattice. The final integer counts nonzero products. The join rechecks
the column order, hashes, maxima, norm relations and paired inverse
bound. To regenerate the individual entries use [fresh.py](fresh.py).

## Integer ranges and implementation assumptions

The driver checks little-endian order and the array layouts. The native
interface assumes the host representation of 32-bit indices, 64-bit
integers, matching ctypes and C++ pointers, and packed low and high
words of signed 128-bit inputs. The checked coarse bytes and small
stencils imply ample space in 128 bits before scaling. Scaled products
are checked for overflow. The source parts satisfy
\(|z|<32\cdot2^{71}, |\widehat w_j|<2^{55}\).
Proposals have magnitude at most \(2^{56}\) per part. With
\(j\le291,f\le103\), and \(5^h\le25\), the forcing combination
before multiplication by \(2^{32}\) is below \(2^{61}\), and
the cleared recurrence terms and residuals are below \(2^{104}\).
The residual quotient is checked below 10,000 before narrowing.
The maximum axis multiplier is 16. The arrays are filled by disjoint
columns with separate native threads.

For the product test there are at most 40,000 columns and fewer
than 110,000 rows, \(H_k\le64\), \(|A_{k\ell}|<16D\),
\(\eta_\ell<D\), \(|B_{k\ell}|<2^{31}\), \(16\le p_j\le34\).
The rounding cost \(e_\ell\) is below \(2^{46}\) since a single
rounding moves at most \(2^{22}\). Even before checking the mass,
the sum of 32-bit magnitudes is below \(2^{47}\), so the two
error sums fit in signed 128 bits. Require \(0<\sum|q_{\ell j}|<2^{31}\)
before the first product. Every partial dot product then has absolute
value below \(2^{62}\). After subtracting the identity the weighted
sum is below \(2^{86}\), and the rounding and enclosure numerators
are below \(2^{77}\) and \(2^{81}\). The final left shifts by 40
and ceiling additions fit in signed 128 bits. C++20 signed right
shift implements downward division by a power of two.

From the repository root run

~~~sh
.venv/bin/python -B review/rt-independent/inverse/fresh.py --workers 20
.venv/bin/python -B -m pytest -q -p no:cacheprovider review/rt-independent/inverse
.venv/bin/python -B review/rt-independent/inverse/test_inverse.py
~~~

The last command optionally builds full matrices and checks selected
lines against direct unscaled rational elimination. It needs about
30 GiB of scratch space. The pytest controls use smaller matrices,
a synthetic scalar column, a direct Python product and an excessive
proposal mass. Only the first command is needed for the finite proof.
