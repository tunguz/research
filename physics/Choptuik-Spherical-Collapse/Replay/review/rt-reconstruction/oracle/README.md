# Exact independent check of the finite operators

[Direct oracle](direct.py) · [All-column comparison](full.py) ·
[Primary result](primary.json) · [Sharp result](sharp.json) ·
[Algebra and fault controls](controls.json) · [Native product controls](products.json)

The mathematical input to this calculation is [RefA.dat](../../../output/verification/inputs/rt/RefA.dat)
and the equations in [Stage 1](../../../paper/four_stage_review/echo.tex).
The test reads the new operator and budget files as claims. It generates
its own coordinate order, forcing and exact answer using only Python's
standard library. No inversion program, derivative table, saved certificate,
floating-point result or precomputed polynomial kernel supplies a reference value.
The separate finite inverse and exterior calculations are still needed to
bound the full inverse. This check certifies the finite operator enclosures
used as inputs to the inverse product.

## Coverage

| System | Input columns | Real rows per column | Entries compared |
|---|---:|---:|---:|
| Primary | 34,887 | 93,297 | 3,254,852,439 |
| Sharp | 2,925 | 17,355 | 50,763,375 |

**PASS_ALL_DIRECT** for all 37,812 columns. Over all 3,305,615,814
coordinates the maximum absolute entry error was below
\(2.350\,10^{-14}\) in the primary system and \(2.178\,10^{-14}\)
in the sharp system. The largest weighted column errors were below
\(3.007\,10^{-9}\) and \(3.023\,10^{-11}\), respectively.
The worst ratios of an independently computed weighted error to its
individual budget were below 5.382% and 3.771%. These ratios concern
operator construction only. Quantizing and multiplying a proposed
inverse introduces separate costs.

For either cut \(M,N\), take every allowed coordinate in
\(0\le m<M,\ 0\le n<N\). The low output indices come first, followed
by the remaining ones in \(s<M+40,\ j<N+100\). Each group is in
lexicographic order by field, time, radius and real before imaginary.
The primary real input at \((4,1,0)\) is the scalar parameter. Its
output index remains an ordinary field coordinate. Zero time modes have
no imaginary coordinate. The coarse fields have time degree at most
40 and radial degree at most 100. Products add degrees, while division
by the radius and the triangular solve cannot increase them. Thus all
other output rows are exactly zero.

## Independent assembly in ordinary Chebyshev coefficients

Let \(c_k=2-\delta_{k0}\), \(t=65/64\), \(R=5/4\),
\(\nu=90359175/2^{29}\), and \(W_{mn}=c_mc_nt^mR^n\).
One coarse row at signed frequency \(a\) has coefficient
\(c_k\omega_{a,k}\) of \(T_k\), with conjugation for negative
frequency. This convention uses the ordinary coefficients of the
Chebyshev polynomials throughout transport. For a real basis input
place \(c_nT_n\) at \(m\) and, if positive, at \(-m\) too.
An imaginary input places \(ic_n T_n\) at \(m\) and
\(-ic_n T_n\) at \(-m\).

For the primary forcing the program evaluates the unreduced quadratic
part of the two signed \(\Omega^\sigma\) equations. It uses
\(B_\sigma=c-\sigma b\), \(C_\sigma=e-\sigma d\),
\(F_\sigma=g-\sigma f\), takes half the first-row difference,
and selects the other three plus rows. Write \(P\) for this map.
For each basis sector pair \(v,w\) the derivative multiplier is
\(P(v+w)-P(v)-P(w)\). For the sharp system the code instead
evaluates the displayed bilinear constraint on the ordered pair.
The two polarities and doubled diagonal contributions are thereby
fixed before reading any matrix entry. With the table in units
\(2^{-70}\), a multiplier in half-units, and the identity

\[
 T_k T_n=\tfrac12(T_{k+n}+T_{|k-n|}),
\]

all forcing entries are integral in units of \(2^{-72}\). Both
terms are added even when their degrees coincide. Only nonnegative
output time frequencies are kept. The time axis must be real.

The division terms use polynomial long division. For \(d>1\)
odd, a leading term \(aT_d\) contributes \(2aT_{d-1}\) to
the quotient and \(-aT_{d-2}\) to the remaining numerator.
At \(d=1\), the quotient is the constant \(a\). These rules follow
from \(2\xi T_k=T_{k+1}+T_{k-1}\) for \(k>0\).
The input numerators are \((0,a+2c,-a,2g)\) or \((0,z)\),
multiplied by \(\nu\) for field columns. In the scalar column apply
the primary division to the background itself and add
\(((1+\xi)\partial_\xi+1)\omega_A\), with the prescribed odd
projection in row one. There is no scalar identity term.

## Direct solve without differencing the equations

The Chebyshev derivative identity \(T'_k=kU_{k-1}\) gives

\[
 [(1+\xi)\partial_\xi+1] T_k
   =(k+1)T_k+k\sum_{0\le j<k}c_jT_j .
\]

Indeed \(U_{k-1}\) has coefficients \(c_j\) of parity opposite
to \(k\) below \(k\), and multiplying it by \(\xi\) supplies the
other parity with top coefficient one. In row one keep only odd degrees.
At output time \(s\), let \(f_j\) be the resulting integral forcing
and \(y_j\) the solution in the same units. Set
\(A=90359175,\ B=2^{29}\), \(b=sB/2\), \(p=(j+1)A\).
Back substitution in the original triangular system gives

\[
 y_j=\frac{B f_j-Ac_j\sum_{k>j} k y_k}{p+ib}.
\]

The sum is over retained degrees. For a suffix stored as \(S/d\),
form the Gaussian integer

\[
 v=(p-ib)(Bdf_j-Ac_jS),\quad
 e=(p^2+b^2)d,\quad y_j=v/e.
\]

Update the suffix to \(((p^2+b^2)S+jv)/e\).
The initial suffix is zero with denominator one. This induction
has only integer multiplications and additions and a strictly positive
denominator. It neither scales the recurrence by \(R\) nor rounds
any intermediate solution.

For an ordinary input the normalized transport entry is

\[
  \frac{W_{sj}y_j}{c_j W_{mn}2^{72}}.
\]

For the scalar use \(W_{mn}=1\). Extract the real or imaginary
part as indicated by the output index. Add the identity for field
columns. The direct comparison subtracts that identity from the
candidate to keep the solve unchanged.

## Comparing a complete column

Suppose the finite builder offers integers \(a_{k\ell}\) and budget
\(\eta_\ell\), both in units of \(2^{-50}\). For each exact real
coordinate \(u_{k\ell}\) form

\[
 e_{k\ell}=\left\lceil
 2^{40}|2^{50}u_{k\ell}-a_{k\ell}|
 \right\rceil,\qquad
 E_\ell=\sum_k H_k e_{k\ell}.
\]

The code uses a positive integer denominator and upward Euclidean
division. Each emitted coordinate is unique because the forcing is
collected by row and frequency before descending once through each
degree, with one real and at most one imaginary component. The routine
clears each processed candidate entry. Every remaining nonzero integer
therefore contributes its entire discrepancy against zero. The test
requires \(E_\ell\le 2^{40}\eta_\ell\) for **each** column. Consequently

\[
 \sum_k H_k|u_{k\ell}-2^{-50}a_{k\ell}|
 \le 2^{-90}E_\ell\le2^{-50}\eta_\ell .
\]

The [primary](primary.jsonl.xz) and [sharp](sharp.jsonl.xz) compressed
ledgers give one JSON array per line, in zero-based column order,
with entries \(\ell,E_\ell,\max_k e_{k\ell},\eta_\ell\). The result
files hash the decompressed bytes, the operator and its budget. Each
matrix column is hashed as read by its worker and checked again in a
separate sequential pass forming the matrix digest. The driver verifies
each index appears exactly once.

## Reproduction and limits

Run these commands after building the finite operators. The default
working directory is tmp/rt-reconstruction. Pass the same working
directory to the first two commands if using a different build.

~~~sh
.venv/bin/python -B review/rt-reconstruction/oracle/full.py --jobs 22
.venv/bin/python -B review/rt-reconstruction/oracle/controls.py
.venv/bin/python -B review/rt-reconstruction/oracle/products.py
~~~

The first command computes the exact comparison from scratch, then
compares the full ledgers and result files. To issue separate artifacts
use the options --write and --output with an existing empty directory.
The faster direct.py entry point only exercises a sample and is excluded
from the full coverage counts.

[Algebra controls](controls.py) verify the two primary polarizations on
all sector pairs, check polynomial identities as monomial arrays through
degree 273, and substitute six synthetic rational lines back into all
their equations. Nine corruptions covering the two systems include a
dropped parameter, a sign reversal, a halved axis, omitted high rows and
loss of a required enclosure budget. All are applied in memory.

[Product controls](products.py) separately test the native product code
in [certify.cpp](../finite/certify.cpp) against unbounded Python row
sums. A temporary wrapper replaces its command-line entry point and
turns the abort into an exception. In optimized and UBSan builds it
checks 100 products, including both tie signs and the signed lift limit,
and 11 guard refusals. These synthetic tests do not replace the actual
candidate checks.

The exact rational comparison assumes Python integer and fraction
semantics, the input conventions, and a little-endian machine with
eight-byte signed array words. It does not assume a floating-point error
bound or any numerical library. The synthetic native controls additionally
require a C++20 compiler. A complete analytic proof of the transport model,
the infinite complement and the nonlinear contraction remain separate
obligations.
