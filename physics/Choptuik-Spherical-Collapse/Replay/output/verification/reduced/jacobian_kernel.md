# Every signed Jacobian in the positive-family calculation

[Independent implementation](jacobian_kernel.cpp) · [Capture and comparison](jacobian_kernel.py) ·
[Results](jacobian_kernel.json) · [Tests](../../../tests/test_reduced_jacobian_kernel.py)

This check starts with eight constrained field intervals per radial cell.
It ends with a nonnegative matrix bounding the two signed source
variations. It includes the tangent arithmetic used to transport a base
solution and a first variation simultaneously. It does not establish the
field intervals or the propagation of an error vector by that matrix.

The source of the original expressions is
[the signed kernel](../../../plan/centre_cone/bondi_stage4_ray_signed.cpp).
The [earlier audit](../audit/signed/kernel.md) derived these expressions
and sampled the arithmetic with rationals. Here the second implementation
uses the reverse rounding direction, different interval storage, a sign
partition for products, and one history per source and channel in an
output-row traversal. The numerical comparison covers every entry,
including the unused upper triangles, first cell and both diagonal blocks.

## Captured streams

The two directed calculations agreed entry by entry on **148,517 matrices**.
This includes 82,078,393,344 entries on or below the four block diagonals.
The SHA-256 values for both the inputs and matrices matched the separate
[propagation replay](transport_kernel.py) on all 291 streams.
Each grid with \(n\) cells has
\(4n^2\) entries, of which \(2n(n+1)\) are on or below the diagonals of
the four blocks. The other entries must be zero.

| Input | Streams | Cells | Matrices | All entries |
|---|---:|---:|---:|---:|
| Dual trajectory | 1 | 512 | 129 | 135,266,304 |
| Homogeneous weight | 1 | 1,024 | 1,032 | 4,328,521,728 |
| Forced shape | 1 | 1,024 | 1,032 | 4,328,521,728 |
| Scaled cut | 1 | 1,024 | 516 | 2,164,260,864 |
| Clock prefixes | 47 | 512 | 22,560 | 23,655,874,560 |
| Clock suffix bins | 240 | 512 | 123,248 | 129,234,894,848 |
| Total | 291 | | 148,517 | 163,847,340,032 |

There were 344 rejected attempts in addition to the 122,904 accepted
suffix steps. Across each group's eight bins there were 48 retries in
each of groups 37 and 41 through 45, and 56 in group 46.
All 47 terminal arrays and their metadata matched the original records.

## Fixed-label calculation

Use the [fixed-label equations](../../../plan/centre_cone/bondi_stage4_ray_labels.md).
Let \(z=\delta\log L\), \(m=\delta M\), with primes denoting label
derivatives. Write
\[
 R=\int_0^y L,\qquad W=M/L,\quad U=W/L,\quad
 Y=R^{-1}\int_0^y W,\quad N=R^{-2}\int_0^y RW,
\]
\[
 g=\exp\left(2\int_0^y RLN^2\right),\quad
 \bar g=R^{-1}\int_0^y Lg,\quad d=(g-\bar g)/R,\quad J=d/R.
\]
The eight inputs in order are \(L,N,g,R,J,Y,U,\bar g\).
The source pair is \((-cd,cL^2F)\) for \(c=L(0)\) and
\(F=NR(2gN^2-3J)\). The separate term \(-M\) is in the propagator.

Take the variation at fixed \(y\). In the following formulas a row
at \((y,s)\) acts on \((z(s),m(s))\) and is integrated over \(0\le s\le y\).
Set \(r_s=(L(s),0)\), the row for \(\delta R\), and
\(\rho=R(s)/R(y)\). Direct variation of the numerator of \(N\) gives
\[
 \int_0^y \Big\{L(s)z(s)[R(y)Y(y)-R(s)Y(s)]
         + R(s)[m(s)/L(s)-W(s)z(s)]\Big\}\,ds .
\]
Dividing by \(R\) and paying the variation of \(R^{-2}\) yields the row
for \(R\delta N\),
\[
 V=\left((Y-2N-\rho(Y(s)+U(s)))L(s),\ \rho/L(s)\right).
\]

For \(h=\delta\log g-2RN^2\delta R\), use
\(N'=L(U-2N)/R\), \(\delta R'=Lz\). Differentiation gives
\(h'=4LN[R\delta N-(U-2N)\delta R]\). Thus
\[
 A=4LN[V-(U-2N)r_s],\quad H=\int_s^y A(x,s)\,dx,\qquad
 B=R(y)^{-2}\int_s^y A(x,s)R(x)\bar g(x)\,dx
\]
are the rows for \(h'\), \(h\), and \(R^{-2}\int_0^y R\bar g h'\).
In \(A\)'s first component, cancel the two \(2N\) terms before evaluating
an interval. This retains the signed difference \(Y-U\).

A short way to vary the mean is to integrate by parts twice.
Since \(g'=2RLN^2g\),
\[
 \delta(R\bar g)=\int_0^y Lg h+\int_0^y (g\,\delta R)'
   =R\bar g h-\int_0^y R\bar g h'+g\,\delta R .
\]
Consequently \(\delta\bar g=\bar g h-R^{-1}\int_0^y R\bar g h'+d\,\delta R\).
Writing \(b=gN^2\), the quotient and product rules give the rows for
\(\delta d,\delta F\),
\[
 D=dH+B+2(b-J)r_s,\qquad
 P=(6b-3J)V+FH-3NB+
      \big[2Nb(1+2R^2N^2)-6N(b-J)\big]r_s.
\]
Multiply them by \(-c,cL^2\) respectively. The remaining point terms are
\(-cd\,z(0)\) and \(cL^2F[z(0)+2z(y)]\).

There is no loss of differentiability from the radius quotients at
the center. With \(A_j f(y)=\int_0^1 v^j f(vy)\,dv\) and \(K=A_0L>0\),
one has \(R=yK\), \(Y=A_0W/K\), \(N=A_1(KW)/K^2\), and
\(J=2A_2(K^2LN^2g)/K^3\). The last identity follows by integrating
\((R(g-\bar g))'=Rg'\). These are smooth operations on continuous
functions with positive density. This also justifies the mixed
derivative in the tangent case.

## Histories and cell boundaries

Let \(s\) belong to closed cell \(j\) of width \(\Delta=1/n\).
For each output cell \(i\ge j\) use the following history invariant.
Before processing \(i\), the two stored intervals enclose the integrals
of \(A(x,s)\) and \(A(x,s)R(x)\bar g(x)\) from \(s\) to the left edge
of \(i\). On the diagonal these histories start at zero.

* Multiplying the integrand by \(\Delta\) encloses a full cell integral.
  Adjoining zero to that interval encloses every partial integral by
  averaging. Add a partial cell to the histories for the present output.
* For future outputs append this same partial interval on \(i=j\).
  For \(i>j\) append a full interval. This maintains the invariant
  separately in both channels, even when signs change.
* For \(i>0\) multiply the second sum by the positive reciprocal radius
  twice. For \(i=j=0\), replace this division by
  \[
    B=\int_s^y \frac{x}{y^2}
      \frac{A(x,s)K(x)\bar g(x)}{K(y)^2}\,dx,\qquad
    0\le\int_s^y x/y^2\,dx\le\tfrac12 .
  \]
  The first-cell \(L\) interval contains both averages \(K\).
  At the point \(y=0\) both source variations vanish.
* Multiply the source rows by \(\Delta\) for the outer integral and
  take absolute bounds. For \(i=j\) a full width is safe. For \(i<j\)
  these entries vanish. All cells are closed, with any double-counted
  endpoints of measure zero.
* Add the center and local costs without a mesh factor in columns
  \(0\) and \(i\) of the log-density block. In the first scalar row
  both additions act on column zero.

This proves a majorant acting on cell suprema. The same matrix bounds
a difference of two sources when the supplied intervals are valid
on the entire connecting segment.

## Tangent lift and radius cap

For \(a=a_0+\varepsilon a_1\) with \(\varepsilon^2=0\), the interval
contains \(a_0\pm a_1\) and its norm bounds
\(|a_0|+|a_1|\). Use the sum norm for each input perturbation.
A product of equal-sign endpoints contains an extra \(a_1b_1\).
Pay both signs of \(\operatorname{rad}(a)\operatorname{rad}(b)\).
For \(a\) with positive interval lower bound \(l\), the tangent inverse
at either sign is
\[
 \frac1{a_0}\mp\frac{a_1}{a_0^2}
 =\frac1{a_0\pm a_1}
   -\frac{a_1^2}{a_0^2(a_0\pm a_1)} .
\]
Decrease the lower endpoint by \(\operatorname{rad}(a)^2/l^3\).
The positive integral weights and the first-cell estimate work for
both endpoint signs.

For the tangent cap the checker requires \(L_{\rm hi}\le2 L_{\rm lo}\)
in each cell. Then \(|L_1|\le L_0/2\). Let \(\alpha,\beta\) be the
ratios of integrals of \(L_1\) to those of \(L_0\) on \([0,s]\) and
\([s,y]\). For \(0<s<y\) the quotient rule gives
\[
 \rho_1=\rho_0(1-\rho_0)(\alpha-\beta),\qquad
 \rho_0^2\le\rho_0\pm\rho_1\le1-(1-\rho_0)^2 .
\]
At \(s=0,y\) use the exact endpoint ratios. The checked upper cap
\(129/128\) in the tangent run therefore has spare room. The ordinary
cap is 1. These caps require the constraint \(R=\int L\) for the
underlying fields.

## Directed arithmetic

The checker uses binary64 lower and upper endpoints with downward
rounding. For an upper product use \(-\mathrm{rd}((-a)b)\) and for
an upper sum \(-\mathrm{rd}((-a)-b)\). All negations are exact.
A nonnegative interval times either endpoint of another interval
attains its extremum at the nearer or farther nonnegative endpoint
according to that endpoint's sign. The same rule with reversed signs
covers a nonpositive factor. Only two crossing factors need the minimum
of the two opposite-sign products and maximum of the two equal-sign
products. The code implements these cases explicitly.

A downward value of \((l-u)/2\) bounds the negative radius from below.
Multiplying it by the negation of the other negative radius gives a
lower bound for the negative tangent correction. For an inverse,
multiply the negative square estimate three times by an upper value
of \(1/l\), preserving the lower bound. Apply these negative costs at
both endpoints for products and at the lower endpoint for inverses.
The interval width zero of the real constants avoids any tangent cost.

Both native routines require strict IEEE arithmetic, correctly rounded
division, gradual underflow and a compiler respecting the requested
environment without reassociation or contraction. The independent
routine probes rounding and subnormal arithmetic, rejects invalid,
overflow or division-by-zero exceptions and restores the environment.
The [guarded production run](../audit/signed/kernel_guard.cpp) uses
upward rounding and a negative lower endpoint representation. The
checker compares all entries numerically against that guarded call.
SHA-256 binds both the raw fields and the independently assembled
matrices to the live transport calls, in order. These stream joins
assume collision resistance. The entrywise comparison with the
guarded kernel itself uses no digest.

## Live data and reproduction

Run from the repository root with the same original proposal trees,
error tables and archived logs as in [the reduced replay](replay.md).
The default run writes about 10 GB of field streams under
`tmp/reduced-jacobian-kernel`. It leaves the original tables and
transport outputs in place.

~~~sh
.venv/bin/python -B output/verification/reduced/jacobian_kernel.py --workers 8 --write
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_jacobian_kernel.py
~~~

The four launch streams are [dual](../../../plan/centre_cone/bondi_stage4_shape_dual.py),
[weight](../../../plan/centre_cone/bondi_stage4_shape_weight.py),
[shape](../../../plan/centre_cone/bondi_stage4_shape_transport.py)
and [cut](../../../plan/centre_cone/bondi_stage4_scaled_cut_transport.py).
Each recomputes and authenticates its output. The weight run uses only the
final polygonal weight. The shape run checks the same sequence of fields
and matrices in its forced comparison. The dual and cut comparisons
reuse each matrix on several right-hand sides. Each construction counts
once. All four output files or arrays are checked against the pinned
launch digests. In particular the new dual field array agrees with the
one used in the subsequent forced run.

For the [clock comparison](../../../plan/centre_cone/bondi_stage4_clock_transport.py)
the checker executes every prefix and hands its returned state to each
of its own suffix bins. It compares each entire terminal array with
its stored counterpart and requires equality of the metadata and hashes.
A suffix with an adaptive radius starts at \(2^{-18}\) and doubles at
most eight times over its whole run. The caller constructs a new matrix
on each rejected attempt. All of those calls are also checked.

Each stream is recorded as contiguous little-endian doubles in
`<task>.fields`, shaped as (calls, 8, 2, cells) with lower then upper
endpoints. Prefix names use `prefix-<group>` and suffix names use
`suffix-<group>-<bin>`, both zero-based. Matrix hashes consume
the complete row-major binary64 matrices once per call, in order.
A separate run with `--reuse` reconstructs all the matrices from the
captured fields, conditional on that capture and its recorded endpoint
checks. The `--check` option only checks the saved report for consistency.

The recorded run overlapped the two passes. It called
`capture_clocks(9)` and `capture_launch(key, 1)` for the four keys,
then `replay(list(expected()), 8, wait=1800)` and `finish(tasks)` on the
returned dictionary. A replay worker can start as soon as its field
stream closes. No report is accepted until all 47 clock results and all
four launch results have been checked.

The tests compare against independent rational bounds and a direct
smooth-profile differentiation with mixed derivatives. Additional
tests reject a one-step change in a matrix entry, a missing stream,
unsupported retries, malformed intervals, a zero radial divisor,
overflow and a tangent box too wide for the independent cap.
