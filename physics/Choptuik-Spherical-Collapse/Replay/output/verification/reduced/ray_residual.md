# Positive ray residuals from the seven integer fields

The [record](ray_residual.json) concerns the continuum inequalities used
by the reduced **positive** family. Its inputs are the integer proposals,
the launch profiles and the allowances against which the bounds must be
compared. It uses neither the older [independent ratios](../audit/signed/residual.md)
nor the null outcomes. It does use the same FLINT integer arithmetic
library as other parts of the project.

| Part | Active boxes | Nine-node occurrences | Bounds including the two joins |
|---|---:|---:|---:|
| First cut | 129 | 1,161 | 1,161 |
| Three common prefixes | 720 | 6,480 | 6,480 |
| Variable clocks | 6,007 | 54,063 | 54,063 |
| Total | 6,856 | 61,704 | 61,704 |

The last two columns agree because there are nine nodes and seven
residuals plus two jumps. A box includes all real time, radius and phase
values in its closed intervals. The final 32 slabs of a historical prefix
are outside the comparison. Of 6,423 archived clock rows, 416 are coarse
rows superseded by child patches. Their polynomial nodes still occur
in the child patches. The original coarse *allowances* on those 416
rows need never hold. At a seam both closed intervals are checked.

The maxima as fractions of their own ordinary allowances, rounded
upward, are .914643552 on the cut, .697714286 on the prefixes and
.697733822 on the clocks. These figures exclude the additional
divided checks in §4. The nine-node pass reads 60,808 distinct packets.

The [compact ledger](ray_bounds.ndjson.gz) contains one line per box.
Each line is a pair consisting of the key
`[arc, group, patches, patch, zero-based time index]` and the nine
integer ceilings of the ratios in parts per billion. The order is
`K, W, N, G, D, L, M, jump_L, jump_M`. For a zero allowance a zero
price is required and recorded as zero. The ledger is bound to the
[summary](ray_residual.json) by the SHA-256 of the uncompressed lines.
The summarizer verifies key order, coverage, every ratio and the first
location of each maximum. The archived summary also identifies the
larger intermediate file of exact nodal bounds. The compact ledger
can be inspected without the proposal trees.

## 1. Which residuals enter the comparison

In the conventions of the [signed proof](signed_transfer.md), write
\(t\in[-1,1]\) for normalized time, \(y\in[0,1]\) for current label
and \(x\in[-1,1]\) for local amplitude. The slab duration is \(h\beta(x)\).
Write \(A_i v=\int_0^1 s^i v(sy)\,ds\),
\(D=2(h\beta)^{-1}\partial_t+(y-1)\partial_y\),
\(c=l(0),\ F=(yk)_y,\ S=2ykgn^2\). The axis evaluation in \(c\)
leaves both time and amplitude free. Lowercase letters denote proposals.

The seven prices must enclose
\[
 k-A_0l,\quad lw-m,\quad k^2 n-A_1(kw),\quad
 g-1-2y^2 A_1(k n^2 l g),\quad k^2 d-2y A_2(k^2 lgn^2),
 \quad Dl+cld,\quad Dm+m-cl^2n(S-3d).
\]
For the first five, at a node one may instead bound
\[
 F-l,\quad lw-m,\quad
 \tfrac12 k(ky n_y+2Fn-w),\quad
 g_y-lS\ \text{and}\ g(0)-1,\quad
 \tfrac12 k(ky d_y+2Fd-lS).
\]
Add the two metric costs. Indeed \(A_0(yv)'=v\) and
\(A_1(2v+yv')=v\), by the fundamental theorem along the radial
segment. The factors of one half come from \(\|A_1\|\le1/2\).
For the lapse integrate from the axis, including its integration
constant. These identities hold at zero by continuity. The resulting
metric allowance controls the **primitive**. Its use in the signed
Jacobian requires the integral comparison in [the transfer proof](signed_transfer.md).
An estimate on the derivative of that primitive would require another
calculation.

## 2. Nodal arithmetic

[The first pass](ray_nodes.py) starts at the raw gzip bytes and
checks dimensions, integer types and positive speeds. It stores
the maximum of each of seven costs over nine nodes. In the last two
columns the costs are for the defect **multiplied by the local speed**
before the maximum. This keeps the residual polynomial in the phase.
Each record retains the ordered hashes of the decompressed proposals.

[The algebra](ray_algebra.py) represents \(T_j(2y-1)\) by
\((z^j+z^{-j})/2\). On the unit circle this has exactly the requested
real arguments, and the Laurent coefficient mass agrees with the
Chebyshev mass. Sum over time powers as well. The resulting norm
bounds the sup and is submultiplicative. For a Chebyshev row \(v\)
the derivative recurrence is
\(d_{i-1}=4i v_i+d_{i+1}\) in descending order, then halve the
constant term. This follows by expanding \(2i U_{i-1}\). Multiplication
by \(4y\) adds the two adjacent frequencies to twice the row, using
\(T_{-1}=T_1\). Derivatives are taken on the original integers,
so they never act on an unknown rounding error.

The input unit is \(2^{-104}\). All exact lifts, affine shifts,
time derivatives and axis values use a common denominator
\(U=2^{122}\), with divisibility checked. A time row stores a symmetric
Laurent polynomial shifted to start at degree zero. For addition
align the centers and remove matching extreme zeros after cancellation.
In a product sum all time pairs at each output power, aligning by
the **input** degrees until the sum is complete. No interpolation,
time cutoff or radial degree cutoff enters these products.

If midpoint masses are \(a,b\) and error numerators \(e,f\), all in
units \(1/U\), pay
\[
 \left\lceil\frac{e(b+f)+af}{U}\right\rceil+
 \sum_i \operatorname{length}(P_i),
\]
where \(P_i\) are the integer product rows before division. The first
term applies submultiplicativity to the three perturbation terms.
The second pays a whole unit per coefficient for integer division by
\(U\) in FLINT. Symmetry is preserved. Add errors in sums and multiply
by the absolute scalar for scalar multiples. No significant-digit
assumption about a cancellation enters this estimate.

The [tests](../../../tests/test_reduced_ray_residual.py) also form
the seven exact bivariate polynomials directly in ordinary \(t,y\)
powers, including differentiation *after* multiplying the radial
constraints. They convert each \(y^j\) via
\(4^{-j} z^{-j}(1+z)^{2j}\) and compare the entire coefficient
masses on signed examples with ragged rows.

## 3. From nine nodes to every phase

[The second pass](ray_residual.py) reconstructs degree-eight coefficient
arrays by Newton forward differences at \(4x+4=0,\ldots,8\).
The integer matrix is scaled by \(8!\) and tested on the nine
cardinal polynomials. For a polynomial \(R\), write \(I\) for this
interpolation and \(R_j\) for its coefficient of \(x^j\). Then
\[
 R=IR+\sum_{j=9}^{65}R_j(x^j-Ix^j).
\]
Here \(R\) is each **integrated** constraint or one of the two
speed-scaled differential residuals. Write field letters now for the
phase polynomials of their nonnegative time and radial coefficient
masses. Form the axis trace before taking the masses in \(c\).
Put \(H=k n^2 l g\) and \(B=\beta(0)+|\beta'|x\).
For powers at least nine the respective majorants are
\[
 0,\ lw,\ k^2 n+kw/2,\ H,\ k^2 d+2kH/3,
 \quad Bcld,\quad Bcln(2H+3ld).
\]
For the last two add at power nine
\(|\beta'|\|((y-1)\partial_y+i)p_8\|\) with
\((i,p)=(0,l),(1,m)\). This accounts for the spatial transport
and linear reaction. The time derivative has degree at most eight.
The largest nonlinear monomial has eight field factors, hence the
degree limit \(8\cdot8+1\). The radial constants here follow from
\(\|A_i\|\le 1/(i+1)\) and \(0\le y\le1\).

For robustness the interpolation constants are computed by a
different argument from centered power bounds. On each of 64 equal
closed subintervals expand the affine substitution as
\(\sum_k a_k u^k\), \(0\le u\le1\). Its Bernstein coefficients in
degree \(d\) are
\[
 b_i=\sum_{k\le i}a_k\binom{i}{k}/\binom{d}{k}.
\]
This follows by expanding \(u^k(u+1-u)^{d-k}\). The basis is
nonnegative with sum one. Thus the maximum absolute coefficient
bounds the polynomial, and the maximum over indices of the sum of
absolute cardinal coefficients bounds the Lebesgue function. This
gives \(\Lambda<10.976\) and individual alias bounds
\(E_j\le .588\) through degree 65. The price paid is
\[
 \Lambda\max_i\|R(x_i)\|+\sum_{j=9}^{65}E_j [x^j]M,
\]
where \(M\) is the corresponding majorant. Divide the final two
prices by the minimum endpoint speed on the patch. All comparisons
to the archived binary64 allowances use exact dyadic rationals.

## 4. Face changes and the scaled launch

The two evolved fields are compared at \(t=-1\) against their
predecessors at \(+1\), by alternating and ordinary integer sums.
At a clock launch restrict the last common prefix to the new label
interval. At a split restrict the last parent to its child. Each
restriction is affine, so the difference has degree at most eight and
the Lebesgue estimate covers the jump with no alias remainder. In a new
physical chart the first reference is \((1,w_{\rm launch})\). The
physical error from the change of charts is additional. In particular
[entry](entry.md) pays the weighted change from the nine-node reflected
template to the three prefix templates.

The ordinary first jump uses the older quadratic launch direction.
The actual scaled comparison uses a **different**, refined direction.
[Its own check](ray_start.py) reconstructs
\(w_*+u(2+y\partial_y)N_1+u^2(2+y\partial_y)N_2\) directly from
the refined rational coefficients. For each field write the initial
mismatch as \(p(-1)+(1+x)q(x)/2\), checking exact polynomial division.
Pay the mass of \(p(-1)\), and for \(q\) pay all nonconstant
phase powers by mass. Its constant power is bounded separately on
65,536 closed radial cells. At a dyadic midpoint use the Chebyshev
recurrence with denominator \(2^{96}\). Each rounding error costs
less than one unit, and \(|U_i|\le i+1\) gives a total cost of
\(j(j-1)/2\) units at mode \(j\). For motion within a cell use
\(\min(2,j^2/N,mj/N)\) where \(N=65536\) and
\(m\ge1/\sqrt{1-r^2}\) at the extreme absolute endpoint \(r<1\).
Use the \(j^2\) bound at \(r=1\). Maximize over 16 cells per origin
and compare all four sets of 4,096 prices to the arrays consumed by
the scaled comparison. Some constant prices round up to a ratio of
one at the reporting precision. The exact comparison is non-strict.

For the first three scalar evolution rows and two internal scalar jumps
the consumer separates the constant and normalized linear parts.
Write \(s=(x+1)/2\). For each nonzero node \(s_i=i/8\), the polynomial
\(s_i L_i(x)/s\) is cardinal on the eight nonzero nodes. Its family's
Lebesgue upper bound by the same Bernstein argument is 255. Pay
\(\Lambda v_0+\sum E_j M_j\) in the constant part and
\(255\max_{i>0}v_i/s_i\) in the coefficient of \(s\).
For the jump the sum vanishes. The four comparisons use freshly
evaluated right-hand sides from the scaled transport driver. None of
the proposals' evolution algorithms enter the independent left sides.

## Scope

The first pass writes exact rational nodal bounds. The second reopens
the packets, authenticates their contents and their predecessors at
shared faces, and joins the allowances to the pinned cut, prefix and
clock data. See [replay](replay.md) for complete regeneration. SHA-256
identifies the bytes. It supplies no numerical inequality. These
checks cover the polynomial sources and restart defects. The signed
Jacobian, origin advances, physical-section substitutions, continuation
and final-mass arguments are separate obligations.
