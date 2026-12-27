# Independent continuum transfer for the positive family

[Certificate](audit_transfer.json) · [Replay](audit_transfer.py) ·
[Exact arithmetic](audit_transfer_math.py) · [Nodal inputs](audit_positive.md) ·
[Independent integer products](audit_integer.md) ·
[Four-stage audit](audit_whole.md)

**16 December 2026.** Both fresh nodal calculations pass the independent
extension to every phase. Each of the **61,704 ordinary inequalities
per implementation** is strict. The separate launch and early scalar
checks also pass. The proof executable runs with Python's standard
library and site packages disabled.

| Region | Charts | Comparisons per run | Largest fraction of allowance, rounded up |
|---|---:|---:|---:|
| Cut | 129 | 1,161 | 0.914643552 |
| Common prefixes | 720 | 6,480 | 0.697714286 |
| 47 clock groups | 6,007 | 54,063 | 0.697733822 |
| Separated scalar residuals and jumps | 3 of the cut charts | 12 | 0.996093750 |

The refined launch has 16,384 further comparisons, common to both runs.
The two slope maxima are at most 0.999975873279833 and 0.999593132567036
of their respective allowances. At zero amplitude both printed ratios
would round upward to one at 15 decimal places. The exact differences
between the smallest allowance and the constant price are
\(2^{-146}\) for \(L\) and \(13661536060610139679\,2^{-199}\) for \(M\).

## What is being proved

The two positive [nodal implementations](audit_positive.md) used the same
[continuum routines](ray_residual.py) and [scaled launch](ray_start.py).
The new calculation starts with their fresh **nodal** prices. It reads
the integer proposals again and constructs every inequality from those
prices, the physical profiles and the comparison allowances. No old
continuum price, phase constant or solution outcome is an input.

For the fixed signed comparison convention, let \(t,x\in[-1,1]\)
denote normalized time and local phase, \(y\in[0,1]\) the radial label,
and \(z=2y-1\). The seven polynomial fields in input order are
\(l,m,w,k,n,g,d\). Each interpolates the given powers of \(t\) and
Chebyshev modes \(T_j(z)\) at \(x_i=(i-4)/4\). Put
\[
 A_a v(y)=\int_0^1 r^a v(ry)\,dr,\qquad
 c=l(t,0,x),\qquad S=2ykgn^2,\qquad
 D=\frac{2}{h\beta(x)}\partial_t+(y-1)\partial_y.
\]
The duration is \(h\beta\), with \(1/h=250\) on the cut and \(500\)
elsewhere. The phase is fixed along a time step. The polynomial to be
interpolated has components
\[
 \begin{aligned}
 &k-A_0l,\quad lw-m,\quad k^2n-A_1(kw),\\
 &g-1-2y^2 A_1(kn^2lg),\quad k^2d-2y A_2(k^2lgn^2),\\
 &\beta(Dl+cld),\quad \beta(Dm+m-cl^2n(S-3d)).
 \end{aligned}
\]
We seek bounds in the **supremum norm over \(t,y\)** at each \(x\).
The nodal bounds cover these expressions. In detail, writing \(F=(yk)_y\),
integration gives \(A_0F=k\) and \(A_1(2+y\partial_y)u=u\), by
integrating derivatives of \(rk(ry)\) and \(r^2u(ry)\). Thus
\((2+y\partial_y)(k^2v)=k(2Fv+kyv_y)\) converts the two differential
constraints for \(v=n,d\) to the displayed primitives. The scalar source
inside \(A_1\) for the fifth row is \(klS=2yk^2lgn^2\).
The fourth row follows by integrating \(g_y-lS\) from zero and adding
\(g(t,0,x)-1\). The metric bound controls this primitive. Its use in
the Jacobian requires the separate [integral argument](signed_transfer.md).

## Exact phase calculation

The matrix for the new coefficient lift is obtained from the roots
of each cardinal, using
\[
 8!\,L_i(x)=(-1)^i\binom8i\prod_{j\ne i}(4x+4-j).
\]
The checker verifies the 81 cardinal values and applies the integer
matrix directly to corresponding coefficients of the nine ragged
tensors, padding missing entries with zero. Divide by \(8!\,2^{104}\).
For each phase power sum the absolute time and radial coefficients.
This bounds its supremum since \(|t|, |T_j(z)|\le1\). For the trace
\(c\), first take the alternating radial sum at each time power.

Write the same letters for polynomials of these nonnegative bounds,
\(B=\beta(0)+|\beta'|X\), and \(H=kn^2lg\), where \(X\) is a formal
variable. By convolution and \(\|A_a\|_\infty\le 1/(a+1)\) the following
majorize the phase coefficients of orders **nine and higher**.

| Component | Majorant, before linear transport terms | Largest possible degree |
|---|---|---:|
| K | \(0\) | 8 |
| W | \(lw\) | 16 |
| N | \(k^2n+kw/2\) | 24 |
| G | \(H\) | 40 |
| D | \(k^2d+2kH/3\) | 48 |
| L | \(Bcld\) | 25 |
| M | \(2Bcl^2n^3kg+3Bcl^2nd\) | 65 |

Each monomial is convolved separately with integer numerators. The
radial factors of \(1/2\) and \(1/3\) act on the continuous functions
after the supremum bound. No contraction of Chebyshev coefficient
mass by radial integration is assumed.

The scaled time derivatives have degree at most eight. The remaining
linear terms can only reach order nine. Add
\(|\beta'|\|((y-1)\partial_y+i)p_8\|\) there for \((p,i)=(l,0),(m,1)\).
The checker uses \((y-1)\partial_y=(z-1)\partial_z\) and, for \(j>0\),
\[
 (z-1)T'_j(z)=j\left(T_j+2\sum_{k=1}^{j-1}(-1)^{j-k}T_k+(-1)^j\right).
\]
This follows by expanding \(T'_j=jU_{j-1}\) in cosines and shifting
by \(z\). A descending alternating sum evaluates the result before
taking absolute values.

Let \(I\) interpolate on the nine nodes, \(R_j=[x^j]R\), and
\(E_j\ge\|x^j-Ix^j\|_\infty\). Since \(I\) reproduces degree eight,
\[
 R=IR+\sum_{j=9}^{65}R_j(x^j-Ix^j),\qquad
 \|R(x)\|_\infty\le\Lambda\max_i v_i+\sum_{j=9}^{65}E_j [X^j]P,
\]
with \(v_i\) the nodal prices and \(P\) the majorant including transport.
The [constant proof](audit_transfer_constants.md) constructs the
bounds with homogeneous forms and then certifies each by a second
derivative estimate for secant interpolation, covering 6,220 closed
intervals plus the shortened grid's left interval. The full Lebesgue
bound is \(649653219527/59190018048\) and \(E_{65}<0.588\) is the largest
alias bound. Only the final two entries are divided by the least speed.
The exact affine law is checked against all nine nodal speeds and the
physical duration. A decreasing clock still uses \(|\beta'|\) in \(B\).

## Restarts

Take the left trace at \(t=-1\) by alternating time sums. Compare it
with the appropriate reference for \(l,m\), in the original radial
basis. The unweighted sums at \(t=+1\) give the outgoing parent face.

| Reference | Child charts |
|---|---:|
| Ordinary quadratic initial profile | 1 |
| Reflected templates after a change of physical section | 3 |
| Same phase interval as predecessor | 6,767 |
| Final prefix restricted to a clock interval | 47 |
| Coarse clock restricted to a child at a split | 38 |

The [atlas](audit_node_schedule.py) verifies coverage, containment and
agreement of the physical clock at both ends of every join. With parent
support \([a,b]\) and child \([l,r]\), child node \(i\) has parent index
\(u=(8(l-a)+i(r-l))/(b-a)\). On a parent node use that exact value.
Else normalize the weights \((-1)^j\binom8j/(u-j)\) to sum to one.
The checker tests reproduction of \(u^k\), \(0\le k\le8\), at each
such restriction. Affine substitution preserves the degree. Each jump
therefore costs at most \(\Lambda\) times the maximum nodal coefficient
mass of the difference. The [section change](entry.md) from the
physical solution to the prefix templates is an additional estimate.

## Scaled cut

The ordinary first jump uses the old direction. The actual [scaled
transport](../../../plan/centre_cone/bondi_stage4_scaled_cut_transport.py)
initializes with the **refined** direction. The [launch proof](audit_transfer_launch.md)
rebuilds both from the integer profiles. It interpolates the normalized
difference quotient on the eight nonzero nodes, then bounds its
constant phase coefficient using exact endpoint values and radial
curvature. This supplies a separate verification of the same allowances
without midpoint rounding assumptions.

For \(s=(1+x)/2\), \(s_i=i/8\), the functions
\(J_i=s_iL_i/s\), \(i>0\), extend polynomially to \(s=0\) and are
cardinal on those eight nodes. Their absolute sum is at most 255.
Consequently the first three scalar residuals are bounded by
\[
 \Lambda v_0+\sum_{j=9}^{65}E_j[X^j]P_M
       +s\,255\max_{i>0}v_i/s_i .
\]
Keep the full remainder in the constant channel. For the two internal
scalar jumps the same expression has zero remainder. The two empty
jump slots at launch have zero price. The other launch errors are
paid through the four refined arrays. See the [direct scalar
reconstruction](audit_transfer_early.md) for the 27 individual prices,
including a finer-grid integer proof of both inputs to this calculation.

## Reproduction

From the repository root, use the three outputs of the [fresh nodal
run](audit_positive.md#reproduction) under `fresh/products.ndjson`,
`second/alternative.ndjson` and `second/witnesses.ndjson`. The verifier
pins their bytes, validates their order and shared identities, checks
each seven-component maximum in the second stream, and binds both
runs to all 60,808 distinct active proposals. Keep the raw trees under
`tmp/stage4-late`, `tmp/stage4-clock` and `tmp/stage4-wide-cut`, the
profile and clock files under `plan/centre_cone/results` and the
[scaled allowances](audit_transfer_data/scaled.bin.gz) available.
The [budget note](audit_transfer_caps.md) details the decimal rounding,
the 416 superseded rows and the mapping to all 240 clock bins.

Use a new output directory. Worker count is adjustable.

~~~sh
p=output/verification/reduced
py=.venv/bin/python
products=tmp/positive-audit
out=tmp/new-transfer-audit
"$py" -B -S "$p/audit_transfer.py" "$products" "$out" --workers 24
cmp "$p/audit_transfer.json" "$out/certificate.json"
~~~

The run writes exact tail costs, minimum speeds and individual jump
values in `extension.ndjson`. The other two streams, `primary.ndjson`
and `alternative.ndjson`, use the original integer ceilings in parts
per billion. Every rational comparison precedes the ceiling. Zero
allowances would require exact zero costs.

The optional differential test uses the original FLINT implementation
after completion. The exporter compares the snapshot byte for byte with
the consumer. The optional `--products` argument additionally checks
the fresh runs' two output files and reports.

~~~sh
"$py" -B "$p/audit_transfer_compare.py" "$out/certificate.json" --workers 18 --products "$products"
"$py" -B "$p/audit_transfer_export.py"
"$py" -B -m pytest -q -p no:cacheprovider tests/test_reduced_audit_transfer*.py
~~~

The comparison matched all 68 phase quantities, 47,992 exact alias
charges, 6,856 speed minima, 123,408 individual jump prices, 27
primary scalar prices, the refined launch decomposition and every
ordinary allowance. The exact transfer stream has SHA-256
`138180e8c8754e8ddd163f40f6ca6c30291286eba8dd3922e7a23ccce23581cb`.
Both rounded ledgers agree byte for byte with their respective previous
runs. The independent radial proof gives its own slope enclosures.

## Scope of independence

Python integers and rational operations supply the proof arithmetic.
The input identity checks use SHA-256. The schedule is shared with the
independent nodal producer. The [two original product proofs](audit_positive.md)
use FLINT. Except for the 27 separately reconstructed scalar values,
the nodal bounds are premises of the transfer check. A subsequent
[integer reconstruction](audit_integer.md) discharges these premises
without FLINT and runs this transfer directly on its new prices.
The resulting comparison still leaves the
physical-section substitution, comparison evolution, continuation
and mass conclusions to their respective parts of the
[four-stage argument](audit_whole.md).
