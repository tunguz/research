# Rebuilding every positive nodal product

[Certificate](audit_positive.json) · [Full run and comparison](audit_positive.py) ·
[Independent product implementation](audit_products.py) ·
[Independent continuum verification](audit_transfer.md) ·
[Integer product reconstruction without FLINT](audit_integer.md) ·
[Independent schedule](audit_node_schedule.py) · [Four-stage audit](audit_whole.md)

**16 December 2026.** Both first-pass reconstructions completed.
The second implementation verified **431,928 individual bounds**
against 47,992 freshly computed maxima. The 6,856 linear \(K\)
maxima agreed exactly. Every one of the other 41,136 maxima was
strictly smaller using the second implementation. No allowance was
increased. The raw identity check covered 9,050,717,810 decompressed
bytes of active integer proposals.

**Result after phase transfer.** All 6,856 sets of nine charges
passed. At the published resolution of one part per billion,
3,716 entries decreased, none increased and every jump price
was unchanged. The original implementation reproduced the full
published residual report and the nodal digest used by the range
checker. The independent calculation was complete before the
historical comparison.

| Comparison | Largest certified fraction of its allowance |
|---|---:|
| Ordinary cut | .914643552 |
| Prefix | .697714286 |
| Clock | .697733822 |
| Extra divided defect and jump rows | .996093750 |

The two constant launch bounds are separate from these four
comparisons. Their exact slacks are given below.

## Question and scope

Can the positive polynomial estimates be recovered if the old nodal
ledger is unavailable? The issue is specific to the first pass of
[the ray proof](ray_residual.md). A second pass which authenticates
the inputs and accepts a list of purported maxima cannot establish
that those maxima cover the products of the input polynomials.

There are two fresh computations. The first uses the [original nodal
algebra](ray_algebra.py) on the raw integers. The second uses a different
schedule implementation, polynomial representation and residual
factorization. It saves all seven individual prices at every occurrence
of a node. The candidate polynomials are inputs. Their construction
algorithm and numerical accuracy are immaterial to the inequalities
once the integer coefficients have been identified.

| Positive region | Active charts | Node occurrences | Distinct input packets |
|---|---:|---:|---:|
| Launch cut | 129 | 1,161 | 1,161 |
| Three common prefixes | 720 | 6,480 | 6,000 |
| 47 clock groups | 6,007 | 54,063 | 53,647 |
| **Total** | **6,856** | **61,704** | **60,808** |

The two shared prefix boundaries contribute 480 repeated occurrences.
On 416 split time slabs the two halves share the middle node.
Both computations include these repetitions. The checker requires the
same file identity, speed and seven integer bounds at each repetition.
The 800 unused later prefix packets are read solely for a historical
**input** commitment. They are outside the active schedule.

## Logical order

1. [Reconstruction](audit_node_rebuild.py) creates a new output directory
   and evaluates all products before computing the interpolation, jumps
   and launch terms. The main process and spawned workers reject Python
   opens of the historical node file, compressed bound ledger and
   residual report. The independent producer imports neither the
   original polynomial algebra nor its checks. Its only project import
   is the schedule module. Its production path reads raw gzip proposals.
2. The [second computation](audit_products.py) streams individual
   integer bounds, denominators and input hashes, and a separate file
   of nine-node maxima. It calculates SHA-256 on both output byte
   streams as it writes them. The [join](audit_positive.py) requires
   both hashes, recomputes every maximum from the nine entries and
   checks all 431,928 scalar prices against the first computation.
   For a component with original fresh maximum \(B\), it suffices
   that each independently certified upper bound be at most \(B\).
   Equality of rounded midpoints is unnecessary.
3. A further read of the raw inputs binds both sets of bounds to the
   same physical packets and to the published cut, prefix and clock
   commitments. The schedule also checks the incoming parent and its
   affine clock at each restart. The cut-to-prefix launch is a separate
   physical reset.
4. Transfer the second set of maxima through the [continuum
   comparison](ray_residual.py). This uses the same non-nodal transfer
   routines as the first pass. Check every charge against the
   corresponding allowance, including both jump columns. Verify the
   additional scaled launch comparisons using the actual individual
   node bounds. The proof can stop here without a pre-existing ledger.
   The [subsequent independent check](audit_transfer.md) replaces this
   shared step for both sets of nodal prices.
5. Only the separate historical comparison reads the saved residual
   report. It checks the two reproduced output digests, the full
   first report and the node input digest in the range checker. The
   original nodal file is never opened, even for this step. Matching
   a digest alone gives no bound on a polynomial.

## Independent schedule

The [schedule checker](audit_node_schedule.py) partitions
\([7/32,22]\) directly using the specified widths. For the clock
proposal it bounds \(\log y\) by dyadic reduction, then takes 20
terms of \(2\operatorname{atanh} x\), \(x=(y-1)/(y+1)\le1/3\).
The remaining positive series is bounded by
\(2x^{41}/[41(1-x^2)]\). Directed rounding at \(10^{-21}\) suffices
to identify the required ceilings and the nearest \(2^{-24}\)
speeds. The chosen split depths and the prescribed counts below
the transition are input choices. The checker compares the resulting
47 time schedules against the signed clock metadata. In each group
the physical step has speed
\(\beta_i=(1-u_i)\beta_L+u_i\beta_R\) with
\(u_i=(p+i/8)/n\) for patch \(p\) of \(n\) at node \(i\).
The step is \(\beta_i/500\). On the cut the step is \(1/250\).

## Independent product bounds

Write \(t\in[-1,1]\) for time and set
\[
 y=(z+1)^2/(4z),\qquad T_j(2y-1)=(z^j+z^{-j})/2,\quad |z|=1 .
\]
Sum absolute Laurent coefficients over **both** frequency signs and
all time powers. This norm bounds the sup and is submultiplicative.
The seven input fields have exact denominator \(2^{104}\).
The second computation uses a common denominator \(U=2^{136}\).
A time row has the form \(z^{-s}P(z)/U\) with integer polynomial
\(P\). Differentiation uses
\[
 \partial_y\{z^{-s}P(z)\}
  =z^{-s}\frac{4z(zP'(z)-sP(z))}{z^2-1}.
\]
It requires zero remainder in the polynomial division. This gives
the derivative also at \(z=\pm1\) by continuity. Multiplication
by \(y\) shifts the center and multiplies by \((z+1)^2/4\), with
exact divisibility checked. Evaluation at the axis uses \(z=-1\).
All derivatives, axis values and radial multipliers act on exact
inputs. There is no differentiation of an unknown remainder.

For the fields \(l,m,w,k,n,g,d\) form
\(c=l|_{y=0}\), \(F=k+yk_y\), \(S=(2yk\,g)(n^2)\), \(H=lS\).
The seven prices enclose the coefficient norms of
\[
 F-l,\quad lw-m,\quad
 k(2Fn+ky n_y-w)/2,\quad
 g_y-H,\quad k(2Fd+ky d_y-H)/2,
\]
\[
 2h^{-1}l_t+\beta[(y-1)l_y+c(ld)],\qquad
 2h^{-1}m_t+\beta[(y-1)m_y+m-(cn)(l^2(S-3d))].
\]
Add the norm of \(g(t,0)-1\) to the fourth bound. Here \(h^{-1}\)
is 250 or 500. Both evolution costs already include the local
speed factor, which avoids a rational function of amplitude. Each
record has common denominator \(2U\,\mathrm{denominator}(\beta)\).
The [averaging identities](ray_residual.md#1-which-residuals-enter-the-comparison)
explain the halves and the metric integration constant.

In detail, for \(A_jv(y)=\int_0^1 s^j v(sy)\,ds\), the fundamental
theorem gives \(A_j((j+1)v+yv')=v\) and
\(\|A_j\|_\infty\le 1/(j+1)\). Apply \(A_0\) to \(F-l\).
For \(n,d\), substitute \(v=k^2n,k^2d\) into this identity with
\(j=1\). The two source terms under \(A_1\) are \(kw\) and
\(kH=2y k^2lgn^2\), respectively. In the second,
\(A_1(yv)=yA_2v\). Finally, integrate \(g_y-H\) from zero and add
the initial mismatch. This last price bounds the primitive even at
the axis. All four substitutions hold with time and amplitude fixed.

### Convolution and discarded remainders

For any time power \(h\) the code forms the entire sum over \(i+j=h\)
using the largest input center sum to align all Laurent rows. For
a square it counts off-diagonal pairs twice. It skips only zero
rows. After cancellation the trimming operation checks that shifting
back recovers the original integer polynomial. There is no time or
spatial degree cutoff.

If the stored numerator masses are \(a,b\) and the error radii in
numerator units are \(e,f\), the product of the two perturbed
polynomials differs from the midpoint product in new numerator units
by at most
\[
 \left\lceil \frac{e(b+f)+af}{U}\right\rceil .
\]
For each complete convolution row \(P_h\), let \(Q_h\) be the integer
quotient computed coefficientwise and recompute the exact remainder
\(R_h=P_h-UQ_h\). With \(b_h\) the maximum absolute bit length of
its coefficients, require \(b_h\le136\) and add
\[
 \left\lceil
 \frac{\operatorname{length}(R_h)(2^{b_h}-1)}{U}
 \right\rceil .
\]
This works for either sign and after complete cancellation. Addition
sums the errors and integer scaling multiplies them by the absolute
scalar. A stored zero with positive error is still an uncertainty
ball. Multiplying it uses both full upper masses. Induction proves
an upper bound for each exact polynomial in the residual expressions.
Intermediate integer divisions are allowed because the discarded
parts are explicitly enclosed.

## Continuous phase and launch

For each component the integral or evolution residual at a node is
bounded by the corresponding price. The residual is a polynomial in
local amplitude of degree at most 65. With \(I\) interpolation on the
nine nodes, write
\[
 R=IR+\sum_{j=9}^{65}R_j(x^j-Ix^j).
\]
Thus \(\Lambda\max_i B_i+\sum_{j=9}^{65}E_j M_j\) suffices, with
\(M_j\) bounding the coefficient of the integrated residual and
\(E_j\) bounding the interpolation remainder of \(x^j\). The last
two costs are then divided by the minimum speed on the patch.
This dependence on the nodal maxima is monotone. The independent
maxima can therefore be substituted into the [chart calculation](ray_residual.md#3-from-nine-nodes-to-every-phase).
The jump columns use the two neighboring polynomial faces and do
not depend on these residual prices.

The first three cut slabs need more than seven maxima. For the last
evolution residual the normalized slope uses the actual individual
node bound \(v_i\), with cost
\(\Lambda_{\rm div}\max_{1\le i\le8}8v_i/i\). The constant part uses
\(\Lambda v_0\) plus the alias allowance. Compute both from the second
implementation's individual prices and check the separate jump charges.
Compare the hash of the entire paid launch arrays and the three rows
of allowances between runs.

Two constant launch ratios round to one at the original reporting
precision. At zero amplitude, evaluate the first proposal at \(t=-1\)
by alternating sums over time coefficients. The first field is compared
directly with one and the second with the dyadic RT reference. Taking
the minimum of the 4,096 exact binary64 allowances for each field gives
positive slack. The absolute differences are \(2^{-146}\) for \(L\)
and \(13661536060610139679\cdot2^{-199}\) for \(M\).
The relative margins exceed \(2.08\,10^{-16}\) and
\(2.75\,10^{-16}\), respectively. The [certificate](audit_positive.json)
retains the rational values, including the differences, instead of
inferring strictness from printed ratios.

## Reproduction

Run from the repository root using the project environment. The proposal
trees under `tmp/stage4-late` and `tmp/stage4-clock`, the original launch
and comparison data, and the pinned signed input packets must be present.
The script refuses to reuse the output directory. The worker count is
adjustable. This is a substantial CPU calculation.

~~~sh
p=output/verification/reduced
py=.venv/bin/python
out=tmp/new-positive-audit
"$py" -B "$p/audit_positive.py" build "$out" --workers 24
"$py" -B "$p/audit_positive.py" compare "$out"
POSITIVE_RAW_EXACT=24 "$py" -B -m pytest -q -p no:cacheprovider \
  tests/test_reduced_audit_products.py tests/test_reduced_audit_node_schedule.py \
  tests/test_reduced_audit_nodes.py tests/test_reduced_audit_whole.py
~~~

The first command is sufficient to produce the certificate.
The second is optional. All 60 tests in the third command passed.
The original audit used concurrent runs
of the two producers in separate subdirectories, followed by
the same join. This is equivalent to the sequential build above.
For separate runs the command sequence is

~~~sh
mkdir "$out"
"$py" -B "$p/audit_node_rebuild.py" "$out/fresh" --workers 25 > "$out/reference.log"
"$py" -B "$p/audit_products.py" "$out/second" --workers 28 > "$out/alternate.log"
"$py" -B "$p/audit_positive.py" join "$out" --workers 12
~~~

Use a different new directory when repeating a build. The join checks
the outputs and producer commitments. Executing only the join on
supplied records would leave their product inequalities as premises.

### Files in the new directory

| File | Contents |
|---|---|
| `fresh/products.ndjson` | Rebuilt first-pass chart maxima and ordered raw input hashes |
| `fresh/charges.ndjson`, `fresh/rebuilt.json` | First continuum prices and full report |
| `second/witnesses.ndjson` | Per chart, nine triples of raw packet hash, denominator and seven integer numerators |
| `second/alternative.ndjson` | Independent maxima in the same chart format |
| `alternate-charges.ndjson` | Second continuous phase comparison, including both jumps |
| `certificate.json` | Joined result, input commitments, worst costs and code hashes |

## Remaining dependencies

Both product implementations described here use FLINT. The [independent transfer
proof](audit_transfer.md) now verifies the phase majorants, face
changes and launch estimates for both sets of nodal bounds with the
Python standard library. It also checks the first 27 scalar prices
on two integer grids. The [subsequent integer product proof](audit_integer.md)
provides a third complete set of nodal prices using standalone GNU MP,
then extends those prices through the same continuous comparisons.
It verifies the two earlier sets of bounds by componentwise dominance.
SHA-256 identifies the matching streams across computations.

As a check on the grid reduction, the [product tests](../../../tests/test_reduced_audit_products.py)
also compute fully unrounded integer polynomials for the middle
node of the last chart of each of 51 families, counting the cut,
three prefixes and 47 clock groups. This oracle differentiates
completed products. All 357 exact component masses lay below or
at their corresponding second-pass bounds. This additional test is
selective. The two enclosure computations above each cover all 61,704
occurrences.

This audit addresses the positive polynomial and chart inequalities.
It does not establish the trajectory enclosure, the signed Jacobian,
the smooth continuum evolution, or a mass law directly. Those
implications still require their own checks in the
[complete four-stage argument](audit_whole.md).
