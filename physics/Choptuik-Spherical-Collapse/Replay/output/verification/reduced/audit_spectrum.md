# Audit of the spectral and local threshold arguments

[Independent checks](audit_spectrum.py) · [Tests](../../../tests/test_reduced_audit_spectrum.py) · [Spectral proof](continuum_spectral.md) · [Physical section](section_proof.md)

The reduced argument supports the simple growing line and the local
codimension-one retention graph, conditional on the RT solution, the numerical
enclosures and the analytic identifications below. I found no extra unstable
dimension or circular use of that graph. Three separate checks test the
finite count, the forced estimate used for the parameter window, and the
first-turn estimate. They consume certified inputs at specific interfaces.
They do not independently reconstruct all the inputs.

## Findings and dependencies

| Question | Audit result |
| --- | --- |
| Does the positive growing line already prove a spectral gap at one? | No. The [forward estimate](continuum_spectral.md#7-the-isolated-line-and-uniform-powers) leaves a complementary radius bound of 48.15. It gives relative decay against the multiplier above 100. |
| Is the inner comparison needed only for the local graph? | No. The explicit [window estimate](window_core.md#1-a-forced-resolvent-at-the-true-phase) uses the inner splitting and the associated bounds on the forced equation. The qualitative growing-line argument and small-family iteration can avoid them. |
| Does the dominant eigenvector have to be supplied to certify its own residual? | No. The trial uses the first variation with prescribed dyadic initial direction. The second variation, conditional on a slope allowance for the matched direction, enters the later transfer. The first row alone suffices for the refined residual. |
| Is the first-turn radius an effective basin radius? | No. The first event persists for a core input in a certain norm ball. Graph capture requires a sufficiently small neighbourhood on a fixed collar. Its size remains existential. |
| Are the finite Green bounds checked by counting roots? | No. Both the finite determinant and the forced operator must be controlled. The new count below is independent of the arc integration. The new forcing estimate uses the certified finite gains. |

There is a real ordering constraint in a replay. The [trial check](trial_source.py)
computes its own physical launch errors in `initial_rt`. The launch inequalities
apply before invoking the [first dual transport](dual_kernel.md#actual-transported-errors).
Use those two direct errors to justify the initial value and derivative
allowances, independently of the alternate third-derivative estimate from
the older return packet. Transport, the signed reset and the trial normalization
then give the residual for the [line argument](continuum_spectral.md#7-the-isolated-line-and-uniform-powers).
Only after that argument is it possible to interpret the matched column
as a comparison involving the true growing direction. A replay can produce
both numerical columns in advance as conditional inequalities.

The [source reconstruction](source_proof.py) uses the compressed Gram
packet and terminal trajectory data even in rebuild mode. The [continuum
reconstruction](continuum_proof.py) uses the source results. A full
reconstruction needs the [panel](spectral_kernel.md) and
[dual transport](dual_kernel.md) calculations separately. In particular,
agreement of hashes does not prove that the proposals bound a solution.
For the timing join, `twist` checks containment of the fresh phase record
in the clock intervals at the panel and comparison precisions, 144 and 192
bits. The phase origin in the finite matrices is binary. The correction
to the true cut has strictly positive length below \(2\,10^{-13}\).

## 1. A second proof of the finite count

Write \(F\) for the 81 by 81 weighted finite endpoint matrix in the inner
packet, \(q=q_0 e^{.045(2\pi)}\) and \(r=9/10\). To count eigenvalues
of \(-qF\) inside \(r\), form the real monic polynomial
\[
 p(z)=\det(zI+qF/r).
\]
At the 82 roots of unity, compute its values by complex ball determinants,
using real conjugacy for the lower half. The exact inverse finite Fourier
sum for coefficients has no aliases since the degree is 81. The check
includes every coefficient, reality and the monic term. This method
uses neither a resolvent series nor a winding number from the finite
comparison. Matrix and parameter uncertainties are retained.

Let
\[
 Q(z)=z^4-115z^3+447z^2-245z-116.
\]
The signs at \(-1/3,0,1,2,4,115\) are \(+, -, -, +, -, +\).
The four disjoint sign-change intervals account for all four roots.
Three are real and greater than one. Each corresponding linear factor
has minimum modulus on the unit circle at 1. For the remaining root
\(-a\), where \(0<a<1/3\), the ratio of its minimum modulus to its
modulus at 1 is \((1-a)/(1+a)>1/2\). Consequently
\[
 |Q(z)|\ge |Q(1)|/2=14 \qquad (|z|=1).
\]
The sum of absolute coefficient errors of \(p-z^{77}Q\) is below
\(9.536880\). Rouché's theorem proves **78 roots inside, three outside,
none on the circle**, with algebraic multiplicities. The same comparison
works for any consistent realization of the endpoint balls.

This does not by itself transfer a finite count to the exact operator.
In the anchored space the derivative of the free flow becomes an
exponentially weighted left shift. Its integrated exit trace costs an
\(L^2\) time norm. A pointwise derivative evaluation at the endpoint would
be unbounded on this space. The sign in the low equation is negative,
so the cross term cancels on subtracting the low energy from the total.
The orthogonal high compression is a semigroup because free dilation
preserves the low space. The full-output prefix errors must include
their high components. Subtracting the finite model only after projecting
the true source onto the low space would omit these components.

The [signed Gram calculation](continuum_spectral.md#3-what-the-finite-estimates-have-to-enclose)
uses positive upper control and observation Grams *before* expanding the
causal and endpoint terms. The mixed term has a sign. Replacing separate
pieces of that expansion by unrelated upper bounds could invalidate the
subtraction. The same-block causal contribution is paid separately. The
next check takes the resulting two columns of gains as inputs.

## 2. Two half-period maxima suffice even for the explicit window

This tightens the high-response part of the [forced estimate](window_core.md#1-a-forced-resolvent-at-the-true-phase)
and relaxes its required feedback precision. All 1,024 high cells still
need coverage. Only their two half-period maxima enter the argument.
Neither the signed high logarithmic norm nor the precise profile of the
periodic energy multiplier is needed for this step.

Use the notation of [the integrated energy estimate](continuum_spectral.md#4-contour-separation-without-a-differentiated-energy-form).
For \(Z=.120,.095\) on the two halves, with the same cyclic rotation as
the source, take
\[
 a=.045+\nu/2-\bar Z>.02165,\quad
 \kappa=e^{(.120-.095)\pi/2}<1.0401.
\]
The two values bound \(\|NQ\|\). With \(b,d\) the finite gains summed
against the three certified discrepancy bounds, the feedback square is
\[
 b^2+\kappa^2(.120 b^2+\nu d^2)/(2a)<.908^2.
\]
This works throughout the homotopy. Zero forcing excludes a nonzero
eigenfunction on the circle. For extra bulk forcing \(f\), let
\(X=\|g+f\|\) where \(g\) is the finite comparison error. Then
\(X\le11\|f\|\). For the exact source, retaining the joint high
energy penalty and completing the square gives
\[
 \|h\|\le \kappa X/a<49X,\quad
 \|PNh\|\le\kappa\sqrt{.120/(2a)}X<1.8X,\quad
 \|\sqrt\nu\,\tau_h\|\le\kappa\sqrt{\nu/(2a)}X<2.1X
\]
for positive \(X\). The bounds also hold non-strictly at zero. Thus
the total path is bounded in time \(L^2(H)\) by
\[
 11(49+4800\cdot 2.8+63\cdot 2.1)\|f\|<150000\|f\|
\]
for nonzero forcing. The middle bound above is important. Applying the
uniform source norm directly to the first bound would be too costly.

For the homogeneous twisted endpoints, the integrated full energy
bounds the initial norm by \(250\cdot150000\|f\|\), using
\(\|N\|<222\) and \((.9/q)^2-1>.008\). A jump of size \(x/z\)
at the true offset is removed by the linearly tapered homogeneous lift
of duration .002. Its forcing norm is at most \(40\|x\|\). Restoring
the jump and paying for the segment preceding it costs at most
\[
 e^{222(2\,10^{-13})}\,250\cdot150000\cdot40+10/9
 <1{,}500{,}000{,}002<2\,10^9 .
\]
This recovers the resolvent budget used by the quantitative proof.
The script verifies the scalar inequalities using fractions, including
\(e^x\le1+x+x^2/[2(1-x/3)]\) for \(0\le x<3\), after the clock check.

One detail in reading the [signed high calculation](high_source.md)
deserves care. Its first-cell factor \(2/7\) is the integral of
\(u^{5/2}\) from 0 to 1. The actual bound on
\(A_2(nGd)/\sqrt{t}\) also entails the radial factors
\(E^2J\) inside the average and \(E^{-3}\) outside. The axis branch
in [the implementation](high_source.py#L263) includes them.
The two-half comparison above does not rely on that signed estimate.

## 3. A separate rational propagation of the first-turn bounds

Read the archived [four-row comparison](continuum_return.md) slabs,
including their decimal radii, as fractions. Round inputs, step entries
and propagated bounds upward in units of \(10^{-18}\). The bounds
\(6.28318530<2\pi<6.28318531\) give coverage by cells 720 through
1744 inclusive, with cyclic indexing and the extra \(10^{-4}\) in
physical time. For example these elementary bounds follow from the
alternating arctangent series in Machin's identity
\(\pi/4=4\arctan(1/5)-\arctan(1/239)\), retaining eight terms in each.

Let \(G\) be the nonnegative lower triangular comparison matrix already
multiplied by the upper physical time step. The integrated inequalities
are dominated by \(e^G\) on nonnegative inputs by Volterra iteration.
The bound covers the entire cell since the comparison solution is
nondecreasing. In place of successive rowwise exponential estimates,
the script uses
\[
 e^G\le I+G+G^2/2+G^3/6+(I-G/5)^{-1}G^4/24
\]
entrywise. Indeed \((4+j)!\ge24\cdot5^j\), and each diagonal entry
is below 5, so the positive geometric series converges. Forward
substitution computes the last term directly. Initial gains are
\((.288676,1/2,1,1)\), with the first entry above \(1/\sqrt{12}\).
The axis speed error uses the cell supremum of each state and the
corresponding bounds on the ray velocity, its variation and the
background slope.

For core radius \(10^{-10}\), this gives wave error below .001735
against the .002 continuation limit, central speed magnitude above
15.12 on the two turn windows, and time error below
\(5.737\,10^{-5}\). The velocity error is bounded by half the wave
error, below the positive interior margin. Thus the next zero is the
first and is simple. This tests the propagation independently of the
producer. The per-cell coefficient inequalities and the RT turn
windows remain inputs.

## 4. Analytic transfer and scope

* The source gains one spatial derivative on the integer spaces because
  differentiated radial averages appear multiplied by the vanishing
  radius, or in terms whose axis limits follow by integration. On
  the anchored space compactness uses the compact embedding into
  continuous functions. The free endpoint has norm at most \(q_0<.9\).
  Consequently the circle lies in the Fredholm region and absence of
  eigenvectors there implies invertibility. Rank propagates by norm
  continuity of the Riesz projections. The first two checks above
  give the required initial count and homotopy exclusion.
* Changing the cut interchanges two bounded segment factors for the
  exact periodic source. On an exterior finite spectral range the
  products are invertible, so the factors identify those ranges.
  No inverse transport on the whole space is used. Generalized chains
  lift through the compact remainder and free resolvent one derivative
  at a time.
* The time tangent has multiplier one. Changing the initial generator
  at fixed new duration adds the time component
  \((\rho^{-1}-1)a\) to the image of \(v_b=f+yf'\). The ray
  eigenvector is therefore \(v_b+a\). On the moving-label kernel
  the log derivative of a relabelling, anchored at the generator,
  dilates by \(\rho\) and contracts in the norm of its positive-order
  derivatives. The time and ray gauges account for two of the three
  dimensions. The transverse coefficient uses the same growing functional
  on both representatives because it annihilates the two gauges.
* The graph is constructed in the fixed optical variables at both
  regularities. For \(\beta=.925\), \(\alpha=.95\), the convolution
  sums are bounded by 40 and 20 times the corresponding power constants.
  The capture argument needs expansion in both unstable coordinates
  and the compact fixed curve to exclude phase drift. The common
  finite-dimensional projections identify the restriction of the weak
  graph with the stronger graph locally. This is what permits a physical
  launch with one derivative lost. Assuming a same-space differentiable
  physical return on a \(C^2\) ball would bypass an essential step.
* The collar proof fixes its width before choosing the small neighbourhood.
  The weighted exterior norm estimates Volterra terms by \(O(1/k)\)
  on perturbations with zero core jets. The backward radius equations
  contract uniformly, and the normalized log derivatives of the composed
  labels satisfy a separate contraction. These are needed for the
  converse from physical restarts. The resulting graph describes
  retention in the spherical section. It gives no classification of
  all off-graph data by final fate and no explicit uniform basin size.

## Reproduction

Run from the repository root with python-flint installed.

~~~sh
.venv/bin/python -B output/verification/reduced/audit_spectrum.py
.venv/bin/python -B -m pytest -q -p no:cacheprovider tests/test_reduced_audit_spectrum.py
~~~

The checks are read-only and use no historical winding or first-turn
propagation output as a target. Trust remains in the printed interval
enclosures, their upstream mathematical meaning, and Python, FLINT and
Arb arithmetic. The five tests include both parities of determinant
interpolation, strict rejection at the Rouché margin, positivity of the
triangular tail, and the actual input packets.
