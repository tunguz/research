# Order zero · The fixed-slope variation in Lean

15 December 2026

The [order-zero connectivity proof](../ORDER_ZERO_CONNECTIVITY.md) uses a
growth argument to terminate very long returns. The Lean modules here
prove the matrix inequality, the forward bounds and the growth contradiction
from the displayed differential equations and endpoint data. They also
prove coverage by the initial panels. The [direct return proof](#direct-returns)
derives the separate tangent inequality for shorter returns. **The interval integrator and full
connectivity theorem remain outside Lean.**
The [slope derivative supplement](ZERO_SLOPE.md) treats a six-coordinate
extension on the limiting faces and a sharper direct estimate for
prescribed slopes.

## Main theorems

All declarations below use the prefix `PC3461.Projection.Zero.Cone`.

| Result | Scope |
|---|---|
| [positive](ZeroConeMatrix.lean) | Strict positivity of \(Z^\top(D^\top C+CD-\frac{14}{25}C)Z\) for all nonzero real vectors and every point of the parameter box. Only the stated box and nonzero vector hypotheses are needed. |
| [Return.barrier](ZeroConeForward.lean) | A simpler bound \(V<14U/5\) from the five background equations, signs and endpoint limits. These same data imply that the trajectory stays inside the matrix box. |
| [OnRay.exponential_bound](ZeroConeGrowth.lean) | The exact linearized equations imply exponential growth of a positive initial quadratic form. |
| [cap_obstruction](ZeroConeCap.lean) | A variation regular at the return with zero right slope derivative has nonpositive energy at the test point. |
| [terminal_test](ZeroConeCorrect.lean) | The change from fixed elapsed time to fixed \(Q\) is proved by differentiation. Strictly positive initial energy precludes simultaneous vanishing of the two cap phase derivatives, given the rank and regularity implications. |
| [one_end](ZeroConeCover.lean) | The physical jet inequalities and the specified local tests imply that one of the two fixed-\(K\) derivatives is nonzero. The local tests are explicit hypotheses. |

## A single interval for the matrix test

In the [mathematical proof](../research/detached/zero_slope_cone.md)
use \(t=1/b\), where \(b=-Q_x/\sqrt Q\). Lean proves the strict
matrix inequality on the entire box
\[
0\le t\le 5/13,\qquad 3/5\le G\le1,\qquad
0\le A\le6/25,\qquad 0\le U\le3/25,\qquad 0\le V\le9/25.
\]
The additional relation \(12G<b^2+4\) is unnecessary for this
inequality. Set \(\lambda=13t/5\). The pair
\((2\lambda,\lambda^2)\) lies in the triangle with vertices
\((0,0),(1,0),(2,1)\), using weights
\((1-\lambda)^2,2\lambda(1-\lambda),\lambda^2\).
Use these two coordinates in place of the occurrences of \(t,t^2\).
For a fixed vector the form is affine in that pair, and separately
affine in each of \(G,A,U,V\). Thus all \(16\cdot 3=48\) corner
checks suffice on a single interval. The Python verifier uses ten
subintervals and 480 checks.

[ZeroConeVertices.lean](ZeroConeVertices.lean) represents 8450 times
the matrix by its upper triangle at each corner. It proves the
coefficient identity by polynomial normalization. The integer
comparisons in `checked` reduce in the Lean kernel with no axioms.
[ZeroConeSchur.lean](ZeroConeSchur.lean) proves the elimination rule.
For a leading entry \(a>0\), a row \(v^\top\) and trailing block \(B\),
multiplying the form by \(a\) gives
\[
 (ax+v^\top y)^2+y^\top(aB-vv^\top)y.
\]
This reduces the matrix dimension at each step with integer
coefficients. No numerical pivots or floating-point comparisons
enter this proof.

## Forward bounds and variation

In \(w=-\log Q\), the [Return](ZeroConeForward.lean) assumptions
include \(b>0\), \(0<G<1\), \(V>0\), \(b\to\infty\),
\(V/U\to0\), and the inequalities at the incoming test point.
Integrating factors first give \(U,A>0\). Write
\(H=b^2/2+2-6G\). Since \((e^{-w}H)'=-6e^{-w}A/b<0\)
and \(H\) is eventually positive, \(H>0\) throughout the ray.
In particular \(b\) increases and \(b\ge13/5\).

There is a constant barrier in place of the piecewise ratio estimate.
Indeed
\[
\begin{split}
 (e^{-2w/5}(V-14U/5))'
  =e^{-2w/5}\left[
       \left(\frac{11}{10}-\frac{14G}{5b}\right)V
       +\left(\frac{98}{25}-\frac{10}{b}\right)U\right] > 0.
\end{split}
\]
The left-hand expression before differentiation is eventually
negative. Therefore \(V<14U/5\). The bounds \(G<1\) and \(H>0\)
give \(14G/5<b\), by splitting at \(b=14/5\). This shows \(U\)
decreases and yields the stated upper bounds on \(A,U,V\).

[Elapsed.correct](ZeroConeCorrect.lean) derives the fixed-\(Q\)
linearized equations for \(Z=\delta Y+2l f/b\) from the five
elapsed-time derivatives and \(l_w=-\delta b/(2b)\). Lean proves
the derivative identity for the energy and uses the matrix bound to
deduce
\[
 E(w)\ge e^{14(w-w_0)/25}E(w_0),\qquad E=Z^\top C Z.
\]
The [cap hypotheses](ZeroConeCap.lean) state the limits of the
linearized fields after subtracting \(k e^{w/2}\) in the third
coordinate, with \(k\) the right slope derivative. The supplied
rank identity makes \(k=0\) when both phase derivatives vanish.
The energy would then tend to \(-2011 L^2\le0\), where \(L\) is
the limiting warp variation. This contradicts \(E(w_0)>0\).

## Scope of the regional proof

[ZeroConeCover.lean](ZeroConeCover.lean) derives \(g<1/2\),
\(q<2/3\), \(0<w<16\) from the jet inequalities. Here \(w=p+D\)
denotes the jet parameter of the coverage calculation, distinct
from the time variable above. The module covers the domain by
the 23 panels of [zero_angular.cpp](../research/detached/zero_angular.cpp),
the 54 intervals in the jet parameter and the shifted grid of
[zero_ridge.cpp](../research/detached/zero_ridge.cpp). The angular
overlap uses \(99K_0/100<0.027498<0.027499\), with slack for the
binary64 constant in the C++ driver.

The final implication assumes all of the following inputs.

* The sign, energy and axis bounds at a regular non-affine match.
* The upper warp disk theorem, the strict outer angular derivative,
  the narrow bracket exclusion and the local derivative tests or
  terminal witnesses in the shifted grid.
* For a terminal witness, the physical trajectory and elapsed-time
  equations with endpoint limits, the strict positivity certificate,
  the phase comparison and the analytic cap rank and regularity
  implications.

There is no Lean replay here of interval time stepping, adaptive
subdivision, floating-point rounding, the geometric identification
of these fields or the compactness and transport argument. This result
covers the fixed-\(K\) proof. The separate fixed-\(q\) certificate
has a different matrix.

## Direct returns

The [return test](../research/detached/zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
uses the coordinate \(\sigma=-\log t\) with \(t=b^{-2}\). These four
supplementary modules use the prefix `PC3461.Projection.Zero.Direct`.
[Background.tangent](ZeroDirectBounds.lean) proves
\[
 |\delta h|\le 12\max\{|\delta G|,|\delta a|/8,|\delta d|/20\}
\]
at the tested cut, with \(h=bv/u\), \(a=-bA\), \(d=b^2u\).
The hypotheses are the cap equations, their tangent equations,
\(0<G<1\), positive \(t\), limit \(h\to-10/3\), limit
\(\delta h\to0\) and the cut conditions
\(t\le1/16,\ |a|<2,\ |d|<3\). In particular the theorem does
not assume that the remaining segment stays in the box tested below.
The supplied scalar functions must already describe a regular
return, including existence of the ratio \(h\) on the segment.

* [ZeroDirectBounds.lean](ZeroDirectBounds.lean) uses the sign of
  \(h_\sigma\) at last contact and the known limit to prove
  \(-4\le h\le-3\). It bounds \(|d|\) and \(|a|\) by 6 and
  \(9/2\), respectively, with rational margins.
* [ZeroDirectJacobian.lean](ZeroDirectJacobian.lean) differentiates
  the four cap equations at fixed \(t\). The identity is purely
  pointwise. Existence of a differentiable family or the linearized
  equations for an actual regular return requires a separate argument.
* [ZeroDirectRows.lean](ZeroDirectRows.lean) proves
  \(\alpha-|\beta|/12\ge 2\). When
  \(W=\delta h>\max(12|\delta G|,3|\delta a|/2,3|\delta d|/5)\),
  the three weighted absolute derivatives are at most \(37W/20\),
  whereas \(W'\ge2W\).
* [ZeroDirectReturn.lean](ZeroDirectReturn.lean) excludes a first
  failure by showing that six linear margins are nondecreasing
  before it. Consequently \(W\) would stay above its positive
  initial value, contradicting \(W\to0\). Reversal of all four
  tangent signs gives the absolute estimate. `Ray.obstruction`
  uses the identity \(b\,\delta v-h\,\delta u=u\,\delta h\) to show
  that the strict C++ return inequality excludes a regular tangent.

### Rational bounds on the cap

At \(\sigma_0\), \(t\le1/16\) and \(t_\sigma=-t\). Suppose
\(F(\sigma_0)<M\) for \(M>0\) and \(F'\le 4B t F\) whenever
\(F\ge M\). For \(0<B<16\) define \(P=1-B/16+Bt\). At a first
contact of \(FP^4\) with \(M\), \(F\ge M\) and \(P<1\), so
\[
 (FP^4)' \le 4BtFP^3(P-1)<0.
\]
This is impossible at a first contact from below. Thus
\(F(1-B/16)^4<M\) throughout. For each sign the following choices
give the required bounds, using the first row before the second.

| \(F\) | \(B\) | \(M\) | Consequence |
|---|---|---|---|
| \(\pm d\) | \(5/2\) | \(3\) | \(|d|<3(32/27)^4<6\) |
| \(\pm a+3/2\) | \(2\) | \(7/2\) | \(|a|<(7/2)(8/7)^4-3/2<9/2\) |

The two tests address different parts of the [complete order-zero
argument](../ORDER_ZERO_CONNECTIVITY.md). Neither replay treats the
C++ output as a Lean theorem.

## Replay

Run from the PC-3461 root with the pinned installation used by
[verify_projection.py](verify_projection.py).

~~~sh
python3 -B lean/verify_zero_cone.py
python3 -B lean/verify_zero_direct.py
~~~

The [fixed-slope driver](verify_zero_cone.py) rebuilds eight modules in a fresh
temporary directory, checks 27 named results, replays each module
through the Lean kernel, then exports all declarations and their
dependencies for Lean and Nanoda. The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`.
The [fixed-slope replay record](results/zero-cone.txt) includes the source hashes.
The [direct return driver](verify_zero_direct.py) checks a further
11 results in four modules using the same tools. See its
[separate replay record](results/zero-direct.txt).
