# Order zero · The derivative of the endpoint slope in Lean

15 December 2026

There are two new local tests for ruling out a stationary slope
ratio. They address different parts of the order-zero argument.

| Test | Lean conclusion | Extra data required at the cut |
|---|---|---|
| [Long returns on a limiting face](ZeroFaceCorrect.lean) | The terminal slope derivative is nonzero for a nonzero tangent in the tested plane | A strict Gram certificate, a match to one of two types of right endpoint and the differentiated endpoint expansion |
| [Direct returns for \(b\ge5\)](ZeroStripFree.lean) | The terminal log slope derivative is nonzero if the specified interval excludes zero | A strict margin for the second column, the normalized tangent at the cut and a bound on its log slope interval |

The statements are implications from the indicated differential
equations, regularity data and numerical inequalities. The proofs
verify the **continuous** matrix inequalities and the analytic
estimates used after arriving at a cut. The adaptive interval
integrations to the cut remain outside Lean. The global counting
argument, geometric reconstruction, differentiability in the initial
parameters and identification of the cap data also remain external.

## 1. Long returns

Use the variables of [the limiting-face proof](../research/detached/zero_faces.md).
The namespace is `PC3461.Projection.Zero.Face`. The main result
is `terminal_test`. Its independent variable is \(w=-\log Q\).
Take \(b=-Q_x/\sqrt Q\) and select one of the following rows.

| Form | Lower bound on \(G\) | Lower bound on \(b\) | Upper bound on \(A\) | Upper bound on \(U\) |
|---|---:|---:|---:|---:|
| \(C\) | 3/5 | 9/4 | 6/25 | 9/50 |
| \(E\) | 4/5 | 5/2 | 7/50 | 1/10 |

Assume \(A,U>0\) at the cut, \(0<G<1\), \(b,V>0\) on the ray,
the five background equations, \(b\to\infty\) and \(V/U\to0\).
[Return.box](ZeroFaceForward.lean) propagates the selected row and
proves \(12G\le b^2+4\) and \(V\le3U_{\max}\).
The proof uses two constant barriers. The ratio \(V/U\) is below
\(59/20\) throughout and below \(14/5\) once \(b\ge23/10\).
At any nonnegative maximum of \(V-jU\) for the corresponding
constant \(j\), the differential equations force a positive
derivative. The assumed endpoint limit precludes escape through
the far end. These bounds give \(GV<bU\) and hence decreasing \(U\).

Let \(D_6\) be the derivative of the five equations at equal \(Q\),
extended with row \((0,0,-1/b^2,0,0,1/2)\). For each form \(M\),
[Box.positive](ZeroFaceBoxes.lean) proves

\[
                  D_6^\top M+M D_6-\tfrac{14}{25}M\succ0.
\]

The proof uses a different subdivision from the [Python check](../research/detached/verify_zero_faces.py).
Here are the exact intervals used by Lean.

| Form | Breakpoints of \(450/b\) | Upper bounds on \(100G\) in interval order |
|---|---|---|
| \(C\) | 0, 174, 185, 194, 199, 200 | 100, 90, 83, 79, 76 |
| \(E\) | 0, 176, 180 | 100, 88 |

The variable \(450/b\) runs in the indicated range because \(b\)
is bounded below. The upper bounds on \(100G\) follow from
\(G\le1\) and \(12G\le b^2+4\). There are 16 vertices in the four
fields and three Bernstein coefficients for the reciprocal coordinate.
The [integer checks](ZeroFaceVertices.lean) therefore take
\(7\cdot16\cdot3=336\) matrices in total. They reduce in the
kernel without axioms. The [six-variable elimination](ZeroFaceSchur.lean)
uses the sparsity of the last row, then applies the earlier
[five-variable elimination](ZeroConeSchur.lean).
[The score identity](ZeroFaceScore.lean) and [interpolation](ZeroFaceMatrix.lean)
connect the integer polynomial to the actual rate with the
positive scale factor \(2025000000\).

[Linear.exponential_bound](ZeroFaceGrowth.lean) gives
\(E(w)\ge E(w_0)\exp(14(w-w_0)/25)\) for the quadratic energy.
[Gram.positive](ZeroFacePlane.lean) transfers the certified Gram
inequalities from any two linear combinations of the initial columns
back to **every** nonzero parameter direction. This includes the case
where the preconditioning coefficients have been rounded. The two
positive diagonal lower bounds and an absolute cross-term upper
bound have to be valid for the real columns.

[The position calculation](ZeroFacePosition.lean) differentiates
\(GP\), \(S=(GP)_s\) and the quotient for \(X=x/\sqrt Q\). It gives
\(X_w=1/b+X/2\) from the two stated rate equations and verifies the
last row. [Elapsed.correct](ZeroFaceCorrect.lean) changes the six
tangent equations to variations at fixed \(Q\). The final implication
uses the differentiated end position \(-k\) or \(k/2\) for terminal
slope derivative \(k\), and the expansion
\(\delta X=\delta x_R/q+qR\), where \(q\to0\) and \(R\) has a
finite limit. At \(k=0\) the sixth component tends to zero and the
five remaining cap limits give nonpositive limiting energy. This
contradicts strict positivity and growth.

## 2. Direct returns

The [direct cap proof](ZERO_CONE.md#direct-returns) used a factor 12.
The namespace `PC3461.Projection.Zero.Strip` sharpens this bound on
the shorter segment used in [freeSlope](../research/detached/zero_strip.cpp).
Write \(t=b^{-2}\), \(T\) for its value at the initial cut and
\(w=-\log t\). For \(T\le1/25\), put

\[
 Z(t)=\max\{|\delta G|,|\delta a|/8,|\delta d|/20\},\qquad
 H=1-2(6G-2)t .
\]

[The row estimates](ZeroStripRows.lean) give
\(H\ge17/25\) and \(\alpha-|\beta|/3\ge5/4\) for the last row.
[The comparison proof](ZeroStripReturn.lean) now yields
\(|\delta h|\le3Z(t)\) at **every** later cut.
[Segment.growth](ZeroStripGrowth.lean) bounds the three weighted
derivatives by \(30tZ(t)\) and proves
\[
                   Z(t)\le Z(T)\exp(30(T-t)).
\]
All these conclusions follow from the background hypotheses in
[ZeroDirectBounds](ZeroDirectBounds.lean), the four variational
equations, \(T\le1/25\) and \(\delta h\to0\) at the axis.

Let \(T\le\tau\le1/25\) so a numerical upper enclosure can be
used in the error bound. With \(H_*=1-8\tau\) and
\(A=8/H_*+54\tau/H_*^2\), [Segment.warp_change](ZeroStripPrimitive.lean)
gives
\[
    |\delta G(t)-\delta G(T)|
       \le A Z(T)\frac{e^{30(T-t)}-1}{30}.
\]
Write \(D\) for the log scale variation at fixed \(b\), and
\(I\) for the primitive initially zero with
\(I_w=6t/H^2\). Assume \(D_w=-I_w\delta G\) and finite limits
\(D\to L\), \(I\to i\), \(t\to0\).
[Segment.log_error and Segment.coefficients](ZeroStripSlope.lean) prove

\[
  \frac{6T}{1+4T}\le i\le\frac{6T}{1-8T},\qquad
  \left|L-(D(T)-i\,\delta G(T))\right|\le
  \frac{6AZ(T)}{H_*^2}\frac{e^{30\tau}-1-30\tau}{900}.
\]

The proof compares differentiated primitives and passes to the
limit. [Segment.free_slope](ZeroStripFree.lean) also formalizes the
scalar normalization used to test this inequality. For a column
\(P\), write \(N(P)=b\delta v-h\delta u\) and \(Z(P)\) for the
weighted norm. If \(m=|N(Q)|-3|u|Z(Q)>0\), then \(Q\) cannot be
the regular column. For a regular variation written \(P+kQ\) the
test automatically restricts
\[
          |k|\le (|N(P)|+3|u|Z(P))/m .
\]
Here \(P\) can already include an arbitrary center shift. Exclusion
of zero by the displayed log slope estimate for the resulting
parameter interval proves \(L\ne0\). The interval enclosures for
the two input columns and their identification with a normalized
tangent are hypotheses.

## Reproduction

Run from the PC-3461 root with the pinned tools used by
[the previous guide](ZERO_CONE.md#replay).

~~~sh
python3 -B lean/verify_zero_face.py
python3 -B lean/verify_zero_strip.py
~~~

The [six-state driver](verify_zero_face.py) also compares all 72
entries of the two integer forms with the C++ arrays. See the
[33-result replay](results/zero-face.txt). The [direct driver](verify_zero_strip.py)
checks [20 additional results](results/zero-strip.txt).
Both drivers rebuild their dependencies in a temporary directory,
treat warnings as errors, check the named axiom reports and run
the kernel on every module. They export each new batch and replay
the resulting declarations with Lean and Nanoda. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.
