# The C–C regularity test through order eleven

Use the ordered axes and notation of the [energy theorem](CC_ENERGY.md).
At \(K=0\), put \(f_i=\min(\lambda_i,1/\lambda_i)\) with
\(\lambda_i=(P/G)_i\) at each C end, and \(f=\min(f_L,f_R)\).

**Theorem.** At every order, a minimizing endpoint gives regular
coordinates \((f_i,K)\) if \(f\le511/512\). The match is transverse
and on the component reaching both unbounded log-slope ends.
All sufficiently nearby positive profiles are attached to Kerr
at their own level and regular for angular projection.

Every non-affine C–C match with \(f\ge511/512\) has order at
least twelve. Hence at order eleven the preceding regularity
conclusions hold on the **entire** C–C locus. Together with
[the previous result](CC_TWELVE_ZEROS.md) this gives the
small-positive-\(K\) diagram through order eleven.

## 1. The new radial interval

Only \(255/256\le f\le511/512\) needs a radial test. Orient a
minimizing axis first. Use the [previous derivative sweep](CC_ENERGY.md#4-testing-the-radial-derivative)
on sector 255 with 32 equal parts, retaining exactly the first 16
in each pair. The initial \(f_L\) intervals are
\[
       [i/8192,(i+1)/8192],\qquad i=8160,\ldots,8175 .
\]
All shear and splitting bounds are unchanged. The energy bound is
now \(E<1/160\), so \(|a|<.083\) and \(|H|<.08\), where
\(a=L-1,\ H=(\log L)_t\). Add two consequences of
[the central estimates](CC_ENERGY.md#3-an-explicit-distance-from-the-affine-corner-at-fixed-order).

* If \(R>.525\), then \(p>1\). Indeed \(R\) is smaller than .525
  between the two maxima of \(Q\), and negative after the second.
  Before the first maximum \(G<1/3,\ p>0\). If also \(p\le1\),
  the identity for \(6G\) gives \(6G\ge3-.083-2(1+.08+1/160)/3>2\),
  impossible. Reverse the signs for \(R<-.525\).
* If \(R>0,\ 0<p<1\), the same inequality gives \(G>1/3\).
  Hence \(p<E\) by [the common-sign estimate](CC_ENERGY.md#2-the-shape-of-the-central-portion).
  For \(R<0,\ -1<p<0\) one obtains \(-p<E\) by reflection.
  The code uses the interval upper bound
  \(H^2+a^2/\min(1,L)\) for this test.

The [checker](cc_order_eleven.py) constructs the translation unit
from [the earlier worker](cc_confined.cpp). The retained .60001
test, originally used on sector 254, is redundant on sector 255
because the .52501 test already implies it. Each test above can
only exclude a reference state. The tangent, terminal gates and
long-passage estimates are unchanged. All 32 rows pass, including
the final pair-4 interval where a preliminary run stopped at
8.5 million steps. The final calculation uses the original
32-million-step budget per row.

The [descent and counting proof](CC_MINIMUM.md#3-reaching-the-outer-charts)
therefore applies through \(511/512\). In particular every compact
component, nontransverse match or C–C limit of detached profiles at
fixed order must satisfy
\[
                 511/512<\lambda_L,\lambda_R<512/511.
\]

## 2. Twelve zeros of the logarithmic derivative

Suppose \(f\ge511/512\). Use the same central point defined
by the unique zero of \(p-(R+8R^3)E\) in \(G\ge1/3\) as in
[the separating argument](CC_TWELVE_ZEROS.md#1-a-point-shared-by-the-two-orientations).
This time count **six zeros of \(H\)** strictly before that point
from each axis. The duration test already gives six such zeros
by the corrected angle bound, before the use of Rolle's theorem
in [the previous proof](CC_TWELVE_ZEROS.md#2-counting-on-a-segment-from-one-axis).
For the sign test use \(d=Q(\log L)_x/2\), which has the sign
of \(H\) in the interior. Since \(d(0)=0,\ d_x(0)=1-\lambda_L\),
the initial sign of \(H\) just inside the axis is positive in
pair 4 and negative in pair 5. Reflection gives exactly the
same rule from the other axis. Six strict alternations suffice,
ignoring every sample that could be zero.

For both pairs, use initial \(f_i\) intervals
\([j/d,(j+1)/d]\) in the following order. The denominator of
\(\theta\) in the actual jet boxes is \(d/2\) or \(2d\) respectively.

| \(d\) | Inclusive indices \(j\) |
|---:|---|
| 65,536 | 65,408–65,411 |
| 16,384 | 16,353–16,359 |
| 2,048 | 2,045–2,047 |

The ranges join exactly at \(16353/16384\) and \(2045/2048\).
They cover \([511/512,1]\). All 28 rows pass.
The modified [counting worker](cc_twelve_zeros.cpp) uses shorter
dyadic steps and earlier subdivision near the sixth sign change.
Those changes affect only the choice of samples. Its proof relies
on the same strict interval predicates and disjoint open segments.
No lower bound on the nonzero initial amplitude is needed.

Thus \(H\) has at least twelve interior zeros. Its zero set equals
that of \(d\), which has **exactly \(n\)** zeros in the C–C case
by [interlacing](SIMPLE_ENDS.md). This proves \(n\ge12\).

## 3. Consequences and replay

At order eleven the radial proof now exhausts both signs.
Apply the [topology and fixed-level argument](CC_TWELVE_ZEROS.md#4-topology-and-small-positive-angular-levels).
Each signed C–C locus is a smooth line. Each strictly intermediate
\(f\) occurs exactly twice, and the unique maximum is fixed by
reflection. For every sufficiently small positive \(K\) the
completed ordered fiber is a circle. Removing the two affine
resonances leaves two open intervals, one per sign, each with
one reflection-fixed point. A detached component at this order
would be compact in the positive non-affine locus. This still
leaves intermediate positive angular levels open and gives no
numerical width for the small-level strip.

~~~sh
python3 -B cc_order_eleven.py
python3 -B cc_order_eleven.py --replay --jobs 6
~~~

Use assertions and SymPy. The default checks the changes to
the two workers, generated source digests, comparison margins,
coverage and the [saved rows](cc_order_eleven_replay.txt).
The replay option recompiles both with the [strict arithmetic
flags](SIMPLE_RAYS.md#7-arithmetic-and-replay) and compares all
outputs. Earlier inputs have their own replays in the linked
proofs. Neither these analytic arguments nor the interval
certificates are formalized in Lean.

| Test | Rows | Boxes visited | Propagated | Trial steps |
|---|---:|---:|---:|---:|
| Radial derivative | 32 | 376,518 | 188,051 | 103,296,589 |
| Zeros of \(H\) | 28 | 16,264 | 8,006 | 16,602,550 |

The rows start with the verdict, pair and angular index. Between
the propagated and trial-step counts the radial rows give transfers
and the oscillation rows give the numbers of sign and duration
tests passed in accepted probes.
