# Twelve zeros in the last C–C rectangle

**Theorem.** In a non-affine C–C match at \(K=0\) let
\(\lambda_i\) be the two endpoint values of \(L=P/G\) and put
\(f=\min_i\min(\lambda_i,1/\lambda_i)\). Then
\[
                  f\ge255/256\quad\Longrightarrow\quad n\ge11 .
\]
Here \(n\) counts the interior zeros of \(G_{xxx}/G\).
This resolves the remaining C–C regularity test at orders
**seven, eight, nine and ten**. In particular at each of these
orders, for every sufficiently small positive \(K\), the
completed ordered fiber is a circle with two marked affine
resonances and exactly one open arc of each sign.

The new step is to count six zeros of \(L-1\) from *each* axis
up to a common point strictly inside the profile. The common
point has to be defined independently of the orientation.
[Interlacing](SIMPLE_ENDS.md) then gives \(n+1\ge12\).
This uses the energy estimate and the reference flow only.
No radial derivative estimate inside the last rectangle is required.

## 1. A point shared by the two orientations

Use [proper time and angular energy](CC_ENERGY.md#1-a-bound-on-the-entire-profile)
and assume \(f\ge255/256\). Write \(q=\sqrt Q\), \(R=(\log q)_t\),
\(a=L-1\), \(H=(\log L)_t\), \(p=(\log(G^3L))_t\),
\(Z=(p^2+pH+H^2)/3\). We have
\[
 \begin{aligned}
  E&=H^2+2(a-\log(1+a)), & E_t&=-2RH^2,\\
  p_t&=Rp-Z, & R_t&=(1-a)/4-R^2+Rp-Z/2,\\
  6G&=3-a+4Rp-2Z, & (p/q)_t&=-Z/q .
 \end{aligned}
\]
In particular \(0<E<1/160,\ |a|<.083,\ |H|<.08\).
The [shape theorem](CC_ENERGY.md#2-the-shape-of-the-central-portion)
gives a single central interval \(G\ge1/3\). At its left endpoint
\(R<0,\ p>0\) and at the right endpoint \(R>0,\ p<0\). On this
interval, when \(R\ge0,\ p\ge0\), the proof of (3) there gives
\[
 p<b(R)E,\qquad
 b(R)=\begin{cases}1-2R+2R^2&R\le1/3,\\5/9&R\ge1/3.\end{cases}
\]
This includes the constant part of the bound, which we need below.

Put
\[
             B(R)=R+8R^3,\qquad D=p-B(R)E.
\]
There is exactly one zero of \(D\) on the central interval.
Indeed \(D\) is positive at the left endpoint and negative at
the right. Reflection of the time coordinate negates \(D\).
For \(R\ge1/3\) we have \(D<0\), since
\(B(1/3)=17/27>5/9\). By reflection \(D>0\) if \(R\le-1/3\).

At a zero we therefore have \(|R|<1/3\),
\(p=BE,\ |p|<(17/27)/160\). Since \(Rp\ge0\),
\[
 R_t\ge (1-.083)/4-R^2-
 \big[((17/27)/160)^2+((17/27)/160)\cdot.08+1/160\big]/6
 >.228-R^2 .
\]
Differentiation and \(Z\ge H^2/4,\ H^2\le E\) give
\[
 D_t/E=RB-B'R_t-Z/E+2RBH^2/E
 \le\max(RB,3RB-1/4)-B'R_t<0 .
\]
For the strict inequality put \(x=R^2\). Both
\[
 (1+24x)(.228-x)-(x+8x^2),\qquad
 (1+24x)(.228-x)-3(x+8x^2)+1/4
\]
are concave and positive at 0 and \(1/9\). Thus every zero
crosses strictly downwards, proving uniqueness. Write \(t_*\)
for this point. The condition \(G>1/3,\ D>0\), tested from either
axis, certifies that we are **strictly before** \(t_*\) in that
orientation. The two open segments so identified are disjoint.

## 2. Counting on a segment from one axis

The [verifier](cc_twelve_zeros.cpp) uses either of two sufficient
tests at a sample before the common point.

1. Starting with the strict sign of \(a\) at the axis, six changes
   of strict sign have already been witnessed. An interval containing
   zero is ignored. This gives six distinct zeros before the sample.
2. A previous sample had \(R<0\), elapsed time from that sample is
   at least 23, and the current sample has \(R<0,\ p>0\).
   To see why this suffices, \(p/q\) is nonincreasing, so \(p>0\)
   throughout the segment. The three critical points of \(Q\)
   have the order maximum, minimum, maximum. Since the sample
   lies in the central interval with \(R<0\), it precedes the
   middle minimum. The earlier sample with \(R<0\) must already
   be past the first maximum.

In the second test the whole segment lies between the two maxima.
By the [time estimate](CC_ENERGY.md#3-an-explicit-distance-from-the-affine-corner-at-fixed-order)
we have \(-.525<R<0\), \(R_t\le.2745-R^2\).
For \(h=\sqrt q H\) and a continuous lift
\(\phi=\arg(h_t+.99i h)\), that proof gives
\((\phi-R/(2\cdot.99))_t>.85\). Consequently
\[
       \Delta\phi>.85\cdot23-.525/(2\cdot.99)>6\pi .
\]
There are at least six distinct interior zeros of \(H\) before
the sample. At these zeros and at the initial axis,
\(d=Q(\log L)_x/2\) vanishes. Since \(d_x=1-L\), Rolle's
theorem on the six successive intervals gives six zeros of
\(a\) before the sample. The duration test still applies as
the initial amplitude tends to zero, with every actual match
non-affine.

## 3. Finite cover and exclusions

Use the [same axis jets and flow](CC_ENERGY.md#1-a-bound-on-the-entire-profile)
as in the energy sweep. For \(1020\le i<1024\), cover
\(\theta\in[i/d,(i+1)/d]\) as follows.

| Pair | \((p_0,D_0)\) | \(r\) | \(d\) | Starting \(f_i\) | Axis sign of \(a\) |
|---|---|---|---:|---|---|
| 4 | \((r,r\theta)\) | \([0,8]\) | 512 | \(\theta/2\) | Negative |
| 5 | \((r\theta,r)\) | \([0,64]\) | 2048 | \(2\theta\) | Positive |

Here \(D_0\) denotes the second jet, unrelated to the function
\(D\). Both families cover \([255/256,1]\) in the starting
endpoint coordinate. Actual endpoints have \(f_i<1\). The
generating rectangles may include the boundary \(f_i=1\) or
\(r=0\), but no zero count is asserted for those limiting data.

The jet bound, initial series, [earlier exclusions](SIMPLE_RAYS.md#3-earlier-exclusions)
and proper-time advance are unchanged. In the code \(g\) encloses
\(6G\). The following additional tests use necessary conditions for a match.

* If \(p>0\), then \(R>-.525\). In the central interval this
  follows from the time estimate. On the first outer portion
  \(R_t=(3G-1)/2-R^2<0\), so \(R\) is bounded below by its
  value at the first crossing. On the last outer portion \(p<0\).
* If \(R>0,\ 0<p<1\), we have \(6G\ge3-.083-2(1+.08+1/160)/3>2\).
  Hence \(p<E\) by the central estimate.
* The lower bound \(H^2+a^2/\max(1,L)\) cannot exceed \(1/160\).

The upper bound \(H^2+a^2/\min(1,L)\) and the lower bound
are evaluated outwards. For the test \(D>0\) the code uses
\(B\) at the upper endpoint of \(R\) and both extremes of the
energy enclosure, since \(B\) is increasing and \(E\ge0\).
It may also accept the strict bound \(R<-.334\) within
\(G>1/3\) by §1. All time increments are exact dyadics.
On subdivision both children inherit the sign and time history.
Counting a sample again cannot add a change of sign. A step limit
or an inconclusive integration requires both initial subdivisions
to pass. No part of the count assumes that an integration reaches
the other axis.

Both orientations pass in every sector. Each contributes at least
six zeros of \(a\) on its own open segment, proving the theorem.

## 4. Topology and small positive angular levels

Fix any order from seven through ten and either allowed first
sign. Every C–C match has \(f<255/256\). The [radial derivative
test](CC_ENERGY.md#4-testing-the-radial-derivative) therefore gives
transversality and local coordinates \((f_i,K)\) for every
minimizing endpoint, including either in a tie. Every point lies
on the unique component with two unbounded slope-ratio ends by
[the boundary topology theorem](DETACHED_CONNECTIVITY.md) and
[descent to the outer charts](CC_MINIMUM.md#3-reaching-the-outer-charts).
This component is a smooth line.

Along that line \(f\) tends to zero at both ends. It has no
local minimum, since each minimizing endpoint coordinate at a
local minimum would itself have a local minimum and hence zero
derivative. Thus it has one maximum, necessarily at a tie, and is
strictly monotone on either side. Each strictly intermediate
value occurs exactly twice. The same argument gives these counts
on the previously established C–C lines through order six.

The [continuation and exhaustion argument](CC_ORDER_TWO.md#5-connectivity-and-the-fixed-level-count)
now applies at each of the four new orders. Specifically, all
C–C limits have product charts, and their nearby positive
profiles are attached at fixed \(K\) by the energy theorem.
The [compactness alternatives](ADS_COMPONENTS.md) have no
exceptional \(L=0\) limit at these orders. The large-ratio,
A–C and B–C charts cover the other alternatives just as at
[order four](CC_ORDER_FOUR.md#3-matching-and-topology) and
[order five](CC_ORDER_FIVE.md#4-counting-the-matches-and-continuing-to-positive-levels).
Any sequence of unaccounted profiles with \(K\downarrow0\)
would contradict these alternatives.

Thus for sufficiently small positive \(K\), projection is regular
and the completion of each signed fiber by its two resonances
is a compact one-manifold with boundary, every component meeting
the boundary. The [fixed-level path](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
joins the two resonances. This gives a single closed interval per
sign and a circle after joining the signs. Reflection exchanges
the signs at orders eight and ten. At seven and nine it preserves
each sign and exchanges the two boundary points, so has one
fixed point in each open arc. Any detached component at these
orders is consequently compact in the positive non-affine locus
by the same fixed-order compactness argument.

Taking the minimum with the previously established widths gives
one common positive width through order ten. **No numerical width
is obtained.** Compact detached components at intermediate levels
are still possible. The [subsequent order-eleven proof](CC_ORDER_ELEVEN.md)
extends these conclusions by one more order. A detached component
accumulating at \(K=0\) would therefore require order at least twelve.

## 5. Reproduction

~~~sh
python3 -B cc_twelve_zeros.py
python3 -B cc_twelve_zeros.py --replay --jobs 4
~~~

The [checker](cc_twelve_zeros.py) needs SymPy and assertions.
It verifies the symbolic derivative, rational inequalities and
dyadic coverage, audits the earlier energy and derivative logs,
and checks the new source digest and [stored rows](cc_twelve_zeros_replay.txt).
The second command also rebuilds the C++ test with the
[strict arithmetic flags](SIMPLE_RAYS.md#7-arithmetic-and-replay)
and reproduces all eight rows. Earlier numerical inputs can be
rebuilt separately as in [the energy proof](CC_ENERGY.md#5-replay-and-scope).
The new calculation is outside Lean.

| Rows | Initial boxes visited | Propagated | Sign tests passed | Duration tests passed | Trial steps |
|---:|---:|---:|---:|---:|---:|
| 8 | 4,424 | 2,176 | 10,603 | 344 | 2,723,648 |

After verdict, pair and angular index, the rows record the last
five columns. One propagated initial box can have many terminal
subdivisions. The two stop counts concern accepted probes only.
