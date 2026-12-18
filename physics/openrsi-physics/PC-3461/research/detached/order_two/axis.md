# Order two from the negative inward end

**Completed negative-end case.** For \(0<K\le1/256\) every
order-two match whose central flux selects negative inward \(W\)
is a regular point of the angular projection. Together the first sweep,
the [lower \(q\) supplement](neg_low.md) and the [upper \(q\)
supplement](neg_high.md) cover all 14,336 initial squares.
The lower supplement uses bounds on the warp at the opposite axis.
The upper supplement uses the direct derivative test.

Use ordered axes, \(\Lambda=-1,\ c=1\) and \(0<K\le 1/256\).
Orient by the [central flux](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum).
This note concerns a selected left end with **negative** inward
\(W=G_{xxx}/G\). At order two the opposite end has positive inward
\(W\). Either sign of the flux-selected end can occur a priori.
The endpoint slope ratio is free.

Let \(g,p\) be the initial values of \(G,P\) in unit inward slope
and write
\[
 D=K/(2gp),\quad w=p+D,\quad q=D/w,\quad
 \lambda=G_{xx}(0)=D-2(1-g)(p-g)>0.
\]
The flux rule gives \(g<7/8,\ q>(1-q)g^3\).
The order-two [divided shot](../../../UNIFORM_SHOT.md) is \(F=I-3\).
It suffices to have \(dF|_{\ker dK}\ne0\) in one of the two
presentations by [analytic reversal](../README.md#only-one-end-needs-to-pass-the-test).

## Scope of the original sweep

The [left sweep](axis.txt) and the [right-hand alternative](bridge.md)
certify angular regularity on the closed squares in the left record.
The cells use integer coordinates in \((128g,128q)\). All statements
about angular regularity concern non-affine matches with \(K>0\).

<!-- coverage -->
The left proof covers 14,270 of 14,336 squares. In 18,090,312
terminal boxes there were 1,226,597 direct derivative tests,
1,256,097 exclusions using the right-hand alternative, and
278,153 positive left cuts. The largest depth was 41, with
1,345,406,510 sampled states. The counts describe interval tests. They
do not count solutions.

The original sweep left the following 66 squares. Both supplements now cover them.
Each integer range denotes an interval of possible coordinates with
the displayed endpoints. Taking the union of the closed rectangles
gives a conservative enclosure. Edges shared with tested squares
are already covered.

| \(128g\) | Remaining ranges of \(128q\) |
|---|---|
| 0–1 | 84–90, 112–128 |
| 1–2 | 83–95, 112–128 |
| 2–3 | 112–128 |

Before the supplements, a hypothetical exception in this flux orientation had to satisfy
\[
  0<128g<3,\qquad 83<128q<95\quad\text{or}\quad112<128q<128.
\]
The lower \(q\) band also requires \(128g<2\).
The panel counts do not give a probability or a measure
of such exceptions. They do not establish connectivity on their own.

This is a computer-assisted argument outside Lean. The right sweep is
an ingredient of the proof on some left cells. It uses the opposite
end of the same profile.

## Common exclusions and the direct derivative

Use
\[
 \frac{dx}{ds}=\sqrt Q,\quad A=\sqrt Q G_x,\quad
 r=Q_x/\sqrt Q,\quad b=-r,\quad
 U=QG_{xx}=\lambda u,\quad V=Q^{3/2}W=-\lambda v.
\]
The [jet and interior bounds](../positive_orders/README.md#2-the-test-at-a-return)
apply at all orders, including \(G\in(0,1),\ GP>0,\ 0<w<48\).
Apply the [three flux-based exclusions](../positive_orders/next_sweeps.md#flux-orientation)
wherever their interval signs hold. Along an actual match the ordered
quadrants of \((u,v)\) are
\[
     (+,+),\ (-,+),\ (-,-),\ (+,-),\ (+,+),\ (-,+).
\]
Indeed \(v_s=10u-3rv/2\) fixes the sign of \(u\) at each of the two
nodes. The sign of \(G_{xxx}\) makes \(G_{xx}\) strictly monotone
between consecutive nodes or axes, and the final curvature is negative.
At each sampled time the algorithm retains the earliest compatible
closed quadrant at or after the previously retained one. This is
a lower bound on the true index, so skipping a zero cannot cause
an erroneous rejection.

At \(b\ge3\) the [regular cap bounds](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
give \(u<0,\ v>0,\ h=bv/u\in[-6,-2]\).
At \(b\ge4\) use \(-4\le h\le-3\). The right inward curvature is
negative, so the [unrestricted cap derivative estimate](../positive_orders/next_cap.md)
applies. The strict test is
\[
 |b\,\delta v-h\,\delta u|>
 12 |u|\max\{|\delta G|, |b\delta A|/12,
                 |b^2(\lambda\delta u+u\delta\lambda)|/30\}.
\]
The variations are corrected to fixed \(b\). If the test passes at
a match the variation cannot be regular at the far end, proving the
required nonzero angular differential.

## Comparing the same moving node

The additional test uses the two variations
\[
 \chi:(\delta g,\delta q,\delta w)
        =(-g,-3q(1-q),(2-3q)w)/16
\]
in their respective inward unit-slope normalizations. Both preserve
\(K\) and their initial \(g^2p\). Write \(*\) for the second zero of
\(W\) from the left. If both full angular differentials vanish, the
[cap rank identities](bridge.md#why-the-alternative-suffices-for-a-paired-test)
force the variations at \(*\) to be proportional by a nonzero scalar.
In particular the two pairs
\[
 (\delta b_*,\delta l_*),\qquad l_*=\log\sqrt{Q_*},
\]
measured at this moving node must be proportional. The slope
normalization on the right has zero first variation, so the use of
\(l_*\) here is legitimate.

A left sample with \(V>0\) lies strictly between the two nodes.
The [local integrator](axis_node.hpp) can enclose the next node from
such a sample. It requires \(U>0\) at the start and verifies \(U>0\)
wherever a zero can occur. It uses eleven variables consisting of the
physical state in the current inward direction, its five derivatives,
and \(l=\delta\log\sqrt Q\) at fixed elapsed time. If these have
vector field \(f\), a step of length \(h=1/64\) first seeks a closed
box \(T\) about the starting enclosure \(X\) satisfying
\[
              X+[0,h] f(T)\subset\operatorname{int} T.
\]
This follows coordinatewise from the strict radius checks. The
first-exit argument encloses the whole step. Its endpoint lies in
\[
     X+h f(X)+\tfrac12 h^2 Df(T)f(T).
\]
At most 17 such steps are taken. A terminal strictly negative \(V\)
is required. At a possible zero \(V_s=-10U<0\), so there is exactly
one zero. All boxes that may contain it are included in the output
hull. No equality test on a numerical root is needed. The correction
to a moving zero adds \(\delta V/(10U)\) times the field. In particular
in the left orientation
\[
 \delta b_*=-\delta r-\frac{\delta V}{10U}(6G-2-r^2/2),\qquad
 \delta l_*=l+\frac{r\,\delta V}{20U}.
\]
These node steps serve only to enclose the section, and the principal
integration continues from its own state.

### Forcing the right cut

Suppose both angular differentials vanish. Two left tests can force
the second alternative of the [right sweep](bridge.md#the-two-alternatives).

1. At the node, verify
   \(G_*>.48, A_*>0, U_*>0, b_*>1.5\), with
   \(A_*>.025\) or \(b_*>1.7\).
   Also verify at least one of
   \[
     (\delta b_*>0,\ \delta l_*<0),\qquad b_*>2.5,\qquad G_*>.85.
   \]
   The derivative signs contradict proportionality to a pair of two
   strictly positive entries. Each other condition by itself excludes
   the first right alternative.
2. At a sample strictly between nodes, verify
   \(A,U,V>0,\ G>.65,\ b>2.5\).
   Then \(G_{xx}\) increases up to \(*\), so \(G_x>0\) and \(G\)
   increases there. If \(b\) drops to \(2.5\), the first contact has
   \(b_s=b^2/2+2-6G\le0\), giving
   \(G\ge(2.5^2+4)/12>.85\). From that contact to the node it cannot
   reach \(1.7\). Indeed with \(a=A/G>0\) and
   \(z=(\log(GP))_s\), the [energy identity](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
   at \(r=-1.7\) gives
   \[
   6G-4 < r(a+z)-a^2+az-z^2
     \le r^2/4+3ra/2-3a^2/4\le1.7^2/4,
   \]
   contradicting \(G>.85\). Thus the node satisfies the required
   conditions of the right sweep, and \(b_*>2.5\) or \(G_*>.85\).

In either event there must be a right cut \(R\) with
\[
 G_R>.85,\qquad 2.40<b_R<2.83,\qquad U_R<0,\qquad -2<V_R<0,
 \qquad B(Z_R)<0,
\]
using the fixed-\(Q\) field and matrix in [the right proof](bridge.md).
Apply the [two early exclusions](../positive_orders/positive_end.md#relaxed-left-cut)
from the current sample onward. They apply because \(V>0\) at the
sample producing either test, hence just one zero of \(W\) remains.
The second exclusion can also apply at the node itself using
\(A_*,U_*>0\).

There is one more exclusion on the final lobe. If
\(V,U<0, A>0, G<.85\), the sample must precede \(R\), since
\(G_x\) decreases after \(R\). As \(G_{xxx}<0\), at distance
\(d\sqrt Q\) to the right of the sample, using \(Q\) at the sample,
\[
           G_{\rm later}\le G+Ad+Ud^2/2\le G-A^2/(2U).
\]
A strict upper bound below \(.85\) is impossible.

Finally a cut \(L\) with \(G_L>.65,\ b_L>2.35,\ 0<A_L<.17,\)
\(0<U_L<.14,\ B(Z_L)>0\) contradicts the right cut by the
[extended quadratic form](../positive_orders/limit_cone.md).
After the sample establishing the test there is just one final
curvature zero, with strictly positive curvature at the sample
and negative curvature at \(R\). Thus \(L\) must precede \(R\)
even if \(V_L\le0\). The proof uses no bound on the time separating
the cuts.

## Final ratio bounds

For the additional sweep, in quadrant six set \(j=V/U>0\).
Here \(U,V<0\) up to the right axis and
\[
       j_s=-10+5bj/2-Gj^2.
\]
We have \(j>(12/5)/\max(1.5,b)\). Near the axis
\(bj\to10/3\). At contact with the proposed barrier \(c/\max(1.5,b)\),
\(c=12/5\), the derivative of the difference is strictly negative.
For \(b\le1.5\) it is at most \(-10+5c/2\), and for \(b\ge1.5\)
it is at most \(-10+3c+2c/1.5^2\), using the equation for \(b_s\).
Both one-sided tests hold at the join.

If in addition \(A<0\) and \(b_s>0\), then \(G_x\) decreases,
\(G\) decreases and \(b\) increases to the axis. Indeed
\(b_{ss}=b b_s-6A>0\) at any zero of \(b_s\).
For any \(z>0\) with \(-10+5bz/2-Gz^2>0\) at the sample,
this inequality persists and \(j>z\) would prevent the required
limit \(j\to0\). These exclusions use only strict interval signs.

## Replay

The two builds of [axis.cpp](axis.cpp) use the
[tilted cover and rounding rules](../positive_orders/README.md#3-interval-cover-and-arithmetic)
with trial rank two. In the direct build, the shooting direction
and degree-12 or degree-22 initial series are those of the order-one
test, with step numerator .34 at \(g_c<1/16\) and .42 elsewhere.
The additional build with <code>PC3461_TWO_BRIDGE</code> uses
\(\chi\), the degree-22 series including log scale and step numerator
.334. Its third-coordinate split weight is 32. In the two squares
starting at \((0,98)\) and \((0,99)\) in grid units the additional
build uses .29 and weight 92. Both builds use at most 43 dyadic
bisections. For a single square with parallel workers the program
may distribute subtrees at depth 18 to different workers. Each keeps
the original tilt and starts at depth 18 with the same box. The aggregate record follows the same convention as
the order-one record. A <code>BRIDGE</code> row precedes an additional
build result and reports the number of conditional exclusions in
the node column and the number of left cuts in the tangent column.
The [driver](axis.py) checks the exact tiling and arithmetic and
repeats the right and left adaptive integrations.

~~~sh
python3 -B research/detached/order_two/axis.py --jobs 8
~~~

Use <code>--records-only</code> for the algebraic and tiling checks
without integrations, or <code>--left-only</code> to rerun just the left
integrations after a separate right replay.

To run an individual left square, supply the integer coordinates of
its lower corner. For example, to try the square starting at
\((128g,128q)=(0,98)\), run

~~~sh
python3 -B research/detached/order_two/axis.py --cell 0 98
~~~

This mode uses the recorded right alternative and the additional
left build. Add <code>--direct</code> for the direct build.
A trial does not update the record.
