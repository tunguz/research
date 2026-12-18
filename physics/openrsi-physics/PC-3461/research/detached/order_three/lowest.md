# Order three below 1/256

The [next comparison](next43.md) closes all 43 squares left by this step.

Use ordered axes, \(\Lambda=-1,\ c=1\), free endpoint slope ratio
and the [central-flux choice of axis](reversal.md#flux-selected-axis).
Write \(g=G(0),\ p=P(0),\ w=p+K/(2gp)\) and \(q=1-p/w\)
in the normalization \(Q_x(0)=1\). Then \(K=2gq(1-q)w^2\).

## Completing the interval from 1/512 to 1/256

For both signs, every non-affine order-three match in the closed
interval has a nonzero derivative of the divided shot \(I-4\) along
the fixed-\(K\) plane at the selected axis. This applies to all
matches, including any that could not be reached by continuation
from a known family. The [one-end criterion](../README.md#only-one-end-needs-to-pass-the-test)
and [flow preserving the Kerr marks](README.md#why-one-test-per-profile-suffices)
carry the two open arcs at \(1/256\) through this entire interval.
The derivative test allows the selected axis to change. The
endpoint ratio remains free throughout the argument.

Start with the [previous reduction](band.md#restrictions-below-1256)
and its [185 remaining squares](prelow.txt) for \(0<K\le1/256\).
The lower left corner \((i,j)\) denotes a **closed** unit square in
\((128g,128q)\). For \(K\ge1/512\) the [angular inequality](band.md#next-interval)
removes 15 of the 185 since \(w<15/16\). The following four sets
exhaust all 170 required indices. The ranges include both endpoints.

| Row | Columns | Squares | Certificate |
|---|---|---:|---|
| 0 | 28–82 | 55 | [Local tilts](lowzero.txt) |
| 0 | 83–106 | 24 | [Weighted comparison](lowhigh.md) |
| 1 | 28–82 | 55 | [Refined panels](lowone.md) |
| 1 | 83–118 | 36 | [Weighted comparison and edge tests](lowhigh.md) |

The remaining 15 indices were also verified for \(0<K\le1/256\).
They are needed in the calculation below \(1/512\).
The zero lower endpoint in an input interval is a computational
boundary only. The assertions use \(K>0\).

## Completing the interval from 1/1024 to 1/512

At this level the earlier exclusion of 15 indices is no longer
used. Start with **all 185 squares**, including row zero columns
107–119 and row one columns 119–120. The checker first subtracts
only panels whose lower angular endpoint is zero. It then subtracts
the remaining columns with tests starting at \(1/1024\), either
running all the way to \(1/256\) or paired with a test starting at
\(1/512\). Both panels in each pair cover the shared level. This
second subtraction leaves the empty set, independently of any
choice of sign. Thus \(K\) is regular on the completed surface
also from \(1/1024\) through \(1/512\). The same transport of the
two signed arcs applies on this band.

### How the records fit together

* [Row zero through column 82](lowzero.py) uses the
  [edge solver](flux.md#additional-tests). Each record has fields
  as in [the previous subdivision](band.md#second-row) with an
  extra pair of angular bounds after the two weights. The limits
  in the refined grid are \(a=0,\ b=m,\ jm\le c<d\le(j+1)m\).
  For each angular interval the checker verifies that the strips
  \([c/m,d/m]\) tile \([j,j+1]\) exactly. Some columns have one
  record covering \([1/1024,1/256]\). Others use separate panels
  on the two closed intervals joining at \(1/512\).
  Each of the \(m(d-c)\) subsquares gets its own tilt.
  Both tilt coefficients have absolute value at most 128,
  so the shift in the third coordinate is at most \(1/m\le1\).
  The 56 intervals in \([-1,49]\) suffice. There are \(56m(d-c)\)
  roots, and the checker tests the dyadic endpoints and binary
  subdivision counts.
* [Row one through column 82](lowone.txt) uses the same solver
  over the full lower interval. The [high columns](lowhigh.txt)
  use the return test with varying weights and the extended
  [entry conditions](lowhigh.md#a-weighted-test-with-no-lower-cutoff-in-k).
  The latter apply without a positive lower cutoff on \(K\).
* [Additional high columns in row zero](lowtail.txt) use the
  same format as the high columns. They extend the calculation
  to smaller \(K\). The earlier records are retained because
  some exclude matches throughout the upper interval, whereas a
  derivative test alone would allow matches.

Every accepted terminal box excludes a match or proves the strict
derivative condition on any match in the box. Unresolved boxes
trigger subdivision. Exceeding a depth limit aborts the panel.
The [combined checker](lowest.py) works by subtraction of whole
certified squares on each angular interval. This keeps partially
tested squares out of the completed sets.

## Bounds independent of the angular derivative

The following use only genuine exclusions. In particular the
checker tests that there are zero terminal derivative tests on
every relevant exclusion panel.

For \(0<K\le1/256\) one has \(128q>43\).
For positive inward \(W\), [the row-one argument](lowone.md#positive-inward-sign)
gives this for \(128g\ge1\), and row zero columns 26–43
exclude the rest of the low-\(q\) rectangle by the
[coarse tests](tiny.txt) and [new tests](lowzero.txt).
For negative inward \(W\), the strip estimate \(g<32K/3\le1/24\)
gives
\[
 q> q_0(g,w)=\frac{2(1-g)}{3-2g}\left(1-\frac{g}{w}\right)
 >q_0(1/24,11/16)>43/128 .
\]
For the positive sign \(1/3<q<2/3\), so
\(K/g=2q(1-q)w^2>121/576\).

For **either** sign throughout \(0<K\le1/512\) the selected end
satisfies
\[
       43<128q<118,\qquad G_x(0)>1/45.
\]
Indeed \(g<1/48\) by the strip theorem. The [high-column
exclusions](lowhigh.md#strict-parameter-exclusions) apply up to
\(128g=2\). Above that, the [previous row-two tests](lowmid.txt)
in columns 118 and 119 and [coarse tests](tiny.txt) to their right
exclude matches in the rest of the strip with \(128q\ge118\).
Thus \(pD=K/(2g)>3/64\), where \(D=qw\), and
\[
 p^2=pD(1-q)/q>15/3776>
        \left(2(1/48)(47/48)+1/45\right)^2 .
\]
Now \(G_x(0)=p-2g(1-g)>1/45\).

## Remaining region

The four new record files contain 371 panels with 75,059,053
terminal boxes, 20,517,850 strict tests and 10,199,357,404 sampled states.
The maximum subdivision depth is 35. The totals include
overlapping intervals and work below \(1/1024\). They count solver
decisions and have no interpretation as solution counts.

Of the original 185 squares, **142 pass for every
\(0<K\le1/256\)**. All 43 [indices left by this calculation](pre43.txt)
are in row zero. Each line \(0\ i\ a\ b\) denotes the columns
\(a\le j<b\) of row \(i\) for \(0<K<1/1024\).
The [next refinement](next43.md) starts with precisely this list.

| Remaining columns | Count | Positive at most | Negative at most |
|---|---:|---:|---:|
| 45–61 | 17 | 17 | 0 |
| 75–100 | 26 | 11 | 17 |

By the [axis sign threshold](flux.md#distinguishing-the-signs),
positive inward \(W\) requires \(q<2/3\) and the negative sign
requires \(q>q_0(1/128,11/16)>84/128\) when \(g<1/128\).
The sign counts overlap in columns 84 and 85.

A failure must have \(0<K<1/1024,\ 0<128g<1\).
In both runs of columns, \(45<128q<101\), so
\[
 K/g>2(101/128)(27/128)(11/16)^2>5/32,\qquad
 G_x(0)>(27/128)(11/16)-127/8192>1/8.
\]
Indeed \(q(1-q)\) has its smaller endpoint value at \(101/128\).
The strict outer bounds on \(q\) follow from the adjacent
certified faces. In particular \(g<32K/5\). The middle gap
\(62\le128q\le75\) is certified down to arbitrarily small
positive \(K\).

A detached component would have an interior angular maximum
where no one-end regularity test could succeed. The remaining
squares are necessary locations for such a failure. An inconclusive
interval evaluation does not imply that a critical match exists.

## Additional local comparisons

A separate [reverse calculation](zerolimit.md) uses the
[descent barriers](zerovalley.md) to exclude a rise above \(4/5\)
under explicit conditions. It also supplies a comparison of the
two endpoint variations between nodes two and three.
These tests help on individual boxes near \(g=0\).

For example, [early_gate.py](early_gate.py) takes the closed box
\[
 g\in[0,2^{-20}],\quad q\in[103/256,103/256+2^{-19}],\quad
 |z-853408635/2^{30}|\le2^{-24},
\]
where \(w=z-(137469/65536)(g-1/2048)
 -(57297/65536)(q-825/2048)\).
The ordinary test returns undecided on this input before subdivision.
At step 48 the new test proves that before the first zero,
\(G>13/16,\ r<-15/8,\ A,U,V>0,\ GH<1/64\).
This contradicts the third-node bound from the other end.
The [other example](zerolimit_patch.py) uses the opposite-end
first-node test in column 78. Neither example counts as a whole
square. The joined angular result does not depend on these examples.

## Reproduction

From PC-3461 with Python assertions enabled and the
[interval arithmetic prerequisites](../positive_orders/README.md#3-interval-cover-and-arithmetic),
use the following commands.

~~~sh
python3 -B research/detached/order_three/lowest.py --records-only
python3 -B research/detached/order_three/lowest.py --jobs 8
python3 -B research/detached/order_three/early_gate.py --jobs 4
python3 -B research/detached/order_three/zerolimit_patch.py
~~~

The first checks exact coverage, counters and rational inequalities.
The second also replays all lower integrations, including the earlier
[band](band.md). The last two commands reproduce the local comparisons
and the two reverse covers. The initial runs generated all claimed
panels by interval integration. A separate check reconstructed all
185 indices from the raw records on a grid of width \(1/32\)
in \(128q\) and \(1/1024\) in \(K\). It gave 142, 185, 185 and 185
complete squares in the four consecutive angular intervals.
Fresh builds reproduced representative forward panels, including
strips in columns 76, 79 and 86, and both complete reverse covers.
A full second integration of the forward tables has not been performed.
These computer-assisted arguments are outside Lean.
