# Testing the boundary of a block of stable shots

Use the [finite curvature test](finite_transport.md) in the jets
\(g,P,D\), with \(K=2gPD\), \(S=2(1-g)(P-g)-D\).
The [upper angular threshold](contact_upper.md) is
\[
 m_e=(1+(81/1024)^2)/3,\qquad K_e=8m_e^3(1-m_e)^2(1-2m_e).
\]
Write \(B_*=[1/16,.3335]\times[.248,1/2]\) in \(g,P\).
This note gives a way to certify a whole block with a finite curvature
calculation in a thin neighborhood of a graph and a separate test of
the full transverse thickness only at the outside edges. It also cuts
the width of the remaining low-angle search in \(D\) by \(5/13\).

## 1. Reusable outer walls

On the closed [polynomial tiles](core_graph.md#1-locating-the-candidate-set)
\(2\le i\le10,\ 3\le j\le7\), put
\[
  I_{ij}(g,P)=[f_{ij}(g,P)-1/512,\ f_{ij}(g,P)+1/512].
\]
At a point in \(B_*\) take the union \(I\) over these tiles containing
the point. This gives a closed interval, since adjacent predictors
differ by less than \(1/1024\) at a common edge. It contains every
candidate in (1) of the [curvature witness test](bend_normal.md) at that
base point. We admit \(0<K\le K_e\) and take the **completed** stable
set, adjoining the affine double ends
\[
      g=1-2m,\qquad P=(1+g)^2/4,\qquad D=(1-g)^3/2.
\]

**Computer-assisted wall theorem.** No completed stable point in
this range lies on either endpoint of any \(I_{ij}\), or between
the lower endpoints or between the upper endpoints of incident
tiles. Thus a completed stable point in \(I\) is in the strict
interior of **every** incident interval. This theorem does not
require a sign of \(S\), a lower bound on \(P-g\) or a volume cutoff.

The [checker](scale_witness.py) uses the state-only tests of
[the lower strip proof](band_contact.md#1-a-lower-bound-for-stable-shots-regardless-of-orientation),
with the initial \(g^2P\) cutoff removed. Put \(s=D-f_{ij}(g,P)\).
On each full tile, the two outer faces are the singleton offsets
\(s=\pm1/512\). On a shared warp edge use the tile on the higher
warp side, with \(g=i/32\). On a shared pressure edge use the
higher pressure side, with \(P=j/16\). On either edge check both
closed intervals \(1/1024\le |s|\le3/1024\). These include the
entire bridge between the two lower faces and the entire bridge
between the two upper faces by the jump estimate. At a corner
one can pass between any two incident tiles by successive common
edges. The intervals joining the successive heights cover the
whole interval between the two heights. This also proves the
assertion when the base rectangle ends at a tile edge.

For these tests \(g\ge1/16,\ P\ge3/16\), and the rational
coefficient bounds give \(7/64<D<7/8,\ P+D>1/4\) throughout
\(|s|\le3/1024\). In particular they justify all the corresponding
state guards in the solver. The decreasing angular bisection is
applicable since \(K_e<.04388929\). A successful leaf either excludes
the input by those guards or violates a necessary inequality of the
initial or propagated state. No orientation test is used. The
necessary state inequalities also hold at a double end by passage
to the limit on each finite regular segment from the
[nearby stable arcs](../../../ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
at its fixed \(K\). The approximating points do not have to lie on
the wall. The inequalities apply to the limiting state itself.

## 2. Gluing cells and excluding any other sheet

Let \(B\subset B_*\) be a closed rectangle tiled by finitely many
closed cells with disjoint interiors. In this section restrict to
\(D\in I(g,P)\), \(0<K\le K_e\). The following argument permits
subdivision inside a tile, including partial common edges.

**Exclusion lemma.** Suppose a set of accepted completed stable
points in the block is relatively open and relatively closed
among the completed stable points in the block. Suppose every
completed stable point over the outside edges of \(B\) is accepted.
Then every completed stable point in the block is accepted.

Indeed, the full block is a finite union of closed pieces with
\(D>7/64\) and \(K\) bounded below by a positive constant. The
[positive-level compactness argument](slope_double.md#2-uniformity-as-the-initial-curvature-vanishes)
and [compactification](../../../ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
apply to every convergent sequence of its stable data. The state bounds
and translate argument there also apply for \(K\) tending to any
interior level, by using that level in the limiting equations.
The only possible additional limit is a double end, already included.
The constant solution \(g=m\) is impossible since \(m\ge m_e>.3335\).

If the complement of the accepted set is nonempty, compactness gives
a minimum of \(K\) on that complement. The point is over the interior
of \(B\), and §1 puts it strictly inside every incident height interval.
These inequalities persist locally, since the finitely many closed
tiles missing the point can be avoided in a neighborhood.
At a regular stable point, \(K\) can decrease locally on the
[signed stable graph](../../../FULL_PROJECTION.md#2-from-transversality-to-uniqueness).
At a double end increase \(m\) a little on the explicit double-end
curve, which also decreases \(K\). In either case a sufficiently short
move stays inside the block, even when the minimum equals \(K_e\).
It stays unaccepted by relative closedness of the accepted set.
This contradicts minimality.

**Application using local graphs.** Over each cell let the accepted
points be a continuous graph of regular stable shots lying in the
block, with nonzero oriented derivative in \(D\). The following
checks suffice.

1. On each cell, take a closed transverse core in \(D\), with
   continuous endpoint heights. Prove there is exactly one
   simple stable root strictly inside it at each base point.
   A signed residual with strict opposite face signs and strictly
   upward derivative at every zero in the core suffices, as in
   [the finite-time proof](finite_transport.md#1-charts-and-the-two-sides-of-the-graph).
2. At **one point of each connected common edge**, for example its
   midpoint, require the two closed cores to intersect. Use this test
   when the union at that point lies in a common signed residual chart
   and each core has strictly upward derivative at every zero. Then
   their union is an interval with only strictly upward zeros, so the
   two certified roots must coincide. On the whole common edge the
   coincidence set is closed by continuity and open by local uniqueness
   at a simple root. Hence the roots agree everywhere on the edge.
   At corners use a chain of incident edges, or check coincidence at
   any isolated common vertex separately.
3. Over the outer edges of \(B\) exclude completed stable data in the
   rest of the transverse interval. One incident \(I_{ij}\) suffices
   by §1. One can perform this check on the entire outside row of cells.

These graphs glue to one continuous graph. It is closed by compactness
and relatively open by simplicity and continuity. No double ends can
accumulate on a regular graph point, since the double-end locus is
closed here. The exclusion lemma applies. Thus the curvature and angle
tests on the individual graphs apply to **all** regular stable shots
in the block, with no full-thickness test in interior cells. Any
further claim about roots outside the polynomial band requires a
separate argument.

**Application without an existence or sign assumption.** To bound
curvature only at regular stable points, one can instead certify
closed cores \(C_i\) with smaller closed inner intervals \(C_i^-\)
strictly inside them, all with continuous heights. Exclude every
completed stable point in each \(C_i\) outside the interior of
\(C_i^-\). On common edges require \(C_i^-\subset C_j\) and
\(C_j^-\subset C_i\) pointwise. For midpoint heights \(h_i\) and
radii \(l_i^-,l_i\), the first test is
\(|h_i-h_j|+l_i^-\le l_j\). At a corner use successive incident
edges again. Every completed stable point in any core is now in
the interior of every incident core. The union of the core portions
of the completed stable set is relatively open by this observation
and relatively closed by finiteness. Apply the same outside-edge
test and exclusion lemma. Here a core meeting \(S=0\) must allow
for the explicit double-end curve in the exclusion checks. The
curvature assertion itself concerns only the regular stable points.
This version makes no claim that a cell contains a root.

## 3. Narrower transverse range in the witness test

Independently of the boundary argument, the following holds for
**every** regular stable point with \((g,P)\in B_*\),
\(K\le K_e,\ P-g>.025,\ g^2P<7/128\) in each containing tile:
\[
      |D-f_{ij}|\le 1/512
                \quad\Longrightarrow\quad |D-f_{ij}|<1/2048.       \tag{1}
\]
For the negative offsets use [the inner lower strip](band_contact.md#1-a-lower-bound-for-stable-shots-regardless-of-orientation).
Its exceptional tile \((0,3)\) does not occur. For positive offsets
use the separate strip calculation in the checker. It runs the same
state-only algorithm on \(1/2048\le s\le1/512\) in all 45 tiles.
The extra guards on \(P-g\), \(g^2P\) and the base rectangle are
included in this statement. For the decimal thresholds, a strict
comparison of a binary64 endpoint below the nearest binary64 value
also implies it is strictly below the exact threshold.

The [low-angle witness](bend_normal.md) with \(1/16<\mu<.245\)
and \(k>120\) is already impossible if \(g\le1/16\) or \(K\le7/512\)
by [the angle exclusion](finite_angle.md). Everywhere else its jet
bounds imply the hypotheses of (1), including the preliminary strip.
Hence in the remaining search one can replace
\(-5/8192<D-f_{ij}<1/1024\) by \(|D-f_{ij}|<1/2048\).
The nominal width on each tile decreases from \(13/8192\) to
\(8/8192\). This ratio concerns the transverse interval before
any other restrictions, and gives no fraction of actual stable
shots eliminated. No curvature bound in the narrower interval
follows from these walls alone.

## Replay

Run from the problem directory with Python 3.9+, SymPy and the
project's C++20 compiler settings.

~~~sh
python3 -B research/detached/general/scale_witness.py --jobs 3
~~~

Use the option `--part walls` for §§1–2, `--part strip` for §3, or
`--part algebra` for the exact coefficient and source-hash checks.
The wall and strip calculations use the
[existing interval arithmetic and subdivision rules](contact_interval.md#3-tests-and-arithmetic).
The checker verifies that each tree is complete, with zero positive
derivative exits. The pair of seam signs counts as two roots of the
subdivision tree for each edge.

| Group | Jobs | Nodes | Excluded leaves | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|
| Upper wall | 45 | 34,285 | 17,165 | 1,681,122 | 10 |
| Warp seams, both sides | 40 | 75,726 | 37,903 | 4,071,962 | 14 |
| Pressure seams, both sides | 36 | 34,136 | 17,104 | 1,792,659 | 13 |
| Lower wall | 45 | 31,931 | 15,988 | 1,562,474 | 10 |
| Positive strip | 45 | 999,207 | 499,626 | 53,552,315 | 19 |

These are computer-assisted proofs outside Lean.
