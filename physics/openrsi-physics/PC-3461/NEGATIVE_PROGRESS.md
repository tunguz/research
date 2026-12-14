# PC-3461 negative-Λ progress report, 12 December 2026

> This is the earlier assessment. The [subsequent branch results](BRANCH_RESULTS.md) supersede the status of the order-six search and the interrupted two-axis replay and report the next certificates.

**The all-order branch problem is still open.** The main advance is a
formal classification of the geometries and of the components that
meet Kerr in their closure. The distinction matters because a
classification by a set of roots does not count all the connected
pieces of that set.

[Download the editable assessment](output/PC-3461-assessment.docx)

## Where the work paid off

Of the three goals, the global geometric formalization is complete under
the stated hypotheses. The exact counts for branches approaching Kerr
are the strongest new result on connectivity. The searches for a
monotone shooting coordinate and the unfinished interval calculations
contributed little to the question of detached components. There is no
reliable time breakdown from which to estimate a fraction of effort.

## Answers to the three questions

| Question | Status | Strongest conclusion in this round |
|---|---|---|
| Do any non-Kerr components have closures disjoint from Kerr? | Open | Lean counts all attached components and excludes the closure of the *union* of any others from Kerr. There is no verified example of a detached component, and no proof that the union is empty. |
| Are the counts, connectivity and all transition values known for every order? | Partial | Exact Kerr attachment counts and levels for all orders. Further analytic counts in restricted regimes. Sharp maxima for orders 0, 2 and 4 by computer-assisted arguments. No full diagram for general intermediate levels. |
| Are the global negative-Λ geometric arguments in Lean? | Yes, for the hypotheses and isometry notions below | The formal results go from smooth geometric input through the scalar test and back to a metric. They include the global identifications and lens labels. The later asymptotic and interval arguments are separate. |

The [original problem](sources/PC-003461.json) asks for classification up to
isometry. The [registered Lean proposition](FORMAL_SCOPE.md) is narrower.
The existing counterexample to its universal affine assertion predates
this round. Nothing here constitutes an official verdict.

## What the formal results give

In the normalization \(\Lambda=-1,\ c=1\), write \(K\) for the angular
constant, \(K_*=32/729\) and \(n\) for the number of interior zeros of
\(G'''/G\) on a non-affine profile. On Kerr we count a resonance by
the zeros of its regular linearized mode. A *component* here allows
\(K\) to vary. A *fiber* fixes \(K\). Their counts can differ.

1. **Geometry.** [Catalog.classification](lean/CatalogResolution.lean)
   gives equivalences of quotient types for horizon pairs, entire
   Gaussian-null products and isometries between open patches.
   The hypotheses include a smooth invariant horizon metric and
   one-form, an effective torus action and a compact simply connected
   covering space. [Original.five_iff](lean/OriginalEquivalence.lean)
   relates the horizon equation and the five-dimensional Einstein
   equation in this form. [The precise scope](GLOBAL_VERIFICATION.md)
   includes the axes and says what the chart and covering assumptions
   mean. The comparison does not establish extension to a complete
   exterior black-hole spacetime.
2. **Exact parameter test.** [Match.classification](lean/MatchResult.lean)
   identifies the admissible triples \((g,p,K)\) with a countable
   family of analytic zero tests, one of which suffices locally at
   each solution. [Catalog.realize and Catalog.describe](lean/NegativeGeometry.lean)
   prove geometric realization and the isometry test. Axis exchange
   simultaneously inverts the lens label \(q\bmod m\). There is no
   general finite algorithm here for rejecting an arbitrary triple.
3. **Component counts.** [Catalog.attached_counts](lean/CatalogCounts.lean)
   gives the table below, for the non-Kerr locus **with Kerr removed**.
   [Catalog.all_attachments](lean/CatalogCurve.lean) shows that the
   Kerr part of either ordered component's closure is exactly the
   entire resonance curve of that order. [Uniform convergence of the
   warp factor](lean/BifurcationUniform.lean) to an admissible
   normalized profile recovers \(K\) and uniform convergence of all
   derivatives of \(G,P,Q\), including the endpoints.

| Components whose closure meets Kerr | Even \(n\) | Odd \(n\) |
|---|---:|---:|
| Ordered axes | 2 | 2 |
| Up to local isometry | 1 | 2 |
| Global isometry, fixed lens order \(m\), all unit labels | \(\varphi(m)\) | \(\varphi(m)+s(m)\) |

Here \(s(m)\) counts units \(q\) with \(q^2=1\bmod m\).
[Catalog.residual_avoids and signed_criterion](lean/CatalogResidual.lean)
exclude accumulation of all remaining components at any regular
Kerr point. For each order and sign, the absence of detached
components is equivalent to connectedness of that signed locus.
The equivalence leaves that connectedness to be proved.

4. **Thresholds.** Put \(l=n+3\), \(b=10/(3l(l+1)-8)\) and
   \(m_n=(1-b)/3\). The homogeneous level is
   \(K_n=8m_n^3(1-m_n)^2(1-2m_n)\). The levels increase strictly
   to \(K_*\). [The ordered resonance count](lean/SturmFiber.lean)
   is two for \(0<K<K_n\), one at \(K_n\) and zero otherwise.
   [Fixed-level analytic arcs](lean/BifurcationFixed.lean) give
   nearby non-affine solutions on both sides of each subcritical
   resonance. For each fixed \(0<K<K_*\), every sufficiently high
   order occurs on both sides. Counting these resonances is distinct
   from counting all solutions at the same \(K\).
5. **Global bounds.** Let \(M_n\) be the supremum of \(K\) on the
   non-affine profiles of order \(n\). [OrderCeiling](lean/OrderCeiling.lean)
   and [OrderMaximum](lean/OrderMaximum.lean) give
   \[
      K_n\le M_n\le
       \frac{K_*}{(1+1/[49(n+1)^2(n+2)^2])^3}<K_* .
   \]
   In particular \(1-M_n/K_*\) has order \(n^{-4}\). The formal
   proof bounds the scaled deficit asymptotically between \(3/49\)
   and \(125/3\). The [sharper limiting coefficient](BRANCH_TOPOLOGY.md#the-sharp-asymptotic-constant)
   for \(M_n\) still relies on a written argument.

## What the analysis adds outside Lean

The following are mathematical arguments in the repository, including
computer-assisted proofs where indicated. They have not had independent
expert review. A symbolic identity check covers only the expressions it
checks. In the interval proofs the covering argument and the reduction
from the equations to the tested inequalities still require human review.

* [Passage at a degenerating end](ADS_PASSAGE.md) gives finiteness of
  components and of changes of fiber type at each fixed order, even
  toward \(K=0\). It supplies no universal list of those values.
* [Order zero](ORDER_ZERO.md), [order two](ORDER_TWO.md) and
  [order four](ORDER_HIGHER.md) give the strict ordering
  \[
    M_0=K_0<K_1<M_1<K_2=M_2<K_3<M_3<K_4=M_4<K_5 .
  \]
  The even maxima are achieved only after adjoining the homogeneous
  resonance. The order-two interval proof passed 6,176,888 box visits,
  including a repeat run. The order-four certificate passed 529,308.
  The exact values of \(M_1,M_3\) remain unknown.
* [The upper strip](NEAR_EXTREMAL.md) gives a circle, a point or the
  empty set at each order as \(K\) passes its maximum, with resonances
  adjoined. [The small-\(K\) face proof](TAIL_FACES.md) gives one
  circle for all sufficiently high orders at sufficiently small \(K\).
  The cutoffs in these full-fiber assertions are existential.
  [The explicit test](ADS_EXTERIOR.md) for
  \(0<\gamma\le121/4096\) is about regularity of a limiting
  shooting condition. That interval cannot simply be substituted
  for the range of the full-fiber theorem.
* [Exterior uniqueness](EXTERIOR_COUNT.md) gives one simple limiting
  exterior per order. Its finite check covered 1,930 intervals.
  [Unequal slopes](SLOPE_ARCS.md) then gives exactly
  \(\min(3,n+1)\) arcs when the ratio of the two slopes is prescribed
  and sufficiently extreme, with one fold of \(K\) per arc. This
  excludes escape by unbounded log slope ratio for a detached component
  at fixed order. The onset depends on the order.
* [The high-order guide](ADS_HIGH_ORDER_GUIDE.md) records the
  dependencies of the disk, asymptotic and long-interval arguments.
  In particular the eventual picture at high order does not supply
  a verified numerical cutoff covering all omitted finite orders.

## Failed or unfinished directions

The interval search at order six did not certify its last block.
The intermediate-\(K\) transversality search was inconclusive.
A previous numerical endpoint test omitted a factor in the relation
between the angular variable and the mode. Its results were discarded.
[The corrected two-simple-axis calculation](SIMPLE_RAYS.md) passed
its symbolic checks, but the interval run stopped at wrap-up after
logging 800 of 1063 tasks. It supplies **no** complete covering
certificate. The exploratory calculations with both warp values
vanishing also did not establish a theorem. The earlier suggestion
that only this case remained was premature. The two-simple-axis
calculation leaves other cases with comparable slopes unresolved.

The searches for monotone shooting coordinates, paired trajectories
and necessary obstructions to closed components produced auxiliary
tests. They did not settle existence or nonexistence of detached
components. Their volume overstates their contribution to that
question. The most important remaining possibility is an extra
component away from the Kerr neighborhoods and the controlled
parameter ranges, including comparable slopes near \(K=0\).

## Verification record

The [combined entry point](lean/NegativeBranches.lean) imports
[CatalogResidual](lean/CatalogResidual.lean) and
[OrderMaximum](lean/OrderMaximum.lean). The
[full rebuild command](lean/verify_global.py) is
`python3 -B lean/verify_global.py` from this folder with the pinned
authorized challenge environment. The working files, private comparison
definitions and kernel exports are not included in the transcripts.

A [clean build and replay](lean/results/global-residual.txt) through
[CatalogResidual](lean/CatalogResidual.lean) covered 590 proof modules and
1,855 requested axiom reports. Both Lean and Nanoda accepted this export.
The [combined replay](lean/results/global.txt) covered 624 proof modules
in addition to the challenge comparison, with 1,937 requested axiom
reports. It reused compiled objects, including 560 from the clean build.
The combined check compared the source files, compiled the entry point
and queried every listed declaration. The axiom reports used only
`propext`, `Classical.choice` and `Quot.sound`.
These figures count axiom reports. Many cover supporting lemmas.

Both Lean and Nanoda accepted the combined export of 784,968,272 bytes.
This checks the listed declarations and their dependencies. It does not
check the external interval programs or the rest of the written analysis.

The eleven files listed in [SHA256SUMS](SHA256SUMS) passed their original
checksums. These checks preserve the original research snapshot.

## Recommended next step

Independently review the reductions and interval coverage in the
completed finite-order proofs. For the open connectivity question,
focus on comparable slopes near \(K=0\) and the intermediate range.
A useful target is either a proof of connectedness at each fixed
order and sign, or a certified component separated from Kerr.
