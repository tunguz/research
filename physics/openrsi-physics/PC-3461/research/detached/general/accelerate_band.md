# Accelerating the all-angle order calculation

In the ordered negative cosmological constant problem use
\(K=k(m)=8m^3(1-m)^2(1-2m)\), \(1/3<m<1/2\),
\(\gamma=\sqrt{3m-1}\). Write
\[
 K_L=7/16384,\quad K_U=21/512,\quad K_b=7/160,\quad K_*=32/729.
\]
A critical profile here is non-affine and fails to have regular
matching coordinates including \(K\). The initial jets at the smaller
slope, normalized to \(Q_x=1\), are \(g=G(0)\),
\(P=G_x(0)+2g(1-g)\), \(D=G_{xx}(0)+2(1-g)(P-g)\), with \(K=2gPD\).

**Computer-assisted results.** The estimates are outside Lean.

| Sufficient order | Angular interval | Conclusion |
|---|---|---|
| \(43\cdot10^{18}\) | \(0<K\le K_L\) | Regular projection. The marked fiber type is independent of \(K\) on this interval. Its component count is unknown. |
| \(711\cdot10^{18}\) | \(K_U\le K\le K_b\) | Regular projection and a marked product. |
| \(4\cdot10^{21}\) | \(K_U\le K\le K_e\) | The product extends to \(K_e=k((1+(81/1024)^2)/3)\). |
| \(10^{5\cdot10^{15}}\) | \(K_U\le K<K_*\) | The [completed disk and full signed diagram](effective_band.md#3-counting-by-continuation) hold on this enlarged strip. |

The disk strip occupies \(1075/16384\), about 6.56%, of
the angular range. Its previous width was \(17/5120\) of the range.
The factor \(5375/272\) compares **widths**. It measures neither
runtime nor the number of solutions.

**The numerical all-angle cutoff is still unknown.** At the last
order bound, a detached family is disjoint from the disk strip. It
could extend all the way down the lower interval. The marked product
there does not rule out extra unmarked circles. Completing the
regularity test between the two intervals would transport the known
fiber count through that gap.

## 1. Reductions before the angular calculation

In all calculations below \(K\le K_b\). Use the fixed-level case of
[the comparison theorem](effective_shadow.md). Its order condition is
\[
 n\gamma^2\ge10^6(2.1\cdot10^{13}+2100\log(10^{220}\gamma^{-10})).
\]
By [the jet bounds](accelerate_guards.md#2-a-nonrectangular-search-domain),
\(\gamma>11/64\), so the logarithm is below 600. For \(K\le K_L\)
one has \(k(149/300)>K_L\), hence \(\gamma^2>49/100\). These two
substitutions give the respective \(711\cdot10^{18}\) and
\(43\cdot10^{18}\) bounds. They also imply the
[finite vertex hypothesis](../../../FINITE_VERTICES.md).
The proofs of the [small-jet exclusion](accelerate_faces.md)
and [adaptive exclusion](accelerate_adaptive.md) state the common
sufficient order \(4\cdot10^{21}\). They use the order only for these
hypotheses. More explicitly, the actual profile has the same initial
and station bounds and \(a=5\) in the incoming cut formula. All
comparison, positive pressure, exit and cone tests use the same
radii. No interval solver depends on \(n\).

The faces proof gives all three pair sums above \(1/128\).
The adaptive proof then gives \(g<1/2\) and \(P+D>7/16\).
These imply the hypotheses of the individual face tests.
Consequently
\[
   \min(g,P,D)>1/512,\qquad K>K_L .
\]
This proves the first exclusion. For the upper exclusion one may
also use \(K<(P+D)^2/2\), so \(P+D>1/4\) there.

## 2. The two upper slabs

At \(g\le1/2\) use the [fine mask](accelerate_guards_fine.tsv).
Each retained row \(i,j,l,h\) covers
\[
 [i,i+1]\ni256g,\quad [j,j+1]\ni128P,\quad [l,h]\ni512D.
\]
For \(a\le2^{16}K\le b\) project to the distinct pairs \(i,j\)
satisfying, for at least one such row,
\[
 ijl\le128b,\qquad (i+1)(j+1)h\ge128a.
\]
These are necessary by the endpoint products. Give each such pair the
**whole** angular interval. The [solver](accelerate_band.py) starts with
\((a,b)=(2816,2868),(2688,2816)\). The masks need only be valid to
\(K_b\). The excess \(4/5\) of a grid unit at the top ensures closed
coverage up to that endpoint.

In [the direct angular proof](effective_band.md#2-the-direct-angular-calculation)
replace its third coordinate by \(K\) and take \(D=K/(2gP)\) in
the axis Taylor polynomial. Test both orientations of
\[
 (1,0,-D/g),\qquad (0,1,-D/P)
\]
in the raw jets. These have zero angular variation. Both
\(g\ge K_U/22\) and \(P\ge K_U/8\) exceed \(1/1024\), so the original
raw derivative budget suffices. The common remainder weights of
\((1,1,0)\) in the input chart bound both directions. One strict
cone contradicts tangency. A failed enclosure requires subdivision.

The degree-28 seed uses \(x=1/4\) if \(P_{\rm lo}>3/4\) and
\(x=3/8\) otherwise. The [comparison estimates](effective_shadow.md#3-applying-the-lemma-to-interval-calculations)
use only \(1/8\le x\le1/2\) here. The 480 steps have physical
length at most \(7/16\), giving proper distance less than
\(2+480(7/16)(5/7)<200\). All Taylor steps have to pass the
same tail test with the actual step length. The \(2^{-500}\)
allowances on the corrected stable state and variation and the
correlated pressure allowance are unchanged.

There is one extra finite state test. With \(F=Lp,\ V=G^3L\)
and \(R\) the physical logarithmic derivative of \(\sqrt Q\),
at \(R<1\) the [new pressure bound](accelerate_guards.md#1-a-pressure-bound-throughout-the-angular-range)
implies
\[
  G^3 F+(57/64+3R/8)(V-A_{\rm hi})\le V\,2^{-80}\le2^{-83}.
\]
Here \(A_{\rm hi}\) bounds \(2m^3(1-m)\) from above by monotonicity.
The coefficient is positive. The solver excludes a box only if
the lower bound exceeds \(2^{-64}\). This test concerns the finite
orbit before correction.

For splitting, take the absolute first-order coefficient of \(F\)
in each input, add .15 times the sum for \(R,G,(\log G)',L\) and
add one. Floor the first two weights at .008 and .006 of their
maximum over all three. Use the last such vector after five advances
with maximum frame radius below .04. Weight the three radii by
\(1,.72,\operatorname{clamp}(2w_3/(w_1+w_2),12,90)\), initializing
\(w=(1,.72,16)\) when necessary. Bisect the largest weighted radius.
These numbers guide which interval to halve. Coverage follows from
checking the actual displacements and both children.

**Adaptive refinement.** Of the 6,676 projected pairs for the
second slab, 6,648 passed this rule and 28 exhausted the 140,000
node limit. Discard each incomplete tree in full. On each of these
28 pairs partition the numerator interval at
\(2688,2696,\ldots,2784,2800,2816\). Use fixed angular weight
40 on the 336 shorter slices and 62.5 on the 56 longer ones.
The [subdivision table](accelerate_band.tsv) lists exactly the
90 shorter and two longer slices selected for further refinement,
by lower numerator and base indices. These slices use an \(8\times8\)
partition of the original \(g,P\) rectangle with unchanged angular
interval and fixed angular weight 48. The program reconstructs the
complete tree of initial boxes from the table. Leaving a split out
would require certifying its parent, so the selection of which
slices to refine has no mathematical content.

The rows below count only complete trees. The first two use the
derivative rule. The final three replace the 28 failed trees.

| Angular pass | Roots | Nodes | Cone leaves | Exclusions | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| Upper, 2816 to 2868 | 5,512 | 2,373,076 | 431,388 | 757,906 | 102,859,841 | 19 |
| Wide, 2688 to 2816 | 6,648 | 15,696,848 | 2,591,584 | 5,260,164 | 747,990,594 | 26 |
| Short slices | 246 | 27,110 | 6 | 13,672 | 971,288 | 21 |
| Longer slices | 54 | 27,772 | 2,328 | 11,585 | 1,086,861 | 21 |
| Refined slices | 5,888 | 5,606,906 | 692,140 | 2,114,257 | 270,163,086 | 17 |
| Total | 18,348 | 23,731,712 | 3,717,446 | 8,157,584 | 1,123,071,670 | 26 |

The [fitted lower-dimensional chart benchmark](accelerate_adaptive.md#3-replay-and-a-controlled-comparison)
used about 11.1 times fewer step trials on one tile. The angular split
heuristic had mixed results. On every hundredth pair in lexicographic
order in the first slab, starting with the first pair, the old fixed
weight 62.5 took 13,790 nodes and 600,873 trials. The derivative rule
took 15,122 nodes and 682,587 trials on the same 56 roots. Both
finished. There is no evidence from this comparison for a general
speed gain from the derivative rule.

## 3. Transporting the count

On the regular ranges \(K<K_n\) by the
[resonance deficit](../../../STRIP_ATTACHMENT.md#1-from-the-slope-count-to-attachment).
At affine data use regularity of the marked sections as in
[the original product argument](effective_band.md#3-counting-by-continuation).
On every closed subinterval use compactness and lift the unit vector
in \(K\) tangent to those sections. The lift extends over any such
subinterval. In particular one can take a single lift on the lower
interval and flow to or from \(K_L\) for each \(K>0\) without needing
compactness at zero. This proves the marked products.

Join the upper product to the previous one at \(K_b\). For
\(n\ge10^{10^{12}}\) the one-circle result with two affine marks
extends to \(K_U\) under the previous condition
\(n\gamma\ge8\cdot10^{10}\). At \(n\ge10^{5\cdot10^{15}}\) the
collar attaches to the previously proved disk. There is one open arc
of each sign at every newly added level. The diagram at and above
\(K_n\) is unchanged.

## 4. A single chart for the remaining search

At any failure between the two intervals we now have
\[
 \begin{aligned}
 &7/16384<K<21/512,\qquad 3/8<m<1023/2048,\\
 &1/512<g<1/2,\quad 1/512<P\le331/128,\quad
 1/512<D\le403/256,\quad P+D>7/16,\\
 &g+P,\ g+D>1/128 .
 \end{aligned}
\]
These are outer bounds. The [new search](accelerate_search.py)
uses the full nonrectangular mask. In units of \(1/512\), denote
the first two input intervals by \([a,b],[c,d]\) after raising
their lower endpoints to 1. On each fine row discard \(b+d\le4\)
and intersect the third interval with
\[
 \left[
 \max\left(1,224-d,4-b,\left\lfloor\frac{2^{26}K_L}{bd}\right\rfloor\right),
 \left\lceil\frac{2^{26}K_U}{ac}\right\rceil
 \right].
\]
These are necessary by positivity, the pair sums and the endpoint
products. Empty or singleton intersections cannot contain a candidate
except possibly on a retained grid face. To see why none is lost, take
an incident fine cell containing the candidate in its closure. All the
inequalities being used for clipping are strict at the candidate.
Thus its third coordinate lies strictly between the clipping planes,
and its row survives with positive width.

The independent cell check counts 1,395,501 retained fine cells after
clipping, some of partial width at the lower faces. The driver checks
their exact compression into 22,150 initial prisms. Their interiors are disjoint. Their
volume in raw jet coordinates is \(5495465/67108864\), about 0.744%
of the rectangle \([0,1]\times[0,11/4]\times[0,4]\) of volume 11.
This figure is not an angular fraction. Nor is the number of prisms
comparable with the 8,990 leaves from the earlier three-chart trial.

For any subbox intersect its product range with the closed angular
interval. Invert \(k\) at both endpoints by exact integer bisection
on \([45/128,1/2]\) to mesh \(2^{-24-\ell}\) at level \(\ell\).
This encloses \(m\) and gives \(\gamma=\sqrt{3m-1}\).
Since \(k(3/8)=675/16384>K_U\), \(3m-1>1/8\).
The two [near-affine tests](accelerate_guards.md#3-localizing-the-near-affine-exceptions)
therefore apply when \(|S|<2^{-22}\) and \(|S|<2^{-25}\)
respectively, where \(S=2(1-g)(P-g)-D\). Both alternatives must
fail before a box is discarded by that test.

The two directions \((g,0,-D),(0,P,-D)\) are linearly independent
and tangent to \(K=\mathrm{constant}\) throughout this positive box.
Use them in the original [axis series](effective_germ.md) and
[arbitrary-precision enclosures](effective_enclosures.md).
Bisect the coordinate maximizing width divided by its lower endpoint.
Since every lower endpoint is at least \(1/512\), repeated bisection
makes that coordinate's relative width tend to zero. If any coordinate
were split only finitely often on an infinite path, its positive final
relative width would eventually exceed those of all infinitely split
coordinates. Thus all widths vanish. With
\(\ell=\lfloor\mathrm{depth}/3\rfloor\) the inverse mesh vanishes too.

The [termination proof](effective_search.md#6-termination-and-topology)
now applies on each of these finitely many roots. In particular it
still uses the exclusion \(|S|<2^{-60000000}\) from that proof,
the corrected stable trajectory and the Euler fallback. The old
zero-face alternatives are unnecessary. If the full search accepts
with largest padding exponent \(q_*\), then
\(n\ge\max(10^{5\cdot10^{15}},512q_*)\) gives the all-angle result.
This is conditional on finishing the calculation. A trial of level
zero on every hundredth remaining prism starting at index zero
left all 222 inconclusive. The search has no measured bound on
the maximum required depth.

## 5. Replay

Use the binary64 assumptions and preconditions of the
[direct calculation](effective_band.md), and Python with python-flint
and assertions enabled. The assembly uses the mask, face and adaptive
replays. Each has a quick arithmetic check and a full interval mode.

~~~sh
cd research/detached/general
python3 -B accelerate_guards.py --replay --jobs 4
python3 -B accelerate_faces.py --jobs 4
python3 -B accelerate_adaptive.py --jobs 4
python3 -B accelerate_band.py --algebra
python3 -B accelerate_band.py --jobs 4
python3 -B accelerate_band.py --benchmark --jobs 4
python3 -B accelerate_search.py
~~~

The angular replay checks the generated C++ digest, the complete
key set, all statuses, each binary tree identity, totals and a
digest of the sorted per-root records. The algebra check omits
integration. Use **--part** with **upper**, **wide**, **short**,
**medium** or **fine** to replay an individual row. The search default checks the reduced domain, both
integrators and local examples. Its options include
**--sample** to repeat the 222-root trial, **--root 0 --depth 1**
for a bounded attempt and **--complete**
for the unrestricted calculation. An unresolved bounded attempt
returns status 2. There is no claimed full search or Lean replay.
