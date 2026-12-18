# Exhaustive initial bounds from order four onwards

The [order-four calculation](#additional-test-for-order-four-maxima)
confines every potential maximum to a [replayable set of 87,645 boxes](four_candidates.txt.gz).
Only 837 meet the zero-angular boundary. A box in this cover
can still contain an unknown match. The proof of membership in
the two known families remains open.

**Theorem.** Every non-affine match at any order \(n\ge4\), with
\(K>0\) and either sign, can be oriented so that its initial jets
satisfy all of
\[
 \boxed{\quad
 g<9/16,\qquad 1/128<q<255/256,\qquad w>9/32,\qquad
 5/8<g+w<17/8,\qquad 1/32<2q(1-q)w^2<1/2 .
 \quad}                                                         \tag{1}
\]
Here \(Q_x(0)=1\) and \(g=G(0),\ p=P(0),\ D=K/(2gp),\
w=p+D,\ q=D/w\). Orient by choosing a maximizer of \(\log(G^2P)\)
and requiring \(R=Q_x-Q(\log(GP))_x\le0\) there. In case of equality
both ends obey (1).

The proof uses a continuous interval cover and does not require
a regular point of the matching surface, a particular slope ratio,
a known branch, or any assumption that there are no detached
components. No slope or angular derivative is used in the exclusions.

## Consequences for the order-four search

Reflection preserves the [modified comparison](hessian_tilt.md).
By (1) and the [upper strip](four_capture.md), every possible interior
order-four maximum has a representative with
\[
 0<K<743378625/17179869184,\qquad
 g=\frac{K}{2q(1-q)w^2},\qquad p=(1-q)w,\qquad D=qw .
\]
The unknowns \((K,q,w)\) thus range over a set whose closure is
compact and on which the displayed parametrization is nonsingular
even at \(K=0\). In particular, since \(K/g=2pD\),
\[
      2K<g<32K,\qquad p,D>1/136 .
\]
For \(K\le2^{-12}\) only the first row of the grid in \(128g\)
is needed. At a flux tie \(1/16<g_L/g_R<16\).

More generally at **every** order \(n\ge4\), suppose \(K\to0\)
through matches and pass to a convergent subsequence of these
oriented jets. Only \(g\) can vanish. The limiting incoming
[face C](tilt_zero.md) data obey
\[
   1/14\le D/(2p)\le61/6,\qquad
   \log(64/45)\le Z=-\log(4pD^2)\le\log(2048/33) .
\]
Here we used the [lower-band refinement](#lower-band-refinement)
below, \(D/(2p)=q/(2(1-q))\) and \(4pD^2=2(K/g)D\).
At the limiting jet \(Q=x-x^2+O(x^3),\
G=px+(D-2p)x^2/2+O(x^3)\). Reconstruction gives
\(GP=pDx^2/2+O(x^3)\), hence \(P=Dx/2+O(x^2)\).
The affine degeneracy \(D=2p\) is allowed. The opposite end
need not satisfy these bounds unless it too is selected.

The [proper-time bound](four_length.md#6-explicit-time-bounds-for-the-order-four-search)
is effective at order four on each positive angular band.
There is no positive numerical lower cutoff on \(K\) for maxima.
The remaining interior points still need to be excluded or placed
on a [certified family](four_patch.md).

## Cover and elimination

Use the [initial inequalities](../positive_orders/README.md#3-interval-cover-and-arithmetic),
[flux selection](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
and [axis bound](../order_three/reversal.md#proof-of-the-axis-bound).
They give \(0<g<3/4,\ 0<q<1,\ w<48,\ q>(1-q)g^3\) and
\[
 0<K<32/729,\qquad 8g^2p\le1,\qquad g/2+3p/16+D/48\le1 .
\]
The [verifier](four_exhaust.cpp) starts with the closed unit squares
in \((128g,128q)\in[0,96]\times[0,128]\). On each square use
\(w=z+\alpha(g-g_c)+\beta(q-q_c)\) with the center \((g_c,q_c)\).
Trial shots suggest the two tilts. Any tilts with modulus at most
128 work for coverage, since the correction then has modulus at
most one. The [56 closed intervals](../positive_orders/README.md#3-interval-cover-and-arithmetic)
in \(z\) cover \([-1,49]\). We test two enclosures of
\(K=2gq(1-q)w^2\) against \([0,45/1024]\), using both direct evaluation
and the [tilted mean-value bound](../order_three/middle.md#interval-cover).
A retained leaf verifies **all** strict inequalities (1) on the
whole box. Retention makes no existence claim.

For boxes still undecided use the [divided shot](../order_three/middle.md).
Put \(dx/ds=\sqrt Q,\ A=G_s,\ r=Q_x/\sqrt Q\) and
\[
 \lambda=G_{xx}(0)=D-2(1-g)(p-g),\qquad
 QG_{xx}=\lambda u,\qquad Q^{3/2}G_{xxx}/G=-\lambda v .
\]
For a non-affine match \(\lambda\ne0\). The normalized series and
equations also enclose boxes straddling \(\lambda=0\).
Use the [order-one interval arithmetic](../positive_orders/README.md#3-interval-cover-and-arithmetic)
with zero auxiliary tangent, degree 12 or 22 initialization at
\(r=32\) and degree 14 flow steps. Only \(K>0\) matches are tested,
including in boxes touching the coordinate planes.

* Reject violations of \(0<G<1,\ H=GP>0,\ 8GH\le1\), using
  \(H=G(2G(1-G)+rA+\lambda u)-A^2\).
* Use [flux inequalities (3)–(4)](../order_three/reversal.md#a-restriction-at-every-interior-sample)
  and the [rising-warp test](../order_three/flux.md#additional-tests)
  from the [shared code](../order_three/flux.hpp).
  These estimates use the chosen orientation and hold for every
  order. The refinement for angular upper bound at most \(1/128\)
  is inactive on the full prism and active in the lower-band run.
* For \(b=-r\ge1\), apply [the terminal tests (2a)](../order_two/neg_low_phase.md#earlier-entry-into-the-terminal-cap)
  or [the energy test (1)](../order_three/orient_energy.md).
  For the latter take an upper bound on
  \(\max(0,9G-1-b^2,(5-4b^2)/7)\), requiring that it be at most
  \(1/2\) and checking the angular inequality. A successful test
  gives \(2<-bv/u<6\) with no remaining mode zero, independently
  of the signs at either end. Thus strict equal signs of
  \(bv+2u,\ bv+6u\) exclude a match.
* The other terminal exclusion uses the
  [zero spacing](../order_three/middle.md#counting-the-zeros).
  Initially \(v>0\) and no zero precedes the initial cut.
  The normal form for \(Q^{1/4}v\) has potential below 15, so
  gaps shorter than \(0.81<\pi/\sqrt{15}\) between definite sign
  samples contain exactly as many zeros as sign flips. Disable
  this exclusion permanently if any elapsed upper bound reaches
  \(0.81\). With tracking still active, at most two flips by a
  successful terminal test imply at most three zeros in total,
  allowing one in the unfinished gap. This is the only use of
  \(n\ge4\).

All inconclusive boxes, including any failed analytic guard,
are bisected on a dyadic input axis with both endpoints retained.
The program fails with an unresolved leaf at depth 30. The
[driver](four_exhaust.py) checks constants and compiles with the
same floating-point assumptions as the earlier interval proofs.
Replay with Python assertions, SymPy and Clang C++20.

~~~sh
python3 -B research/detached/general/four_exhaust.py --jobs 10
~~~

The run used 688,128 roots, 2,060,826 bisections, maximum depth
18 and 119,732,920 flow samples.

| Leaf outcome | Count |
|---|---:|
| Initial inequalities | 443,839 |
| Warp, positivity or energy, including flux bound (4) | 49,782 |
| Remaining flux inequalities | 459,382 |
| Cap and zero count tests | 1,606,546 |
| Retained by (1) | 189,405 |
| Unresolved | 0 |

The driver checks every retained inequality again using integer
arithmetic. Add <code>--boxes boxes.txt</code> with a new output
path to export that finite cover. Each row contains

* the square number \(128i+j\), meaning lower corner \((i,j)/128\),
* the two tilts multiplied by \(2^{11}\),
* three center-radius pairs for \(g,q,z\), all multiplied by
  \(2^{38}\).

The retained leaves occupy 8,690 starting squares and have combined
volume \(121620616445952/2^{49}\) in \((g,q,w)\). The tilt has
Jacobian one on each square and only shared faces overlap.
The fraction of the **original input prism**
\([0,3/4]\times[0,1]\times[0,48]\) is
\(51549537/8589934592<0.0061\). This figure depends on the
coordinates and includes the elementary exclusions. It measures
neither a fraction of the solution surface nor a fraction of
the remaining verification effort.

## Lower-band refinement

The same proof gives a stronger enclosure for **all** \(n\ge4\)
with \(0<K\le1/128\).
\[
 \boxed{\frac18<q<\frac{61}{64},\quad
 \frac{11}{16}<w<\frac{15}{16},\quad
 \frac3{32}<K/g<\frac38 .}                                        \tag{2}
\]
In particular \(8K/3<g<32K/3\le1/12,\ p>1/20,\ D>11/128\).
Use \(pD>3/64\) and \(D<w\) for the bound on \(p\). At a flux tie
\(1/4<g_L/g_R<4\) in this band. For \(K\le3/4096\) only the
first row in \(128g\) is needed.

Start with the full-prism result \(g<32K\le1/4\), so the first 32
rows cover the band. The code uses the same trial tilts and 56
intervals on each square, with the strengthened
[downward crossing test](../order_three/flux.md#first-crossing-bound).
There \(\sqrt{K/2}\ge8K\). The lower endpoint is open at \(K=0\),
even on leaves meeting \(g=0\). Retain boxes only on verifying (2),
initially allowing \(q<63/64\) and checking the sharper \(61/64\)
by the integer audit of every retained leaf. The run used 229,376
roots, 3,587,531 bisections, maximum depth 18 and 212,808,806 samples.
All 43,822 retained boxes lie in 652 starting squares. No derivative
criterion has been applied to these boxes.

## Additional test for order-four maxima

The option <code>--order-four</code> first runs the full-prism proof.
It retests all 189,405 retained leaves without further subdivision,
using the following additional conditions.

1. Apply the [expanded upper strip](four_capture.md) and the
   [two-end inequalities](four_localize.md) at the selected end.
   Allow either sign of \(\lambda\) consistent with the box.
   If an upper bound on \(K\) is at most \(1/128\), also require
   compatibility with (2) and \(g<1/12\).
2. Integrate with the same enclosures. At samples reached at least
   four proper-distance units after the initial cut, use
   [the one-sided bound](four_length.md#6-explicit-time-bounds-for-the-order-four-search)
   \(200r\le401\). The sum of step lengths is rounded down for
   this particular test.
3. In addition to the sign count, require the
   [successive quadrants](../order_three/middle.md#counting-the-zeros)
   of \((u,v)\) to be compatible with order four. Since
   \((u/Q)_s=-Gv/Q\) and \(v_s=10u\) at a zero of \(v\), they are
   \(++,-+,--,+-,++,-+,--,+-,++,-+\). Keep the earliest
   compatible quadrant at or after the previous one, allowing
   adjacent choices at a zero. A successful terminal test forces
   the last quadrant and \(bv+2u>0,\ bv+6u<0\). If the sign
   count is still exact up to this sample with definite positive
   \(v\), it must now equal four.

Any inconclusive second pass retains the box. Every order-four
interior maximum of \(F_1\), including at a singularity, has a
representative among the retained leaves. This assertion uses
reflection invariance of \(F_1\). The code does not prove a
derivative sign or existence of a match on the retained leaves.

Of the 189,405 input leaves, the additional tests excluded
69,866 by the initial inequalities, 9,499 by warp or energy, 9,439
by flux or the one-sided bound and 12,956 by terminal or oscillation
tests. The combined calculation used 122,878,467 flow samples.

**The [recorded mesh](four_candidates.txt.gz) has 87,645 boxes in
8,212 starting squares.** The integer audit verifies \(p,D>1/80\)
and one of two alternatives on each retained box.

| Initial data | Boxes | Necessary condition in the selected orientation |
|---|---:|---|
| \(g\ge1/128\) | 86,808 | \(K>3/4096\), proper length \(S<290\) |
| Lower face \(g=0\) | 837 | \(0<g\le1/128,\ K<1/256\) |

In the first row use (2) if \(K\le1/128\), then
\(196+(21/2)\log(169\cdot128/3)<290\) in the
[time estimate](four_length.md#6-explicit-time-bounds-for-the-order-four-search).
In the second use (1), so the stronger lower-band bounds (2)
also apply to every selected match in that row. No match at
\(K=0\) is asserted. The alternatives overlap at a shared face.
A bound on the remaining volume cannot replace a bound on its
variation when testing stationarity.

The gzip file uses the integer format above. The order-four
verifier regenerates the list from scratch and compares the
uncompressed bytes, with no use of the file to guide the search.
The mesh can depend on the floating-point tilts the compiler
produces. Its verification is separate from any count of solutions.

Run the lower-band proof before using the order-four refinement.
The [upper strip](four_capture.md), [time comparison](four_length.md)
and [two-end enclosure](four_localize.md) have separate replays.

~~~sh
python3 -B research/detached/general/four_exhaust.py --jobs 16 --lower
python3 -B research/detached/general/four_exhaust.py --jobs 16 --order-four
~~~

This is a computer-assisted proof outside Lean.
