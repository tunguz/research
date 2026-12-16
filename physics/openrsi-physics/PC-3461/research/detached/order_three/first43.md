# Order three before the second mode zero

**Computer-assisted exclusion.** Suppose a regular non-affine
order-three match has positive inward \(W=G_{xxx}/G\) at the
left axis, hence also at the right. Assume \(0<K\le 1/1024\).
With the [reverse shooting notation](zerolimit.md), a sample strictly
before the second left mode zero cannot satisfy
\[
              G>.73,\qquad r<-1.22,\qquad A>0,\qquad GH<3/128 .
\]
The earlier [first-node test](zerolimit.md) required a sample
before the first zero with \(G>.8\), \(r<-1.77\), \(A,U,V>0\)
and \(GH<1/64\). The new test admits either sign of \(U\)
and reaches the following mode lobe. These interval arguments
are outside Lean.

## Reversal at the sample

There is no need to continue the forward shot to a node.
The same sample is strictly after the second reverse zero,
because the order is three. More explicitly, if the forward zeros
are \(x_1<x_2<x_3\), then a forward sample \(y<x_2\) is reached
in reverse only after crossing \(x_3\) and \(x_2\). This is true
even when \(U(y)\le0\) or the profile changes direction between
the sample and a node. The reversal negates \(r,A\) and preserves
\(G,GH\). Thus the target in the reverse orientation satisfies
\[
              G>.73,\qquad r>1.22,\qquad A<0,\qquad GH<h=3/128 .
\]
In particular this includes a target between reverse nodes two
and three. The energy
\[
 6G-4+L+J=rt-a^2+az-z^2=(r+3a)t-t^2-3a^2
\]
forces \(t>0\) at the target. Here \(a=A/G,\ z=H_s/H,\ t=a+z,\)
\(L=H/G^2,\ J=KG/H^2\). Concavity of \(\log(GH)\) in the volume
coordinate gives \(t>0\) throughout the preceding interval,
hence \(GH<h\) there. The [common bounds](zerolimit.md#common-reverse-exclusions)
give \(r>-2\), and \(r>0\) whenever \(G\ge 2/3\).
The [low-valley comparison](zerovalley.md) only needs a later
point above .25 with positive \(r\). In the steep descent test
below, the starting point has \(G<.362\), so decreasing \(G\)
precludes a target above .73. Both tests use \(t>0\).

## Descent estimates

First take a descent starting with \(r<3,\ d=-a\ge0\) at
\(G=.70\) or \(G=.955\). The lower start applies if a sample has
\(.70<G<.73,\ A\le0,\ r<3\), as the derivative at \(a=0\) is strictly
negative throughout \(.70\le G\le.955\) by
\(h/.70^3<2(1-.955)\). The upper start applies when the trajectory
first descends through .955 from above. In both cases \(r<3\)
persists by \(r_s=6G-2-r^2/2\) since \(G<1\).

Use linear barriers for \(r\) and \(d\) up to \(d=.8\), with values
\((R,u)\) at \(G=g\) and \((R',v)\) at \(G=l=g-1/n\), where
\(n=4000\). The upper barrier for \(r\) is unchanged. For the
lower barrier on \(d\), the energy gives two equivalent formulas
\[
 d_s=2-2G-L-rd/2
     =4G-2+3d^2-(r-3d)t+t^2+J-rd/2 .
\]
At contact \(u\le d\le v\) and \(r\le R\). We can use
\(d_s>C-Rv/2\) with
\[
 C=\begin{cases}
 \max\{2-2g-h/l^3,\,4l-2+3u^2\}, & R\le3u,\\
 2-2g-h/l^3,& R>3u.
 \end{cases}
\]
The extra term uses \(t>0,\ J>0\). The [checker](first43_reverse.py)
verifies by rational arithmetic
\[
  6g-2-(R')^2/2+.8gn(R-R')<0,\qquad C-Rv/2-ngv(v-u)>0
\]
and \(0<R'<R,\ 0\le u<v\). These strict first-contact inequalities
give \(r\le R(G),\ d\ge f(G)\), starting at \(R=3,\ f=0\).
Indeed \(G_s=-Gd\), so the first left side bounds
\((r-R(G))_s\) from above at contact. The second bounds
\((d-f(G))_s\) from below there. The strict inequalities on both
adjacent segments apply one-sidedly at the vertices.
The descending trajectory cannot turn back once \(f>0\).

The two polygons reach \(f\ge.8\) at \(G=143/1000\) and \(501/2000\).
At \(d=.8\) the energy gives
\(6G-4<.6^2/4-3(.8)^2\) since \(t>0\) and \(r<3\), so \(G<.362\). Every panel meeting
\(G<.362\) has \(R<2.4\) and \(l-R/10>.02\), checked separately on
each panel. Thus the [steep descent test](zerovalley.md#a-steep-descent)
applies. This excludes a later recovery to the target and proves
the lower-start exclusion. After a high descent through .955,
the trajectory must stay above .73 until the target.

Second consider a sample before the first reverse zero with
\(G>.955,\ r<3,\ A>0,\ X=r-3a>0\). While \(G\ge.955\),
\(X>0\) persists by \(X_s=4-3L-rX/2\). If the first reverse
node is in this initial high interval, then \(U>0\) there.
Indeed \(V\) crosses from positive to negative with
\(V_s=-10U\) at the zero. At that node \(a>0\) would imply
\[
          L=2(1-G)+a(r-a)+U/G>2(1-G).
\]
But a later interior maximum \(M>G\) exists before the target
because \(A<0\) there. At that maximum \(A=0,\ U\le0\), so
\(GH\le 2M^3(1-M)\). Since \(GH\) increases and
\(x^3(1-x)\) decreases above \(3/4\), this is a contradiction.
In fact \(a\le0\) persists after that node throughout the high
interval. Any later rise starting at a local minimum \(m\ge.955\)
would give \(GH\ge2m^3(1-m)\) there, contradicting the same
maximum argument. Consequently \(r^2>24G-16\) by energy in the high
interval after the first node, and the mode potential is negative
since \(32.5-35(.955)<0\).

On each descent panel between .955 and .73 the checker verifies
\[
 (3u+\sqrt{24l-16+12u^2})^2>8g-8/7.
\]
Indeed the energy and \(t>0\) imply
\(r>3d+\sqrt{24G-16+12d^2}\) on these panels. Hence the
[mode potential](middle.md#counting-the-zeros)
\(35G/2-5/2-35r^2/16\) is strictly negative between the
first and second reverse nodes, regardless of where the first
one occurred. Multiplying the mode equation by the mode and
integrating between these zeros gives a contradiction.

## Reverse sweep

The [checker](first43_reverse.py) generates a modified
[reverse sweep](zerolimit_rev.cpp). It tests \(GH<h\) at
the axis and in the interior and applies the two descent
exclusions above. Only the universal tests
\(0<G<1, H>0, 8GH\le1\) can reject an interior state without
a certified count before node two. The remaining tests require
a strict sign for \(v\), the spacing bound on successive strict
samples, and fewer than two sign flips. A second flip returns
an unresolved box for subdivision. All final-lobe tests are
removed. This ordering guarantees that the target is still
ahead of every sample using any condition derived from it.

The [record](first43_reverse.txt) covers the entire
\(64\times86\times56\) reverse grid, with 375,265 leaves and
5,952,163 states at depth at most 32. Starting-axis bounds,
regular series, and mode counting are as in
[the earlier sweeps](zerolimit.md#coverage-and-replay).
The checker verifies the new decimal thresholds against neighboring
binary64 numbers. The tests at .70, .73, .955 and 1.22 use strict
comparisons. The existing non-strict lower threshold .67 lies
strictly above \(2/3\).

## Forward cover

The [forward solver](first43.py) uses the [flux orientation](flux.md)
and the [row-two solver](rowtwo.py) in edge mode. The earlier strip
cover is a prerequisite. The new test is enabled only at a definite
mode sign with a tracked count of zero or one and negative initial
curvature \(c\), so the positive inward sign holds. The variables in
the solver are \(U=cu,\ V=-cv\).

The [records](first43.txt) use several progressively stronger
settings. All are special cases of the exclusion above.

* `early` and `rank0` use the earlier first-node thresholds.
* `dd` increases the threshold on \(GH\) to \(3/128\).
* `mild` also uses \(G>.73,\ r<-1.22\).
* `tighter` permits one flip, retaining \(U>0\).
* `after` permits one flip and drops the sign restriction on \(U\).

The last two settings compute an additional enclosure of \(GH\)
from the same Taylor columns describing the state,
\[
 GH=G\bigl(G(2G-2G^2+rA+cu)-A^2\bigr).
\]
The [divided solver](../zero_divided.md) propagates a common
affine dependence in these columns. Its existing product and sum
bounds keep the rounding error and the quadratic remainder.
Either this enclosure or direct interval evaluation can certify
the upper bound.

Except in `early`, the unverified trial shot uses rank zero
and a smaller finite-difference increment to select the tilts.
The tilts are still clipped at 128. On a mesh of width
\(1/(128m)\), the two shifts together have magnitude at most
\(1/m\le1\), so the 56 starting intervals covering \([-1,49]\)
still include every allowed \(w\). The record checker verifies
that the panels tile each reported square, that all subdivisions
use exactly representable dyadic endpoints, and that each
root or split is accounted for. Each record includes its exact
upper bound on \(K\). Every forward computation has lower bound
zero, and only \(K>0\) is claimed mathematically.

### Recorded coverage

Each square has \(0\le128g\le1\) and \(j\le128q\le j+1\).
The 75 panels cover all 17 columns \(45\le j\le61\) through
\(K=1/2048\). For \(45\le j\le48\) and \(58\le j\le61\) they
extend through \(K=1/1024\). The forward certificates have
8,213,866 leaves, including 755,153 strict derivative tests,
966,272,545 states and maximum subdivision depth 31. This excludes
stationary matches in these squares. Regular solutions with a
nonzero angular differential remain possible.

### Replay

From PC-3461, run with Python assertions enabled, SymPy and
C++20 Clang.

~~~sh
python3 -B research/detached/order_three/first43.py --records-only
python3 -B research/detached/order_three/first43.py --jobs 6
~~~

The first command checks the records and rational arithmetic.
The second additionally regenerates the reverse and forward runs
and compares the counts, including the level and state totals.
