# Strengthened pressure and transverse bounds at a possible contact

Use unit inward slope and the [raw half-line variables](slope_contact.md)
\[
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad D=K/(2gP),\quad
 S=2(1-g)(P-g)-D,\quad H=D+109g/256.
\]
Let \(X=\partial_P+2(1-g)\partial_D\) vary the slope at fixed
\((g,S)\). The residual \(\Phi\) measures actual minus stable log-volume
velocity at a late cut.

**Computer-assisted theorem.** On every regular stable half-line
with \(0<K<32/729\), a failure of \(X\Phi>0\) requires all of
\[
 \begin{gathered}
 P<3/4,\qquad D>1/8,\qquad H>13/64,\qquad S<1,\\
 H\ge1/4\ \Longrightarrow\ P<5/8,\qquad
 H\ge1/2\ \Longrightarrow\ P<1/2,\\
 (g\le1/32\ \text{and}\ P\le5/8)\ \Longrightarrow\ H>9/32 .
 \end{gathered}
\]
Thus simultaneous first- and second-derivative zeros are impossible
outside these restrictions. The proof leaves a smaller region where
a contact remains possible. It uses interval arithmetic outside Lean.

In particular, for every prescribed \(0<g<1, S\ge1\), the
[signed count](slope_degree.md) gives the actual number of solutions
over all positive angular levels. It is one when
\(g<\alpha(1+S/[2g(1-g)])\) and zero otherwise. Indeed every zero
crosses upward in this range by the [orientation](halfline_order.md).

## Cover

Assume \(X\Phi\le0\). We can discard the constant case by its
[strict derivative](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).
Use the [previous search domain](slope_contact.md#5-a-smaller-search-entirely-at-positive-angular-constant).
Specifically, the [small-warp](interior_axis.md), [jet](interior_faces.md),
[large-warp](interior_corner.md), [pressure](interior_geometry.md) and
[angular](contact_upper.md) estimates, together with the raw bounds,
give
\[
\begin{gathered}
 1/512\le g\le1/3,\quad 1/512\le D\le13/8,\quad
 1/512\le P\le3/2,\quad g+D\ge1/128,\quad P+D\ge1/4,\\
 g^2P<7/128,\qquad 27/2^{20}\le 2gPD\le K_e<0.04388929,\\
 (6g-4)gP+P^2+2gD\ge0 .
\end{gathered}
\]
The last inequality is the sign of the initial volume derivative.
The previous pressure proof already covers \(H\ge1, P\ge1/2\) and
\(H\ge1/4, P\ge1\).

Write \(\beta=109/256\). For the pressure boxes use
\[
 r=2^{-n-1},\quad t=\min(8r,3/16),\quad
 s=P+dg+a(H-3r),
\]
and the single input box
\[
 0\le s\le7/2,\qquad 0\le g\le2t,\qquad 2r\le H\le4r.
\]
Indeed \(H\ge\beta/128>1/512\), and \(g\le H/\beta<16r\).
The shell coefficients satisfy \(0\le d\le15/4\) and
\(0\le ar\le1/2\). Every pressure input has \(1/2\le P\le3/2\),
so \(s\) lies between \(1/2-1/2=0\) and
\(3/2+(15/4)(3/8)+1/2<7/2\).
The chosen \(a,d\) guide the subdivision. Their quality as estimates
of the stable locus is irrelevant to the proof.

| Group | Shells \(n\) | \(H\) | \(P\) |
|---|---|---|---|
| top | 3 to 9 | \([1/512,1/4]\) | \([1,3/2]\) |
| edges | 1 and 4 to 9 | \([1/2,1]\) or \([1/512,1/8]\) | \([1/2,1]\) |
| mid | 2 and 3 | \([1/8,1/2]\) | \([3/4,1]\) |
| low | 2 | \([1/4,1/2]\) | \([5/8,3/4]\) |

All endpoints are included. These rows and the previous pressure proof
give \(P<3/4\) and the two stronger bounds for \(H\ge1/4, H\ge1/2\).
The remaining boxes specialize the chart as follows.

* **cap** takes \((P,g,H)\) in
  \([3/64,3/4]\times[0,3/8]\times[0,13/64]\).
  As \(P+D\ge1/4\) and \(D\le H\), this covers every case with
  \(H\le13/64\).
* **smallD** takes \((P,g,D)\) in
  \([1/8,3/4]\times[0,3/8]\times[0,1/8]\), using \(\beta=0\)
  in this chart. Again the sum bound gives the lower pressure endpoint.
* **curve** takes \((P,g,H)\) in
  \([0,5/8]\times[0,1/32]\times[13/64,9/32]\).
  All three boxes use zero tilt and shear.
* **highS** imposes \(S\ge1\), with \(5/8\le P\le3/4\),
  \(13/64\le H\le1/4\), \(0\le g\le1/8\).
  Use \(s=P+3g/2+4(H-1/4)\) in \([7/16,15/16]\),
  containing the full range by direct substitution.

To check the claim about \(S\), use
\[
 S=2P-H-(2P+2-\beta)g+2g^2 .
\]
This is increasing in \(P\) and decreasing in both \(g,H\) at
fixed other inputs on the search box. If \(P\le5/8\) and
\(g\le1/32\), the curve and cap calculations give
\(S<5/4-9/32<1\). If \(P\le5/8\) and \(g\ge1/32\),
the upper estimate at \((P,g,H)=(5/8,1/32,13/64)\) is less
than one. For \(P>5/8\), we already know \(13/64<H<1/4\).
At \((3/4,1/8,13/64)\) the upper estimate is again below one.
The highS calculation excludes the rest.

## Validated tests

The [driver](core_pressure.py) uses the same axis expansion and flow as
[the first pressure cover](interior_geometry.md), with the sharpened
[warp and velocity tests](interior_warp.md#tests-on-each-box).
At every shell recover \(P=s-dg-a(H-3r), D=H-\beta g\) and use
\[
 512\,\delta(s,g,H)=(1+2a(1-g),0,2(1-g)),\qquad
 512\,\delta K=2g[D+2(1-g)P].
\]
This gives \(\delta=X/512\), with \(\delta K>0\) for all physical
initial states. The degree-28 initial series at \(x=5/16\)
encloses both the state and this variation.

Intersect the direct interval for \(K=2gPD\) with the nonnegative
range ending at the binary64 value of \(0.04388930\).
Whenever the resulting upper bound is below \(0.04388932\),
use the two independent 18-step bisections starting from
\([343/1024,1/2]\) and the warp proof's threshold table for
\(g^2P/[2m^3(1-m)]\). At every cut require
\(G^3L\le2m_+^3(1-m_+)\) where \(m_+\) is the upper enclosure
of \(m\). If unavailable use \(m_+=1/2\) and skip cone tests.
Use the same tighter restriction on the log-volume displacement as in
[the warp proof](interior_warp.md#sharper-volume-test-for-the-lower-tiles).
The restrictions condition state values only and leave the physical
variation unchanged.

All eleven incoming and three late positive cone tests are inherited.
On the mid and lower boxes the ordinary step can increase to \(1/4\)
at velocity scale up to \(3/2\), as in the angular tiles of the warp
proof. Each step still requires the same validated error bounds.
Unsuccessful tests lead to further integration or binary subdivision.
The checker verifies both center shifts exactly. Exceeding a depth or
work budget fails the box.

## Exact split of the mid shell at \(n=3\)

Use the [earlier prefix method](interior_warp.md#verification-of-the-angular-interval)
to cover \(0\le s\le147/128\) with the mid solver. The subdivision
tries the lower child first and returns immediately on failure. All
ancestors straddling \(147/128\) split in \(s\) whenever they split.
Indeed at the root and along the path lower, upper, lower, upper,
lower, lower we have \(h=\max(r_g,3r_H)=3/16\) through the six
splits. If \(x,r_s\) are the current center and radius, the test is
\[
 r_s>\min(4h,\max(h/4,|x-1.11|/2)).
\]
The minimum slack on these six split decisions is \(1/128\), far
above rounding error. They reach \([35/32,147/128]\). Consequently
a node with \(s\)-center above \(147/128\) whose \(g\)-center
differs from \(3/16\) certifies the entire closed lower prefix. It
cannot be a straddling ancestor, and no upper node is reached until
the lower subtrees finish.

The decisive report at 580,000 visits after 33,368,256 attempted steps
has centers \(1.175781,0.005859375\) for \(s,g\). The driver checks
the margins allowing absolute error \(10^{-5}\) for the seven
significant digits printed, then stops the worker. The original
unsplit run eventually hit its work limit in the upper region, so no
other part of that run is needed. The independent **suffix** run
uses \(s\in[147/128,7/2]\), with center \(595/256\) and radius
\(301/256\), and unchanged \(g,H\) intervals. It passed to completion.

## Replay

Use Python 3.9+ and Clang C++20 with assertions enabled under
[the earlier arithmetic assumptions](contact_interval.md#3-tests-and-arithmetic).

~~~sh
python3 -B research/detached/general/core_pressure.py --jobs 2
~~~

Use `--part top` to run one group or `--source top` to inspect its
translation unit. Each final cell count must equal twice the number
of accepted leaves minus the number of roots.

| Group | Roots | Cells | Positive cones | Exclusions | Attempted steps | Max depth |
|---|---:|---:|---:|---:|---:|---:|
| top | 7 | 415,139 | 79,050 | 128,523 | 21,374,885 | 31 |
| edges | 7 | 59,799 | 0 | 29,903 | 660,190 | 23 |
| mid | 1 | 78,103 | 5,624 | 33,428 | 3,071,769 | 32 |
| suffix | 1 | 80,265 | 6,470 | 33,663 | 3,392,993 | 33 |
| low | 1 | 432,857 | 60,517 | 155,912 | 23,270,116 | 34 |
| highS | 1 | 33,805 | 2,122 | 14,781 | 1,385,388 | 24 |
| cap | 1 | 142,891 | 0 | 71,446 | 1,792,589 | 26 |
| smallD | 1 | 38,085 | 0 | 19,043 | 323,665 | 26 |
| curve | 1 | 443,883 | 0 | 221,942 | 5,757,509 | 25 |
| All | 21 | 1,724,827 | 153,783 | 708,641 | 61,029,104 | 34 |


The table counts completed roots only. The mid prefix is additional.
Including its trace brings the totals to 2,304,827 visits and
94,397,360 attempted steps.
