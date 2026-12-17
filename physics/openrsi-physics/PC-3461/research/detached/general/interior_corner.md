# Strict positivity for every initial warp at least one third

Use \(Q_x(0)=1,\ g=G(0),\ P=G_x(0)+2g(1-g)\),
\(S=-G_{xx}(0),\ D=2(1-g)(P-g)-S\), and
\[
 K=2gPD=k(m),\qquad k(m)=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2 .
\]

**Computer-assisted theorem.** On all regular stable half-lines at
positive angular constant and either sign of the initial curvature,
\[
                      g\ge 1/3\quad\Longrightarrow\quad X\Phi>0 .
\]
Hence the [signed count](slope_degree.md) is the actual count for each
prescribed pair \((g,S)\) in this warp range with \(S\ne0\).
For \(S=0\) use the constant solution rule. This proof is outside Lean.

The [warp calculation](interior_warp.md) leaves the pressure rectangle
\[
       1/3\le g\le11/32,\qquad 3/8\le P\le7/16                  \tag{1}
\]
to be checked away from the upper angular endpoint. On this
rectangle the following independent calculation gives
\(X\Phi>0\) for every regular stable half-line with \(m\ge348/1024\).
The orientation and \(X=\partial_P+2(1-g)\partial_D\) are as in
[the half-line interval proof](halfline_interval.md).
The [last calculation below](#the-final-high-angular-box) covers
the exception in the warp proof near \(m_e\).

## Restricting the angular parameter

Write \(A(m)=2m^3(1-m)\), \(t=g^2P/A(m)\).
The initial volume inequality and (1) give
\[
 k(m)\ge P^2(4g-6g^2-P)\ge (3/8)^2(c-3/8)>k(97/256),
 \qquad c=4(11/32)-6(11/32)^2 .
\]
Indeed \(4g-6g^2\) is decreasing on the indicated interval and
\(2c>3(7/16)\), so \(P^2(c-P)\) increases there. Thus \(m<97/256\).
Also \(g^2P\ge1/24\). If \(90\le i\le96\) and
\(i/256\le m\le(i+1)/256\), then
\[
 t\ge\frac{1}{24 A((i+1)/256)}>j_i/32,\qquad
 (j_{90},\ldots,j_{96})=(22,20,18,18,16,16,14).
\]
These are the [certified regular-axis rows](halfline_interval.md#3-regular-axis-interval-coverage).
The [driver](interior_corner.py) checks these comparisons over the
rationals. Thus we need only \(m\le90/256\).

## A rectangular interval cover

Use the regular-axis variable \(x_0=\sqrt{2m(1-m)/P}\), so
\(g=mx_0\sqrt t\). Over the remaining range
\[
  1\le x_0\le 9/8,\qquad 23/32\le t\le1 .
\]
The pressure bounds give both bounds on \(x_0\), since
\(2m(1-m)\ge4/9>7/16\) and \(2(90/256)(1-90/256)<(3/8)(9/8)^2\).
The lower bound on \(t\) follows by using \(A(90/256)\) in
\(1/(24 A(m))\). The upper bound is volume monotonicity.

Take twelve closed intervals \([j,j+1]/1024\), \(348\le j<360\).
Use the full rectangle in \(x_0,t\) on every interval. The
[earlier shrinking-box driver](slope_upper.py) is modified only in
its initial box and domain filters. In particular we **remove**
both conditions requiring \(g\le m\) and positive \(S\).
Instead reject boxes missing (1) or violating the displayed polynomial
lower bound \(k(m)\ge P^2(4g-6g^2-P)\). The argument for the regular
germ, the two ends of the radial motion, the conical orientation
tests and the numerical conventions is unchanged from the
[varying-angular proof](halfline_interval.md). All boxes succeeded.

The overlap follows from
\[
 k(348/1024)>0.043889301-1/16384 .
\]
Since \(k\) decreases, the computation joins any proof on (1) from
that angular value through the upper endpoint without a gap.

## The final high-angular box

Let \(c_*\) be the binary64 value of 0.0438893, which lies strictly
between 0.04388929 and 0.043889301. Put \(\delta=c_*-K\) and
\(m_e=(1+(81/1024)^2)/3\). In addition to the preceding rectangle,
use the same calculation on
\[
 1/3\le g\le43/128,\qquad 27/64\le P\le7/16,\qquad
                         0\le\delta\le 1/65536.                 \tag{2}
\]
We may assume \(m\ge m_e\) by the [upper strip](contact_upper.md).
The inequality \(k(1381/4096)<0.04388929-1/65536\) implies
\[
   1373.875/4096<m_e\le m<1381/4096 .
\]
Use the interval \([1373.875,1374]/4096\) and seven more intervals
\([j,j+1]/4096\) for \(1374\le j\le1380\). Here \(g^2P\ge3/64\)
and \(P\ge27/64\), so the full needed ranges satisfy
\[
   59/64\le t\le1,\qquad 1\le x_0\le33/32 ,
\]
by the same comparisons at \(m=1381/4096\). The raw filters use the
tighter upper bound on \(g\) and lower bound on \(P\) from (2). As
before no trajectory is discarded on the basis of a computed location
of the stable surface.

## Joining the covers

For \(g\ge1/3\), the [174 regular tiles](interior_warp.md)
and the earlier large-warp theorem suffice outside (1).
On (1), the first twelve angular intervals and the regular-axis
rows cover all \(m\ge348/1024\). Below that value,
\(K>0.043889301-2^{-14}\), so the
[additional warp calculation](interior_warp.md#the-two-omitted-tiles-near-the-upper-angular-endpoint)
applies outside (2). On (2), the upper strip covers \(m\le m_e\).
The eight smaller intervals cover the rest of (2). All joins
are covered on both sides of the common boundary.

## Replay

~~~sh
python3 -B research/detached/general/interior_corner.py --jobs 3
~~~

On the first twelve intervals there were 156,314 nodes with maximum depth 22. The leaves comprise
21,755 cone tests, 49,104 flow exclusions and 7,304 input exclusions.
The calculation used 18,575,167 trial steps.

On the eight smaller intervals there were 785,088 nodes with maximum
depth 23. The leaves comprise 79,123 cone tests, 287,982 flow
exclusions and 25,443 input exclusions. The calculation used
175,059,526 trial steps. Use the [warp replay](interior_warp.md#replay)
for the other portions of the proof.
