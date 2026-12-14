# An order-zero exclusion from the range after subtracting a tilt

The [larger variance disk](ZERO_BLOCKS.md) strengthens the two
range cutoffs below to .0734 and .0805. It uses the exact
inequality (2) proved here.

Use the ordered negative-Λ problem on \([0,1]\), with
\(\Lambda=-1,\ c=1\). Orient a non-affine order-zero profile so
that \(W=G'''/G>0\). The minimum and maximum in the formulas
include both endpoints. Put
\[
 k_L=Q'(0),\quad k_R=-Q'(1),\quad a=(k_L-k_R)/2,\qquad
 t=2x-1,\qquad R_s=\max(G-st)-\min(G-st).
\]
Here \(s\) is any real number. In particular \(R_0\) is the
ordinary range and \(R_a\) is the range of the deviation from
the affine function with the same endpoint slopes of \(Q\).

**Theorem.** Every point on a detached order-zero component must
satisfy, simultaneously for **all** \(s\),
\[
 \frac{9}{40000}<
 \frac{2sa-s^2}{3}
 +\min\left\{
 \frac{3749}{21600} R_s^2,\quad
 \frac{7793}{54000} R_s^2-\frac3{40}(a-s)R_s
 \right\}.                                                     \tag{1}
\]
This is a pointwise exclusion and requires no lower bound on \(K\)
or either slope. In particular each of the following conditions
gives a path to Kerr with the difference of the slopes fixed.

* \(\max G-\min G\le .036\), in either orientation.
* \(\max G-\min G\le .0393\) if \(k_L\ge k_R\) in the stated
  orientation.
* \(\frac{7793}{54000}R_a^2+a^2/3\le9/40000\).

The first two improve the direct range threshold \(.03\) from
[the order-zero variance theorem](ZERO_ATTACHMENT.md). They are
consequences of a sharper range-to-variance inequality relying on
the known order. The test does not assert that a detached component
exists beyond these bounds, or that the excluded region exhausts
the order-zero problem.

## 1. A variance inequality with one signed moment

For \(f\in C^3[0,1]\), \(0\le f\le1,\ f'''\ge0\), let
\(\mathbb E\) denote unweighted integration over the unit interval.
We prove
\[
 \operatorname{Var}(f)+\lambda\,\mathbb E(tf)\le B_\lambda,
 \qquad B_0=\frac{3749}{21600},\quad
 B_{9/40}=\frac{7793}{54000}.                                   \tag{2}
\]
Take \(N=20\), a shift \(u\) uniform on \([0,1]\), and
\[
 v_i=f((i+u)/N),\quad i=0,\ldots,N-1,\qquad
 m(u)=\frac1N\sum_i v_i .
\]
At each shift the vector lies in the polytope
\[
   0\le v_i\le1,\qquad
   v_{i+3}-3v_{i+2}+3v_{i+1}-v_i\ge0 \quad(0\le i<N-3).
\]
Indeed each third difference is a triple integral of \(f'''\)
over three increments in \([0,1/N]\).
The two exact maxima on this polytope, verified in §2, are
\[
 \max_v\left\{\frac1N\sum_i v_i^2-m^2+
         \frac{\lambda}{N^2}\sum_i(2i+1-N)v_i\right\}
 =\begin{cases}
    739/4320&\lambda=0,\\
    24457/172800&\lambda=9/40 .
 \end{cases}                                                  \tag{3}
\]

For \(u_1<u_2\) the intervals from \((i+u_1)/N\) to
\((i+u_2)/N\) are disjoint up to endpoints. The derivative
\(f'\) is convex, so the negative portion is an interval and
the positive portion has at most two intervals. On each such
interval the total change in absolute value is at most one.
Thus the sum of the signed increments over the disjoint intervals
lies between \(-1\) and \(2\). In particular
\(\operatorname{osc}(m)\le2/N\), hence
\(\operatorname{Var}_u(m)\le1/N^2\) by comparison with the
midrange.

Averaging the grid variance recovers the full variance minus
\(\operatorname{Var}_u(m)\). The moment missing from the grid
average is
\[
 \mathbb E(tf)-
 \mathbb E_u\left[N^{-2}\sum_i (2i+1-N)v_i\right]
 =\frac1N\int_0^1(2u-1)m(u)\,du .
\]
Subtract the midrange of \(m\) inside the integral to bound its
absolute value by \(1/(2N^2)\). Adding \((1+\lambda/2)/N^2\)
to (3) gives exactly (2). This uses all shifts, so it gives
a continuum bound without any quadrature assumption.

## 2. Exact finite verification

The objective in (3) is convex since its quadratic part is
the mean squared norm after orthogonal projection away from
constants. Its maximum is attained at a vertex.
The [checker](zero_range.py) uses only integer and rational
arithmetic. Run it with Python 3.9 or later and assertions enabled.
The [recorded run](zero_range_replay.txt) gives the vertex counts
at all sizes and both maxima.

For completeness the enumeration begins with a point in dimension
zero. At step \(n\) take the prism over the previous polytope with
one more coordinate in \([0,1]\), and for \(n\ge4\) impose just
the last third-difference inequality. The prism vertices are the
old vertices with the new coordinate at either endpoint. Each
prism has full dimension, since a sufficiently small positive
cubic trend added to a constant in \((0,1)\) satisfies every
earlier inequality strictly.

Clipping keeps all feasible vertices and adds exactly the strictly
crossing edge intersections. Indeed a new vertex in the relative
interior of an old face of dimension at least two would have
a line segment through it in the cutting plane. For two vertices,
the old inequalities tight at both cut out their smallest containing
face. The midpoint is strict for every remaining inequality, which
also proves the minimality assertion. Thus the pair forms an edge
exactly when this face contains no third vertex. An edge has at
least \(n-1\) common active equalities by the same relative-interior
argument. The script uses that necessary condition as a filter
and tests the no-third-vertex condition by intersections of
incidence sets, including for nonsimple vertices. All incidences
and feasibility are recomputed from the resulting coordinates.
In homogeneous integer coordinates \(p,q\), with respective signed
cut numerators \(d<0<e\), the new point is \(ep-dq\) up to common
rescaling. This proves exhaustiveness by induction. The final
polytope has 7,474 vertices.

## 3. Applying the bound to a regular profile

By \(Q''=6G-2\), integration by parts gives
\(\mathbb E(tG)=(k_L-k_R)/6=a/3\). Write \(F=G-st\).
Then \(F'''=GW>0\) and \(R_s>0\), so (2) applies to
\((F-\min F)/R_s\). Since \(\mathbb E(tF)=(a-s)/3\) and
\[
 \operatorname{Var}(G)=\operatorname{Var}(F)+(2sa-s^2)/3,
\]
it bounds the variance by the right side of (1).
At variance at most \(9/40000\) the path theorem of
[ZERO_ATTACHMENT](ZERO_ATTACHMENT.md) applies, since the change
of interval leaves the uniform averages unchanged and keeps the
two slopes in a fixed common scale. Reflection if needed preserves
this conclusion on returning to the original ordering.
Taking \(s=0\) or \(s=a\) gives the three stated tests.
The argument and the finite certificate are outside Lean.
