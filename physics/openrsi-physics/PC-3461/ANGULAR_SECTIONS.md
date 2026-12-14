# Certified angular graphs and a test for additional transitions

Use ordered axes and the normalization of [the shooting theorem](UNIFORM_SHOT.md).
The data are the two first-axis values \(g=G(0),p=P(0)\) and the angular
constant \(K\). We prove two results.

* Each of [the ten earlier non-affine brackets](SHOT_EXAMPLES.md)
  contains **exactly one** solution. In a larger three-dimensional
  box there is exactly one analytic graph \(p=p(g,K)\) over a
  specified rectangle. In particular projection to \(K\) is
  regular there. The signs of the derivatives are given below.
* On a compact angular band below resonance there is a finite
  interval certificate of absence of transitions **if** the two
  fixed-level derivatives never vanish together at a match.
  There is also a weaker sufficient condition excluding detached
  components with their highest level in the band. It permits
  saddles and even some singularities. We give the tests in §3
  and describe how to count the fibers in §4.

The first result is an actual interval calculation. We have not
certified whole bands by the second test. In particular the ten
graphs do not establish global counts at their angular levels.

## 1. The ten graphs

Take the exact rational centers \((g_c,d_c)\) in
[shot_examples.py](shot_examples.py), in the order of its two
lists. Set
\[
 p_c=2g_c(1-g_c),\qquad
 K_c=2g_cp_c\{d_c+2(1-g_c)(p_c-g_c)\}.
\]
With \(r=10^{-e},\ s=r/2000\), prescribe **both**
\(|g-g_c|\le s\) and \(|K-K_c|\le s\). There is exactly one
matching \(p\) with \(|p-p_c|\le r\). It is interior and of
the indicated order. Decimals in the middle column below are
rounded for identification only.

| Row | Order | Approximate \(K_c/K_n\) | \(e\) | \(W(0)\) | \(p_g\) | \(p_K\) |
|---:|---:|---:|---:|:---:|:---:|:---:|
| 0 | 0 | .685280 | 8 | − | − | + |
| 1 | 0 | .577197 | 6 | + | − | − |
| 2 | 1 | .930687 | 8 | − | − | + |
| 3 | 2 | .979724 | 9 | − | − | + |
| 4 | 3 | .999833 | 10 | − | − | + |
| 5 | 0 | .286631 | 6 | + | − | − |
| 6 | 1 | .849925 | 8 | + | − | − |
| 7 | 2 | .934807 | 10 | + | − | − |
| 8 | 1 | .602573 | 8 | + | − | − |
| 9 | 2 | .753295 | 10 | + | − | − |

Let \(\lambda=K/(2gp)-2(1-g)(p-g)\) be the actual second
derivative at the axis. It has the strict sign of \(d_c\)
throughout. At the right section use the pair \((u,v)\)
divided by \(\lambda\), as in the earlier brackets. Put
\[
 F=v-u h_R/32,\qquad
 dI=\frac{dF}{\pi u(1+(h_R/32)^2)}\quad\text{at a match}.
\]
The identity follows by differentiating the angle difference
in [the shooting equation](UNIFORM_SHOT.md#3-the-shooting-function).
There \(u\) has sign \((-1)^{n+1}\) by the zero count.

The [replay](angular_sections_replay.txt) reports three partials of
\(F\), then an upper enclosure for
\[
 \frac{|F(g_c,p_c,K_c)|+s(\sup|F_g|+\sup|F_K|)}
      {r\inf|F_p|}.
\]
All bounds for derivatives are on the full box. The ratio is
strictly below one and \(F_p\) has fixed strict sign. By the mean
value theorem the opposite \(p\)-faces have opposite strict signs.
Existence, uniqueness and analyticity follow. The six signs at
the end of each row are those of the derivatives of \(I\) in the
following directions at all matches in the box,
\[
 \partial_g,\quad\partial_p,\quad\partial_K,\quad
 g\partial_g+p\partial_p+3K\partial_K,\quad
 p\partial_p+2K\partial_K,\quad p\partial_p+K\partial_K .
\]
The last three are the [ray](ADS_RAYS.md) and the fixed
\((g,J)\) and \((g,D)\) cuts of [the parity theorem](AXIS_PARITY.md).
All three are positive. The table uses \(p_j=-F_j/F_p\) and
\(W(0)=-10\lambda/3\).

The script also verifies containment of every earlier bracket.
On its original curve \(p=2g(1-g)\), either \(g\) is fixed and
\(dK/d\lambda=2gp>0\), or \(\lambda\) is fixed and the code bounds
\(F_g+(2-4g)F_p+K'(g)F_K\) away from zero. Thus each earlier sign
change is simple and unique on its own curve as well.

## 2. Verification of the derivatives

Run `python3 -B angular_sections.py` with python-flint 0.6 and
assertions enabled. The [calculation](angular_sections.py) uses
210-bit Arb arithmetic. All radii in §1 describe exact rational
boxes. Larger balls introduced by rounding are enclosures.

**Regular end.** Differentiate the divided series of
[the example calculation](SHOT_EXAMPLES.md#initial-series) in
the three directions \((\delta g,\delta a_0,\delta\lambda)\)
induced by changing \(p,g,K\) separately. Here
\(a_0=p-2g(1-g)\). In the recurrence \(\delta C=6\delta G\).
The code checks that a *linear* complex perturbation in each of
these directions of radius \(1/64\) stays in the proven polydisk.
After degree 80 the error per normalized component at the cut is
at most \((4/3)4^{-81}\), with an extra factor 64 for a derivative
by Cauchy's estimate. This applies to the tail itself.

**Middle.** With \(z=(G,A,r_{\rm flow},u,v)\), write \(Z\) for one
derivative. Advance the polynomial equations
\[
 z'=f(z,\lambda),\qquad
 Z'=f_z Z+f_\lambda\delta\lambda .
\]
The five components of \(Z\) and \(\delta\lambda\) are divided by
one positive constant on each step. This is an exact rescaling.
Use the same [defect argument](SHOT_EXAMPLES.md#interval-flow)
at degree 38 on this ten-dimensional field. The code bounds
each Jacobian row sum in the tube, including the derivatives
of the coefficients in the tangent equations. For example the
last row costs at most
\(10+3(|r_{\rm flow}|+|v|+|\delta r_{\rm flow}|+|\delta v|)/2\)
with scaled tangents. Separately propagate the exact center by
the earlier five-dimensional method at degree 40. Intersect the
state boxes after each step with the center plus the three
partial-derivative boxes times their input variations. This
follows by integrating the differential along the segment from
the center. All trajectories use the same step before the event.

**Right cut.** Enclose the crossing time by the interval Newton
test of the earlier brackets. Project the tangent to the moving
event by replacing \(Z\) with
\(Z-f\,\delta r_{\rm flow}/r_{\rm flow}'\). For inverse data
\((G_0,a_0^R,d_0^R)=(G,-32A,1024\lambda u)\), the norm of the
derivative of the inverse solution is at most
\[
 \frac87\max\{|\delta G_0|/2,|\delta a_0^R|/10,|\delta d_0^R|/80\}
\]
by the [inverse contraction](UNIFORM_SHOT.md#2-one-regular-equation-at-both-axes).
The prescribed triple enters the integral operator additively.
Starting with this bound, enclose both the integral and its
derivative twelve times on the whole segment. In particular for
\(H=1-2Ct\), one uses \(\delta(1/H)=2t\delta C/H^2\). The last
row integrates the derivative of the same weighted expression
as in the earlier calculation, with mass \(1/4\). This gives
the asserted derivative of \(F\). The positivity, right-jet and
zero-count checks are made on the entire box.

## 3. Testing a whole angular band

Fix an order and a closed positive band \([a,b]\) strictly below
\(K_n\). Work with the **completed** sheet. Throughout this
section take \(F=I-(n+1)\), or a nonvanishing analytic multiple
near its zeros. In particular the divided residual in §1 is
allowed locally, checking the order separately. Put
\[
 B=(F,F_g,F_p),\qquad H=\nabla^2_{g,p}F .
\]
There are two different sufficient tests.

1. If \(B\ne0\) everywhere on the sheet, there are no transitions
   in the band. Indeed \(K\) is a submersion by implicit functions.
   Compactness gives a product over the interval. The two distinct
   affine sections can be followed by choosing a local lift of
   the level direction tangent to each of them before patching by
   a partition of unity. Thus the signed diagrams agree as well.
2. To exclude a detached component whose **highest level** belongs
   to the band, it suffices at each match to prove
   \[
      B\ne0\quad\text{or}\quad \det H<0
      \quad\text{or}\quad -H/F_K\text{ has a positive direction}.
   \]
   The last alternative requires \(F_K\ne0\). This is independent
   of the defining multiple at \(B=0\). Every detached component
   attains its maximum by compactness above any positive level it
   reaches, even if it approaches zero. At a maximum the first
   test is impossible, and the last would give a curve to higher
   levels by the second derivative test for implicit \(K\). If
   \(\det H<0\), arbitrarily close points of the same plane have
   opposite signs of \(F\). They keep their signs at slightly
   higher levels, yielding zeros arbitrarily near the maximum
   by continuity. These zeros are in the same component by local
   path connectedness of the analytic zero set. This argument
   also applies when the full gradient vanishes. At either band
   boundary use the open shooting domain on both sides.

When the indicated strict tests hold everywhere, each admits a
finite certificate. To see this, use the compact representation
and [outer exclusions](UNIFORM_SHOT.md#5-a-compact-exact-search-on-a-positive-band).
On a neighborhood of each true hit one can enclose the function
and its first two derivatives to arbitrary accuracy as the box
shrinks. For the regular germs use the contraction on a slightly
larger complex input neighborhood, then Cauchy for the errors of
differentiated iterates. The time disk may be shortened before
switching to ordinary integration. In the middle, differentiate
the polynomial field twice and use convergent Taylor steps on a
finite compact trajectory. The event denominator stays bounded
away from zero. The inverse real-segment contraction permits the
same complex input argument. At a divided resonance use the
auxiliary mode, avoiding division by the actual zero amplitude.
The lift can be tracked on finitely many overlapping angle charts.
These methods converge locally by the strict guards and regularity
of the actual trajectory. Compactness gives a finite cover of the
hits by strict tests. The complement is exhausted by outer
exclusions. One can interleave refinements of these two searches
without requiring an advance estimate of the mesh size.

## 4. Counting and distinguishing simple transitions

At a zero of \(B\),
\[
 \det DB=F_K\det H
\]
in coordinates \((g,p,K)\). If this is nonzero, interval Newton
or a contraction with an approximate inverse isolates the point.
The Hessian of the level in the plane is \(-H/F_K\). Definite
sign gives an isolated point at the critical level and a small
circle on just one side, above for a minimum and below for a
maximum. Indefinite sign gives the four local arms of a saddle.
The pairing **outside** this neighborhood matters for a count.

If every zero is simple and none lies on the band boundary,
compactness gives finitely many of them. The preceding outer
search with isolating boxes added can then certify completeness
of this list. Indeed the preconditioned map \(x\mapsto x-MB(x)\)
with \(M\) close to the inverse derivative contracts sufficiently
small boxes centered sufficiently close to the root into their
interiors. Its fixed point is a zero since \(M\) is invertible.
Disjoint critical levels can be separated by refinement. Equality
of unrelated critical values does not follow from overlapping
enclosures.

For clarity, counts on a regular rational slice are also amenable
to finite tests. Use outer exclusions off the hits in the
\((g,p)\)-plane. On each remaining sufficiently small rectangle
certify a strict sign for either partial of \(F\). Choose a
rational mesh avoiding vertex hits and tangent edge hits. Such
meshes exist by compactness and the regular value theorem applied
to the coordinate projections on the smooth compact fiber.
Their regular values form open dense sets. Isolate the simple
edge roots with intervals, excluding the rest of each edge.
Where, say, \(F_p\ne0\), each vertical segment has at most one
root. The horizontal-edge roots subdivide the \(g\) range into
intervals on which opposite boundary signs specify exactly the
pieces of graph. This determines the pairing of the boundary
hits without any global monotonicity assumption. Glue equal
edge hits and count circles. Locate the two affine marks by
the known affine solutions, refining the mesh to separate them
and keep them off edges. On every unmarked circle the sign is
constant and can be sampled at any enclosed hit. The marked
circle gives one open arc of each sign by
[the fixed-level paths](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
This procedure allows extra circles on the same attached surface.
Detecting one would not by itself prove detachment.

These are termination arguments under the stated strict or
simplicity hypotheses. No uniform lower bound on the derivatives,
or general exclusion of degenerate critical points, is assumed
for the original problem.
