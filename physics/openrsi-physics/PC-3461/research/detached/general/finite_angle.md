# Removing part of the curvature witness region by four first variations

In the [one-sided curvature test](bend_normal.md), write
\(y=(2\log g,P,D)\), \(w=2(1-g)\), \(X=(0,1,w)\),
\(e=X/|X|\), \(n=\nabla F/|\nabla F|\), \(\mu=n\cdot e\).
Here \(F\) has the orientation for which \(XF>0\) is the desired
sign. The [integral representation](contact_integral.md#5-a-common-integral-formula-for-the-curvature-tests)
gives \(n=\mathfrak n/|\mathfrak n|\). It suffices on some sets to
bound this unit vector, without evaluating the curvature integral.

**Computer-assisted result.** On all regular stable shots satisfying
(1) of [the one-sided argument](bend_normal.md) and
\[
                   g\le1/16\quad\text{or}\quad K\le7/512,       \tag{1}
\]
one has \(\mu>1/4\). In particular no shot in this part of the search
can be a witness for the curvature threshold 165 with \(0<\mu<1/4\),
or 120 with \(1/16<\mu<.245\). This excludes the entire tangent cone
\(|\xi+e|\le1/4\) there, since \(n\cdot\xi=0\).

**Consequence for the original derivative.** Over **all** regular
stable shots with \(0<K<32/729\), (1) implies \(X\Phi>0\), or
equivalently \(XF>0\) in the nonconstant chart. Indeed, a nonpositive
shot would satisfy all the necessary bounds
of [the contact problem, §7](slope_contact.md#7-inside-the-polynomial-band).
These include \(g^2P<7/128\) by
[the volume test](slope_contact.md#1-compactness-and-a-uniform-finite-bound).
Thus it would meet the enlarged jet bounds of the one-sided
test, including its polynomial conditions on every closed tile.
It would then have \(\mu>1/4\), a contradiction. Constants have
their separate strict sign. Thus the [signed count](slope_degree.md)
is the actual solution count over all angular levels for
\(g\le1/16,\ S\ne0\). For arbitrary \(g,S\) there is at most one
solution with \(0<K\le7/512\). Indeed for \(S\ne0\) the admissible
slopes form a single interval by [the sign argument](halfline_order.md).
Since \(dK/dP=2g[D+2(1-g)P]>0\), the angular cutoff keeps an initial
interval of these slopes. Between any two roots on it there would
have to be another crossing which is not strictly upward, impossible
by the positive derivative at every root on this interval. The
signed count over all levels need not equal the count on the shorter
interval. At \(S=0\) only the constant solution can occur and it
requires \(1/3<g<1/2\).
These bounds improve \(1/32,\ 15/2048\) in the
[previous low-warp result](band_axis.md). The [full angle calculation](scale_upper.md)
extends this argument across the rest of the band. No numerical cap on
curvature itself is asserted here.

## 1. The finite test

Let \(\sigma,\tau\in\{-1,1\}\) independently and set
\[
 V_{\sigma,\tau}=X+\sigma\,\frac{37}{64}(1,0,0)
                +\tau\,\frac{17}{64}(0,-w,1).
\]
We test **positive terminal orientation** in all four directions.
These are regular variations of the initial-value problem, with
\[
 \delta g=\sigma\frac{37}{128}g,\quad
 \delta P=1-\tau w\,17/64,\quad \delta D=w+\tau\,17/64,\quad
 \delta K=2(\delta g\,P D+g(\delta P\,D+P\,\delta D)).
\]
In particular \(\delta K>0\), since \(w<2,\ w>1,\ P\le1/2\) and
\(2(1-2\cdot17/64)>37/128\). The checker also requires a positive
interval lower bound before accepting a cone.

Put \(u=(1,0,0),\ v=(0,-w,1)/|X|\). The basis \(e,u,v\) is orthonormal.
By taking the worst signs in the four positive inequalities one gets
\[
 \mu>\frac{37}{64|X|}|n\cdot u|+\frac{17}{64}|n\cdot v|
       \ \ge\ \frac{\sqrt{1-\mu^2}}{\sqrt{15}}.
\]
Indeed \(|X|^2<5,\ 15(37/64)^2>5,\ 15(17/64)^2>1\).
This proves the claimed strict lower bound.

The [incoming and positive-end cones](halfline_interval.md)
work for arbitrary variations with increasing angular constant.
A successful test on a stable trajectory proves the sign of
\(\mathfrak n(V_{\sigma,\tau})\). Each direction may succeed at
a different cut. Even when a cut is defined using the trajectory,
the resulting time shift is tangent to the stable set. This use of
finite cuts avoids propagating the quadratic forcing and avoids the
late entry requirement of the [curvature quotient](bend_tail.md).

## 2. Validated cover

Use the [polynomial coordinates](core_graph.md#1-locating-the-candidate-set)
on \(i=0,\ldots,10,\ j=3,\ldots,7\) with
\[
 s=D-f_{ij}(g,P)\in[-5/8192,1/1024].
\]
Use \(i=1\) on the shared edge \(g=1/16\). This is permitted by the
all-tiles condition on the witness. Thus on \(i=0,1\) the solver
checks the whole indicated region, and on \(i\ge2\) only
\(K\le7/512\) is needed. The alternate quick calculation checks
only \(K\le1/128\) on all tiles. These tests include both signs of
\(S=2(1-g)(P-g)-D\).

The [driver](finite_angle.py) modifies the interval solver of the
polynomial proof. In particular the earlier exclusion by a table of
volume ratios conditional on \(XF\le0\) is removed. The initial
restrictions are those in (1) of the one-sided test, the angular
cut in (1) above when applicable, and nonnegative initial volume
velocity, \((6g-4)gP+P^2+2gD\ge0\). A strict comparison of a
binary64 endpoint against the nearest binary64 representation of a
decimal cutoff also implies the strict comparison against the exact
decimal. The running volume bound and the other state exclusions
are unchanged, including the bisections in \(m\), regular axis germ,
Taylor tail conditions and conditioning on the pressure.
The arithmetic and compiler assumptions are as in
[the flow verification](../../../MIDDLE_FLOW.md). All accepted
orientations use the incoming or positive cones. When the enclosed
physical radial velocity is strictly negative the solver permits
the cone test only for \(d=\sqrt{3m-1}>.65\) or, for subintervals
11–16 of the two split tiles, \(d>.62\). Only the
[two high rows](../../../HIGHER_CONE.md) and the
[quadratic cone](../../../QUADRATIC_MODE.md#3-a-larger-cone-for-an-earlier-test)
can then apply. They explicitly allow negative canonical radial
velocity. The varying-\(K\) extension is the
[incoming cone proof](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant).
The optional extra intersection from the small-warp solver is omitted.

**Sharing the Taylor model.** For each direction compute
\(\delta s=\delta D-f_g\delta g-f_P\delta P\).
For the three input slots \(g,P,s\) set the weights in the axis
germ and every subsequent step to the componentwise maxima of the
four upper magnitudes of the directional derivatives. For a quadratic
monomial use the product-rule weight \(h_i w_j+h_j w_i\), with
\(h_i\) the input radii. All majorants in the solver increase weakly
with these nonnegative weights, so a single derivative error bound
covers all four directions. When evaluating a cone, contract the
three linear coefficients with the chosen direction and add the
shared quadratic and remainder bounds. The orientation mask for a
box is updated only by successful cone tests. Each box needs either
all four flags or a state exclusion. Failure of integration, depth,
or node limits gives no positive certificate.

## 3. Replay

Run from the problem root, with assertions enabled and the usual
C++20 compiler settings of the project.

~~~sh
python3 -B research/detached/general/finite_angle.py --jobs 4
python3 -B research/detached/general/finite_angle.py --quick --jobs 3
~~~

The full replay subdivides each of \((1,4),(1,5)\) into 16 equal
warp subintervals before recursion. The quick version has one root
per tile. Use `--source` for generated C++ and `--algebra` to
check the numerical inequalities and source hash alone. The runs
overlap. Counts are work totals and do not count geometric solutions.

| Run | Root boxes | Nodes | Four positive tests | Excluded leaves | Trial steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| Full (1) | 85 | 517,241 | 114,291 | 144,372 | 23,465,635 | 24 |
| \(K\le1/128\) | 55 | 29,627 | 3,168 | 11,673 | 965,479 | 24 |

The [root counts](finite_angle.tsv) record the two covers. A single
full replay with the final source reproduced all 85 full-cover records
exactly, including the depths. It used the low-warp tile for the
\(g=1/16\) seam and allowed the two high rows down to \(d>.62\)
on the subdivisions indicated in §2.

The calculations and geometric argument are outside Lean.
