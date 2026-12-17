# Where the integral sign holds and where it reverses

**The original radial sign rule is false.** The [order-eight certificate](reversal.md)
shows a strict reversal and at least three hits at fixed \(g,D/p\).
The [large-order proof](limit_sign.md) gives repeated reversals on
the Kerr-attached family at each fixed interior angular level.
The [positive integral representation](jacobi_sign.md) holds locally
near every admissible affine resonance of every order.

This concerns the negative cosmological constant classification
with ordered axes, free slope ratio and \(K>0\). The connectivity
question concerns the entire signed locus **as \(K\) varies**.
Repeated hits can belong to a single connected component.
The first order where detachment is still possible is four.

## An all-order test using Kerr at the same slopes

The [comparison theorem](structural_slope.md) uses
\(F=\tfrac23\log(K/K_{\rm aff}^{\sqrt2})\) with ordered axes.
Every detached component has a local maximum of \(F\). At each
fixed order the [boundary exclusions](structural_slope.md#5-excluding-the-boundary-at-every-order)
confine all local maxima to a compact part of the non-affine
interior and give finitely many maximum values. The argument
uses no large-order cutoff. The compact part can depend on the
order and its size is unknown.

**The two-direction curvature test can pass strictly.** An
[interval proof at order four](hessian_census.md) gives a regular
interior stationary point of \(F\) at \(K\simeq4.71485\cdot10^{-5}\)
with negative definite Hessian in \((\ell,h)\). A [separate order
check](hessian_nodal.md) proves the negative left sign and counts
four interior zeros. The component of this example is undetermined.
The [symmetric examples](hessian_symmetry.md) at orders 1, 3, 5, 7,
9 and 11 are certified saddles.

The [large-order proof](hessian_vertex.md) constructs strict local
maxima **on the Kerr-connected component** at every sufficiently
large order, for each fixed multiplier \(1<\gamma<2\). It identifies
the two leading terms of \(K_{\rm aff}\) when the small slope and
\(K\) go to zero together. Thus even a strict maximum cannot
distinguish a detached component.

The [modified comparison](hessian_tilt.md) subtracts
\(\tfrac23\log(h(1-h))\) from \(F\). It retains the necessary
maximum on each detached component and removes the maxima just
constructed. [New results on the modified comparison](#the-modified-comparison)
leave the global exclusion open.

Replay the two interval proofs with python-flint 0.6.0 and the
symbolic checks with SymPy, with Python assertions enabled. The
order-four verifier includes the independent nodal check.

~~~sh
python3 -B research/detached/general/hessian_census.cert.py
python3 -B research/detached/general/hessian_symmetry.py
python3 -B research/detached/general/hessian_vertex.py
python3 -B research/detached/general/hessian_tilt.py
~~~

## The modified comparison

For \(F_1=\frac23\log(K/(K_{\rm aff}^{\sqrt2}h(1-h)))\) the
following exclusions concern maxima on the **full matching surface**.

* [Explicit upper band](tilt_direct.md). Write \(l=n+3\),
  \(b=10/(3l(l+1)-8)\), and \(K_n\) for the homogeneous resonance.
  At **every order**, \(K\ge K_n\exp(-10^{-5}b^2)\) has no
  non-affine local maximum. There is one stationary point, a
  symmetric saddle, for odd \(n\ge15\), and none otherwise.
* [Uniform upper limit](tilt_top.md). There is a single upper
  neighborhood of \(32/729\) free of maxima across all orders.
  Together with [compact interior bands](hessian_tilt.md#3-a-compact-angular-band),
  this forces \(K\to0\) along any sequence of maxima with \(n\to\infty\).
* [Small-\(K\) reduction](tilt_zero.md). Such a sequence can
  approach only finitely many critical points of three one-variable
  slope offsets. The [continuous interval proof](tilt_offset.md)
  certifies 4,602 intervals and proves a family of asymmetric
  saddles at all sufficiently large orders. It uses
  [the first volume cut](tilt_cap.md) and [terminal estimates](tilt_tail.md).
* [Finite profiles](tilt_search.md). Four asymmetric saddles
  are certified at orders 2 through 5. At order 2 both pure
  coordinate second derivatives are negative and the mixed
  derivative makes the determinant negative.
* [Completed offset signs](ends.md). The B minimum is unique on
  the entire row and both C curves have strictly signed derivatives.
  Near \(t=1\) the [singular estimate](ends_double.md) gives
  \((t-1)B_\pm'(t)>1/10\) through distance \(2^{-20}\).
  This proves exclusion of maxima in a common small-\(K\) interval
  at every order and at **all** angular levels for sufficiently
  high orders. The [count argument](ends.md#3-consequences-for-counts-at-prescribed-slope-ratio)
  gives one C–C profile per sign and ratio at high order.

### Order four

**Every possible interior maximum of \(F_1\) at order four has a
representative in a [verified cover of 87,645 closed boxes](four_exhaust.md#additional-test-for-order-four-maxima).**
The [box list](four_candidates.txt.gz) is in initial data for
one end. It includes singular matches and both signs. The argument
does not assume the match belongs to a previously observed family.
The outstanding step is to prove that the matches in those boxes
either belong to the verified graphs or cannot be maxima.

* **Upper strip.** [Complete capture](four_capture.md) holds for
  \(K\ge K_4(1-1/16384)\), where \(K_4=45375/1048576\). No
  non-affine stationary point occurs there. On each level strictly
  below the peak in the strip there is one maximum and one minimum
  of \(F_1\) per sign on the slice. Their derivatives with respect
  to \(\log K\) are below \(-11\) and above \(2/5\), respectively.
* **Both ends.** The [two-end restrictions](four_localize.md)
  hold at every order. At the [flux-selected end](four_exhaust.md)
  of every order \(n\ge4\), \(2K<g<32K\). For \(0<K\le1/128\)
  this improves to \(8K/3<g<32K/3\), with \(p>1/20,\ D>11/128\).
  In particular only \(g\) can vanish at that end as \(K\to0\).
* **Lengths.** With slopes \(a+h=1\), the [spectral phase test](four_length.md)
  gives \(\ell>3/2+(a-h)^2/4\) in the volume coordinate at every
  \(n\ge4\). For order four, 86,808 of the remaining boxes have
  \(K>3/4096\) on any selected match and therefore
  [proper length below 290](four_length.md#6-explicit-time-bounds-for-the-order-four-search).
  The other 837 reach the face \(g=0\). All these counts concern
  necessary conditions, with no assertion of existence in a box.
* **Stationarity.** The [response and flux tests](four_length.md#1-a-consequence-for-possible-maxima)
  constrain a first variation at every smooth stationary point
  and at [singular maxima with indefinite angle Hessian](four_localize.md#2-a-supporting-field-at-singular-points).
  For singularities with semidefinite angle Hessian the earlier
  [supporting plane test](four_analytic.md) still applies.

The [two verified graphs](four_patch.md) at smaller \(K\) exclude
full local maxima on specific families of **both signs**. On
the negative graph, one stationary point is present. It is the
known asymmetric saddle. Each graph also contains a verified
merger of a maximum and a minimum on fixed-\(K\) slices, one
near \(K=0.00076568\) and one near \(0.00609873\). Both graphs
reach the small-\(K\) Kerr-attached locus. The proof gives local
uniqueness of these graphs and permits other matches at the
same \((G_L,K)\).

The [limiting slice derivative](four_search.md#2-three-possible-limiting-derivatives-at-each-fixed-order)
has modulus greater than \(1/8\) at sufficiently small \(K\) for
each fixed order \(n\ge2\) on the regular locus with \(dK\ne0\).
The cutoff is existential. The order-four and order-five numerical
searches in that note do not establish completeness.

The compact interior at the remaining finite orders still requires
a separate argument, including singular matches. The high-order
cutoff for the modified comparison is existential.
These are written and computer-assisted results outside Lean.
Replay from the problem directory with SymPy, python-flint 0.6.0
and a C++20 compiler. The ends driver includes the central offset
calculation.

~~~sh
python3 -B research/detached/general/tilt_direct.py
python3 -B research/detached/general/tilt_zero.py
python3 -B research/detached/general/tilt_tail.py
python3 -B research/detached/general/ends.py --jobs 8
python3 -B research/detached/general/tilt_search.cert.py
python3 -B research/detached/general/four_patch.py --jobs 12 --link
python3 -B research/detached/general/four_band.py
python3 -B research/detached/general/four_search_peak.py
python3 -B research/detached/general/four_analytic.py
python3 -B research/detached/general/four_capture.py
python3 -B research/detached/general/four_capture_slice.py
python3 -B research/detached/general/four_localize.py
python3 -B research/detached/general/four_length.py --jobs 16
python3 -B research/detached/general/four_exhaust.py --jobs 16 --lower
python3 -B research/detached/general/four_exhaust.py --jobs 16 --order-four
~~~

### Earlier tests

* [Two-axis test](structural_degree.md) gives an integral with a strictly
  positive weight that must vanish and a mixed derivative inequality.
* [Jacobi formula](structural_jacobi.md) computes the Hessian of
  the return from first variations and gives a cubic sign at
  maxima. Four numerical stationary points fail the combined test.
* [Scalar spectral criterion](structural_sturm.md) removes interior
  poles and gives a finite Legendre matrix test for each noncritical
  profile. [The degree must grow](structural_sturm.md#8-a-structural-limitation-on-any-fixed-truncation)
  on some families of increasing order.

The original finite-profile examples below use floating-point
checks. To replay the algebra and diagnostics with
SymPy, NumPy and SciPy, run from the problem directory.

~~~sh
python3 -B research/detached/general/structural_slope.py
python3 -B research/detached/general/structural_degree.py
python3 -B research/detached/general/structural_jacobi.py
python3 -B research/detached/general/structural_sturm.py
python3 -B research/detached/general/structural_sturm_probe.py
~~~

## The single derivative at fixed initial curvature

Choose the left end by \(g_L|W_L|\ge g_R|W_R|\) in unit inward
coordinates. Vary only \(G'_L\), keeping \(G_L,G''_L\) fixed.
The [connectivity criterion](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity)
asks for a nonzero return derivative on every selected non-affine
match, including both choices at a tie. The predicted sign is
\(W_R\mathcal D<0\). The [limiting sign proof](scale_upper.md)
gives this sign uniformly for every sufficiently large order.
The numerical cutoff and the all-order version remain **open**.

* [Uniform localization](curvature_zero.md) confines every possible
  failure to \(\lvert\log(k_R/k_L)-(n+1)\pi\gamma/\omega\rvert\le C\).
  This uses a signed log ratio. The constant is independent of
  \(n,K\), with no numerical bound yet. All sufficiently high-order
  score ties therefore pass in both orientations.
* [High-order equivalence](curvature_extremes.md#4-a-single-limiting-inequality-for-uniform-high-order-positivity)
  reduces eventual nonvanishing **uniformly over all positive levels**
  to a weak inequality on stable half-lines. It is enough that
  \((\partial_p+2(1-g)\partial_D)\Phi\ge0\) on the stable surface.
  A negative value there would force selected zeros at every
  sufficiently high order at the same level. A zero of the finite
  derivative by itself would not prove detachment.
* The zero-level argument covers
  [the entire \(g=0\) face](curvature_zero.md#4-the-entire-stable-face-with-vanishing-initial-warp),
  [the middle of both \(g>0\) faces](curvature_transverse.md#3-coverage)
  and [positive levels near their four ends](slope_faces.md).
  These estimates and [the double-end limit](slope_double.md#2-uniformity-as-the-initial-curvature-vanishes)
  give a full small-\(K\) interval for the half-line test. There is
  no numerical order cutoff from this result.
* [Finite-profile comparison](curvature_comparison.md) gives two
  cap estimates and a sufficient three-equation test on the middle
  interval. The integrand itself can be strictly negative on a
  subinterval even at a selected order-four solution with positive
  total integral.
* [Five exact score ties](curvature_search.md) pass at
  \(K=3/125\) and orders \(0,2,4,6,8\). An independent numerical
  search retained 3,744 selected presentations without a reversal.
  It left 3,825 indicated crossings unpolished or rejected.
  The scan cannot establish a uniform sign.

These are written and computer-assisted proofs outside Lean.
The high-order result leaves finitely many orders to check, with
no explicit upper bound on those orders.

## Effective order bounds

The [extended interval proof](accelerate_band.md) gives the full
ordered diagram at \(21/512\le K<32/729\) for
\(n\ge10^{5\cdot10^{15}}\). The [previous upper argument](effective_band.md)
supplies the count at the top. The wider interval follows by
continuation using the new angular calculation.

At \(n\ge43\cdot10^{18}\) the projection is regular throughout
\(0<K\le7/16384\), with no component count established on that
interval. For the all-angle threshold the remaining regularity
search has
\[
  7/16384<K<21/512,\quad 1/512<g<1/2,\quad
  \min(P,D)>1/512,\quad P+D>7/16 .
\]
The [single-chart search](accelerate_band.md#4-a-single-chart-for-the-remaining-search)
uses the [pressure estimate and mask](accelerate_guards.md),
[small-jet exclusions](accelerate_faces.md) and
[adaptive sum charts](accelerate_adaptive.md).
It preserves the [termination proof](effective_search.md).
The full numerical cutoff is unknown.

## The limiting half-line inequality

**Strictly positive on the entire angular range.** Write
\(g=G(0),\ S=-G_{xx}(0),\ P=G_x(0)+2g(1-g),\ D=K/(2gP)\),
\(K=8m^3(1-m)^2(1-2m)\), \(\gamma^2=3m-1,\ 1/3<m<1/2\),
\(t=g^2P/(2m^3(1-m))\).
The [full angle proof](scale_upper.md) gives \(X\Phi>0\)
with \(X=\partial_P+2(1-g)\partial_D\) for every regular stable
half-line at \(0<K<32/729\). Stability here means convergence
of the spatial ODE to \(E_+\).

The [two-point theorem](halfline_order.md) makes even the weak
sign equivalent to uniqueness with \(g,S\) prescribed and \(K\)
free. Strict positivity also rules out all multiple zeros.
For \(S\ne0\) the [signed table](slope_degree.md) therefore gives
the actual count, zero or one. At \(S=0\) the only solution is
constant and requires \(1/3<g<1/2\). The stable graph on each
nonconstant sign depends analytically on the prescribed pair.
The [region of solvable pairs](slope_degree.md#4-the-region-of-prescribed-data)
is contractible and is an open rectangle in suitable coordinates
on each sign of \(S\) separately.
The [small-warp](slope_faces.md#3-exact-existence-for-small-prescribed-warp)
and [small-curvature](slope_double.md) results also give the full
existence intervals and limiting angular profiles there.

The first row gives the global result. The others are earlier regional tests. These
are written or computer-assisted results outside Lean. The low
angular cutoff here concerns the limiting half-lines. The numerical
order threshold for finite matches is a separate problem.

| Angular condition | Initial data | Proof |
|---|---|---|
| All \(K\) | All regular stable shots | [Four-direction cover](scale_upper.md) |
| All \(K\) | \(g\ge1/3,\ S>0\) | [Six upper tiles and algebra](slope_upper.md) |
| All \(K\) | \(g\ge2/5,\ S\ge-g(1-g)\) and seven other regions | [Rational bounds](slope_upper.md#3-extending-the-result-across-the-sign-change) |
| All \(K\) | \(\lvert S\rvert\le 2\cdot10^{-6}\gamma^4\), or \(\lvert S\rvert\le7.83\cdot10^{-11}\) | [Quadratic curvature transfer](interior_curvature.md) |
| All \(K\) | \(g\ge10921/32768\) | [Upper warp and angular calculation](below_warp.md) |
| \(K\le5/128\) | \(g\ge1/4\) | [Upper warp table](below_warp.md) |
| All \(K\) | \(P\le\max(1/4,g+1/32),\ D\ge1/2\) or \(S\le-7/32\) | [Lower pressure and initial warp gap](band_lower.md) |
| All \(K\) | \(P\ge1/2,\ D\le35/256\) or \(S+g\ge1/2\) | [Upper pressure](band_pressure.md) |
| All \(K\) | \(g+P+D\le3/4+g^2/4\) | [Jet sum](band_axis.md) |
| All \(K\) | \(g\le1/16\) | [Four first variations](finite_angle.md) |
| All \(K\) | Four strips and 36 smaller rectangles in \(g,P\) | [Finite transport](finite_transport.md) |
| All \(K\) | \(b/g\notin(1/2,2)\) or \(S\notin(-13/64,17/64)\) | [Prescribed ratios](band_ratio.md) |
| \(0<K\le7/512\) | All stable shots | [Angular bound](finite_angle.md) |
| All \(K\) | \(P+D\le1/4\) | [Small sum](contact_interval.md#5-extension-to-the-middle-of-the-warp-range) |
| All \(K\) | \(-\log t\le\gamma^2/10000\) | [Analytic comparison](halfline_comparison.md) |
| \(0<\gamma\le81/1024\) | All stable shots | [Extended upper strip](contact_upper.md) |
| \(0<K\le2934855/67108864\) | \(t\ge13/16\) | [Regular-axis grid](halfline_interval.md#3-regular-axis-interval-coverage) |
| \(0<K\le675/16384\) | \(t\ge7/16\) | [Same grid, including additional bands](halfline_interval.md#3-regular-axis-interval-coverage) |
| All \(K\) | \(g^2P\ge7/128\) | [Consequence of the two rectangles](halfline_order.md#5-a-region-of-existence-and-uniqueness) |
| All \(K\) | \(\min(g+P,g+D)\le1/128\) | [Three extended vertex regions](contact_interval.md) |

![Regular-axis tiles and the full upper strip for the positive half-line derivative](halfline_coverage.png)

The [plot](halfline_coverage.py) shows the regular grid and expanded upper strip in
\((K,t)\), with \(A=2m^3(1-m)\). Its gray area includes parameters
that may admit no stable shot. The percentages measure only the
length of the angular interval conditional on the indicated \(t\).

The [contact localization](slope_contact.md#7-inside-the-polynomial-band)
confines every hypothetical nonpositive crossing to a polynomial band.
[Four variations](finite_angle.md) exclude the required angle at low
warp, [the middle calculation](scale_angle.md) reaches \(9/32\),
and the [varying-width incoming cone](scale_reduce.md) enables
[continuous coverage of the last two tiles in warp](scale_upper.md).
In particular no simultaneous first and second derivative zero exists.

For direct control of the second fundamental form, the
[early stable graph](finite_tail.md) and [finite transport](finite_transport.md)
give bounds on four strips and 36 smaller rectangles. The larger
[negative](scale_blocks.md) and [positive](scale_shear.md) blocks
give bounds of 118.700 and 109.837 for every unit tangent on their
respective graphs. A numerical curvature bound over the entire
surrounding rectangle has not been proved.

A separate [scalar comparison and numerical search](halfline_search.md)
found \(X\Phi>0\) numerically in 20,635 retained cases at 82 angular
levels. It left 357 attempts inconclusive.

## Adaptive endpoint tests

There are three ways to choose a presentation. All use the left
axis for initial data and the right axis for the integral variation.
They have different requirements at a tie.

| Choice | What has been proved |
|---|---|
| Larger slope on the right | The [upper angular strip](adaptive_limits.md) has the desired sign at every order. Its width is unknown. At [every odd global maximum](adaptive_probe.md#equal-slopes-at-every-odd-global-maximum) the response ratio is exactly \(1/2\). For connectivity one must also handle [equal slopes](equal_switch.md#3-what-is-needed-if-one-selects-by-slope-alone). |
| Larger \(g_i\lvert W_i\rvert\) on the left | [One nonzero derivative](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity) suffices for connectivity, varying only \(G'_L\) at fixed \(G_L,G''_L\) in unit inward coordinates. This test applies at a maximum even if the component reaches arbitrarily small \(K\). |
| Larger \(\lvert c_i\rvert\) on the left | The [modified two moments](moment_obstruction.md) exclude a supporting maximum on every fixed compact interior angular band at sufficiently high orders. The [selected coordinate](selected_shape.md) has exactly two peaks and one interior minimum on each signed arc there. |

The [original moments](support.md) vanish simultaneously at many
strict local maxima on the attached family. Their nonvanishing
cannot serve as a universal proof. The modified tests avoid that
particular obstruction. Neither has been proved over every order
and angular level.

The [order-eight reversal](adaptive_probe.md#certified-values-at-the-order-eight-reversal)
passes the larger-slope and third-derivative tests. The
[two order-four certificates](equal_switch.md#4-an-interval-test-at-a-switch-of-order-four)
separate the slope and modified-moment switches. In the
[broader scan](adaptive_probe.md#numerical-test-away-from-the-upper-region),
898 of 1,416 attempts passed the numerical checks, with no
failures of either of the first two rules among those retained.
The remaining 518 attempts were inconclusive. The search can miss
additional intersections.

## The sign test

Choose either axis as the start of a shot and give it unit inward
slope. At a regular non-affine solution take the derivative under
\[
       (G_0,P_0,K)\longmapsto(e^t G_0,e^{-2t}P_0,K).
\]
Keep the initial position fixed and continue to the moving opposite
zero of \(Q\). In taking the derivative allow that end to become
singular. Set
\[
       I_L=\int P/G\,dx,\qquad I_J=\int K/(GP^2)\,dx,\qquad
       W_0=(G_{xxx}/G)(0)
\]
in the inward volume coordinate. The subscripts on these integrals
name the densities. A dot denotes the derivative at \(t=0\).

The proposed inequality, originally for both orientations, was
\[
                     \boxed{\,W_0\,\dot I_L<0\,}.                 \tag{1}
\]
The stronger numerical pattern \(0<\dot I_J/\dot I_L<1\) also
fails. [Simple poles of the ratio](limit_sign.md#3-folds-poles-and-multiple-hits-for-the-proposed-rays)
occur at high orders.

**One explicit reversal.** Take the left jets \(g=0.002,\ D/p=1.94672598\).
On this ray the two open sides of the order-eight equation
alternate low, high, low, high at the four exact \(p\)'s
0.253852370, 0.253852375, 0.253852420 and 0.253852650.
The [interval proof](reversal.md) isolates a downward crossing
in the middle gap at \(K\approx0.00050179611761146\). Starting
the integral variation at the right axis with unit inward slope gives
\(-.569<W_R<-.568\) and \(-466300<\dot I_L<-466000\).
This disproves even a non-strict universal
inequality and excludes a globally positive representation for
the signed response. Order eight is a witness. The least order
of failure is unknown.

## The integral representation

Work on the volume interval \([-1,1]\), \(k_R=-Q_x(1)\), and
distinguish \(W=G_{xxx}/G\) in this coordinate from the unit
inward value \(W_R=-k_R^3W(1)\). Take the response from the
right at unit slope. Set \(ds=dx/\sqrt Q,\ Z=Q^{7/4}W\) and
\[
 V=\frac{35}{2}G-\frac52-\frac{35}{16}\frac{Q_x^2}{Q}.
\]
For the variation \(\delta=p\partial_p+D\partial_D\) from
the **left**, holding \(g\) and proper time fixed, every regular
non-affine match obeys
\[
  \boxed{\displaystyle -\frac{\dot I_L}{W_R}
          =\frac{\int Z^2\,\delta V\,ds}{k_R^7 W(1)^2}.}
\]
The [Wronskian proof](jacobi_sign.md#1-an-exact-formula-before-taking-limits)
keeps the singular boundary contribution at the far end. This
is a signed integral in general.

* [Near every affine bifurcation](jacobi_sign.md#5-positive-integrands-on-the-non-affine-neighborhoods),
  subtracting a tangent to the matched sheet preserves the integral
  and makes the adjusted potential variation strictly positive
  throughout the open interval. This works separately for both
  jet derivatives, proving the ratio bounds too.
* [Near the homogeneous seeds](pencil_sign.md), the unadjusted
  variations at fixed proper distance from the initial end already
  have positive weights. The proof gives pointwise estimates in
  terms of Legendre polynomials.
* [At high orders on compact angular bands](limit_sign.md#5-a-positive-sign-after-selecting-the-larger-slope-axis),
  starting the response at the larger-slope axis restores (1)
  away from the extremes of the slope range. There is a
  [remaining derivative test](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative)
  near those extremes. No global selected-axis assertion is proved.

The [homogeneous calculation for arbitrary order](seed.md)
evaluates the limit of \(-\dot I_L/W_0\) at the seed. This limit
grows as \(729(n+3)^5/62500\) at high orders. The size of each
neighborhood is unspecified. There is also a [parity rule](seed.md#1-a-normal-to-the-sheet)
for the angular gradient there.

## What the sign would imply at a particular order

**Theorem.** At any fixed order the following are equivalent.

1. \(\dot I_L\ne0\) at every ordered non-affine solution of that order.
2. Equation (1) holds at all of them.
3. In initial data \(g=G(0),\ p=P(0),\ D=K/(2gp)\), **every**
   \(0<g,q<1\) gives exactly one completed solution on the ray
   \[
               p=(1-q)w,\qquad D=qw,\qquad w>0 .
   \]
   At each non-affine solution the divided shooting equation is
   transverse in \(w\).

The resulting completed surface, with the affine resonances included,
is a continuous graph over the open square, analytic away from those
resonances. Both signed non-affine loci are path connected and
approach Kerr. No hypothesis on radial transversality **at** a
resonance is required. The values of \(K=2gq(1-q)w^2\) for fixed
\(g,q\) strictly increase from order to order when the rule holds
at those orders, by [nesting](../../../AXIS_PARITY.md#1-three-cuts-with-g-held-fixed).

Connectivity alone can hold even when radial transversality fails.
[Two vanishing moments](support.md) give a weaker requirement for
detachment, allowing folds. The [upper-fold test](experiment.md)
provides another way to allow radial tangencies. The [rank criterion](variation.md)
addresses critical points of \(K\), which require separate analysis.

### Proof of the equivalence

Use the left end for the ray, and **the right end** for (1).
Thus \(W_0=W_R\) in that test. At a match let \(\tau_R\) be
the right exponent angle of the shot from the left. By the
[opposite-end formula](variation.md#all-three-derivatives-from-one-opposite-end-field),
\[
  2\sqrt3\,k_R\,w\partial_w\tau_R
    =2\sqrt3\,k_R(p\partial_p+D\partial_D)\tau_R
    =(\dot I_L-\dot I_J)+\dot I_J=\dot I_L .                  \tag{2}
\]
Use a common volume scale on both sides, for example \(k_R=1\).
The angle of the cap is independent of the scale. This derivative
is nonzero exactly when the [divided shot](../../../UNIFORM_SHOT.md)
is transverse at a non-affine return. In particular 3 implies 1.

Suppose 1 holds. There is no detached component, since at a maximum
of \(g\) on one both \(p,D\) partials would vanish. Existence of
this maximum, even for a component approaching \(K=0\), follows
from the [boundary argument](support.md#a-supporting-plane-in-the-initial-jets).
Each sign is therefore connected. Indeed a path from any non-affine
point to first contact with the resonance curve approaches its local
sheet on that sign. The [local bifurcation charts](../../../ADS_RAYS.md#1-local-and-global-control-of-the-sets)
on the connected resonance curve join all those same-sign sides.
It follows that \(W_R\dot I_L\) has a constant strict sign on
each signed locus. The [seed calculation](seed.md) fixes that
sign at both sides of the homogeneous resonance. This proves 2.

To prove 3, use the [two open sides](../../../NODAL_DOMAINS.md#2-two-open-sets-for-each-order)
of the completed equation. A simple crossing goes from low to high
with increasing \(w\) exactly when \(W_R\dot I_L<0\). To check
this, fix a cut near the right end after all \(n\) interior zeros.
In the left-to-right coordinate the reference \(W\) there has sign
\(-\operatorname{sgn} W_R\). On nearby singular returns the sign
at the far end is \(-\operatorname{sgn}\tau_R\) by the cap exponent
formula. There is at most one further zero. Hence the high side
has \(\tau_R W_R<0\). Now apply (2).

Under 2 every ray without an affine mark has exactly one hit.
Existence follows from [axis parity](../../../AXIS_PARITY.md).
Consecutive hits cannot both cross from
low to high since the two sides partition the complement. Rays
through a mark have at most one affine candidate because
\(3W_L/10=2(1-g)((1-q)w-g)-qw\). If there were also a non-affine hit
on such a ray, it would persist on a neighborhood of the base
point by transversality. Arbitrarily near the affine mark are
non-affine solutions on the local bifurcating sheet. Their
projections contain open sets by transversality there, and some
project off the analytic resonance curve, whose image has empty
interior. This would give two distinct hits away from the curve,
a contradiction. This proves 3. The projection is proper over
compact subsets of the square by [axis control](../../../AXIS_PARITY.md#1-three-cuts-with-g-held-fixed)
since \(p,D\) cannot vanish together at an interior limiting \(g\).
Its continuous inverse gives the claimed graph. The argument from
1 gives signed path connectivity.

## What the stronger ratio inequality would give

At a transverse non-affine hit put \(y=\log(q/(1-q))\). At fixed
\(g\) differentiate \(\log K\) along the fitted graph. By (2),
\[
 v=\partial_y\log K=
 \frac{p\,\partial_p\tau_R-D\,\partial_D\tau_R}
      {p\,\partial_p\tau_R+D\,\partial_D\tau_R}
 =1-2\frac{\dot I_J}{\dot I_L}.
\]
Hence the stronger pattern \(|v|<1\) says precisely that
\(\partial_q p<0\) and \(\partial_q D>0\) at fixed \(g\).
Indeed \(\partial_y\log p=(v-1)/2,\ \partial_y\log D=(v+1)/2\).
This is stronger than
radial transversality. The [large-warp theorem](../../../AXIS_PARITY.md#6-an-entire-fixed-warp-diagram-near-g1)
already gives these monotonicities for \(g\) near 1 at each fixed order.

If both conjectured inequalities hold on all the non-affine
solutions of one order, then at fixed \(g\) each of \(p,D\)
individually determines **at most one** completed solution of that
order. Indeed the derivative signs imply strict monotonicity on
the whole \(q\)-interval by continuity across affine marks. For
fixed \(g\) these marks are isolated in the interior. The left
warp on the connected analytic resonance curve is nonconstant,
since its tilt derivative at the homogeneous seed is \(-b\ne0\)
in the [affine coordinates](../../../BIFURCATION.md). Properness
then gives only finitely many marks on each compact \(q\)-interval.

In fact the [fixed-axis parity table](../../../AXIS_PARITY.md#1-three-cuts-with-g-held-fixed)
would then give the **exact** two counts
\[
 \# S_n(g,p)=\mathbf1_{g<A_n(p/g)},\qquad
 \# S_n(g,D)=\mathbf1_{g<B_n(D/g)}.
\]
Here \(A_n,B_n\) are the two zero-angular boundary graphs in that
table. The two projections from the square are continuous injections,
so their images are open by invariance of domain. At each hit all
nearby cuts therefore have exactly one hit. This excludes the
even-parity region and its boundary, while odd parity forces a hit.
This is compatible with the four intersections in the ordinary
plane at fixed \(K\), where \(D=K/(2gp)\) varies.

## Why the original samples missed the reversal

The [two-cut numerical experiment](experiment.md#5-numerical-test-beyond-the-solved-orders)
found positive radial derivative and \(|v|<1\) at all 13,875
sampled roots, at orders 0–12, 14 and 16. The minimum observed
\(1-|v|\) was 0.062116088 on that mesh. Each run seeks **one**
crossing per ray. It can miss a pair of additional crossings or an
isolated tangency. In particular a first simple crossing is
automatically upward. The certified example has three hits in
a \(p\)-interval only \(2.8\cdot10^{-7}\) wide, at a base point
off this mesh.

The [fixed-\(K\) check](census_response.py) avoids selecting roots
by radial bisection. It differentiates all 33,912 previously stored
[census solutions](../../census.md) at orders 0–5, retaining both
words of the stored coefficient. Both jet partials of the divided
phase were positive throughout, with minimum \(1-|v|>0.001103\)
and maximum absolute phase residual below \(8.8\cdot10^{-10}\).
The root selection is different here. The underlying integration
code is shared, and the census can miss additional families.

A separate stress test approaching the faces of the square tried
2,720 rays at orders 0–16. Of these 2,615 passed the same residual
checks as the main mesh. All accepted roots had both signs as
predicted, with the minimum \(1-|v|\) down to \(1.41\cdot10^{-6}\).
Of the remaining 105 trials, 25 failed to return a valid root
and 80 missed a residual tolerance. They are inconclusive. In
particular, the ratio should not be assumed to stay uniformly
away from 0 and 1 on the whole square.

## Unconditional results and checks

* [Mode rigidity](projective.md) proves that the shape of either
  normalized oscillation mode determines the whole profile, and
  gives a potential comparison at equal order.
* [Uniform phase](phase.md) gives a bounded error in the phase
  accumulated on the long central interval, independent of order
  and \(K\), with explicit though large constants. It also improves
  the order bounds for the interior approximation. These are not
  an effective connectivity cutoff.
* [Failure of convexity](experiment.md#3-a-straight-line-has-at-least-four-matches-at-every-order)
  shows that at each order a single straight line in the usual
  \((g,p)\) plane can have four hits on the attached sign at the
  same small \(K\). The ray conjecture uses different coordinates
  and varies \(K\).
* [Support test](support.md) and [Jacobi reduction](variation.md)
  derive necessary cancellations on any additional component.
  The [modified test](moment_obstruction.md) treats the known
  cancellations on the attached component.
  [The fold and ridge conditions](experiment.md) remain conditional
  tests at individual orders.

Run from the project root, with Python assertions enabled, SymPy,
python-flint, NumPy, SciPy, Clang C++17 and the existing census.

~~~sh
python3 -B research/detached/general/reversal.py
python3 -B research/detached/general/adaptive_probe.py
python3 -B research/detached/general/adaptive_probe.py --scan
python3 -B research/detached/general/adaptive_limits.py
python3 -B research/detached/general/equal_switch.py
python3 -B research/detached/general/moment_obstruction.py --probe
python3 -B research/detached/general/limit_sign.py
python3 -B research/detached/general/jacobi_sign.py
python3 -B research/detached/general/pencil_sign.py --numerical
python3 -B research/detached/general/seed.py
python3 -B research/detached/general/seed_numerical.py
python3 -B research/detached/general/projective.py
python3 -B research/detached/general/phase.py
python3 -B research/detached/general/variation.py
python3 -B research/detached/general/variation_numerical.py
python3 -B research/detached/general/support_numerical.py
python3 -B research/detached/general/experiment_cert.py
python3 -B research/detached/general/experiment.py --jobs 8
python3 -B research/detached/general/census_response.py
python3 -B research/detached/general/experiment.py --edges --jobs 8
~~~

The differential identities have symbolic checks. The phase constants
have rational checks. The order-eight reversal uses Arb and Acb
enclosures, including a derivative bound. Both order-four switches
use Arb enclosures of the two half-profiles. The analytic arguments
and interval certificates here are outside Lean.
