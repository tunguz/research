# Asymmetric saddle points for the logarithmically corrected comparison

For the [modified comparison](hessian_tilt.md) on ordered non-affine
negative-Λ profiles put
\[
 F_1=\tfrac23(\log K-\sqrt2\log K_{\rm aff}-\log(h(1-h))).
\]
Use the inward slopes \((1-h,h)\) and volume length \(\ell\). The
[interval checker](tilt_search.cert.py) proves the following.

**Theorem.** There is a regular asymmetric interior stationary point of
\(F_1\) of negative left sign at each of orders 2, 3, 4 and 5. Each is
a saddle with a nonsingular slope chart. At order two both individual
coordinate curvatures are strictly negative. Thus even testing the two
diagonal inequalities together can miss the obstruction to a maximum.

The table gives rounded coordinates and certified signs of the Hessian
\(S=D^2_{(\ell,h)}F_1\).

| Order | \(K\) | \(h\) | \(S_{11}\) | \(S_{22}\) | \(\det S\) |
|---:|---:|---:|:---:|:---:|:---:|
| 2 | 0.000191558158519 | 0.963919432575 | − | − | − |
| 3 | 0.000527828274846 | 0.987066510877 | − | + | − |
| 4 | 0.000252780356360 | 0.997782495963 | + | + | − |
| 5 | 0.000062196940879 | 0.999558078514 | + | + | − |

Reflection gives another saddle at each order. These statements concern
individual points. They do not classify all critical points, identify the
components of the examples or establish global connectivity.
At order four the [separate graph proof](four_patch.md) now
identifies this saddle on a Kerr-attached component.

## Why the mixed derivative matters

For the order-two point the rigorous enclosures imply
\[
 -1852<S_{11}<-1851,\quad -967<S_{22}<-966,\quad
 1610<S_{12}<1611,\qquad \det S<-805428 .
\]
The restrictions to the constant-length and constant-ratio curves
both have strict maxima. On the line with tangent \((1,1)\) the
second derivative is greater than 400, giving a strict minimum there.
This also rules out the assertion that every asymmetric stationary
point must have positive tilt curvature.

One direction gives positive curvature in all four cases and the
[six symmetric examples](hessian_symmetry.md#3-effect-of-the-logarithmic-slope-term).
It is the tangent
\[
         (d\ell,dh)=(2h-1,1),\qquad d(\ell+h(1-h))=0.
\]
Indeed \(0.927<2h-1<0.929\) at order two and
\(-1852(0.929)^2+3220(0.927)-967>400\).
At order three use \(S_{11}>-2746,S_{12}>0,S_{22}>34476\).
At orders four and five all entries are positive. At equal slopes
this is the pure tilt test, with second derivative greater than
\(16/3\) on the six symmetric examples. Reflection preserves the
line. A proof of this directional inequality at general stationary
points is open. In particular a fold can preclude use of this chart.

## Certificate

Run from the PC-3461 directory with python-flint 0.6.0 and assertions
enabled. An order argument selects an individual case.

~~~sh
python3 -B research/detached/general/tilt_search.cert.py
~~~

The [centers](tilt_search.txt) each give an order followed by the six
shooting variables and four multipliers of the [two-ended matching
calculation](hessian_census.md#1-a-two-ended-constraint-system).
The checker loads the unmodified [integrator](hessian_census.cert.py),
whose matching equations, chart tests, Taylor majorants, degree 116
and 352-bit precision carry over. It replaces the objective jet by
\(F_1\) using the full second-order product and logarithm rules on
the returned slope jet. Both logarithmic arguments are positive on
the box. In particular the multipliers are recomputed for this
objective. The resulting jet enters the [constrained Hessian
calculation](hessian_census.md#2-certified-stationarity-and-the-hessian).

Use dyadic centers at the midpoints of the decimal enclosures and
radius \(2^{-145}\) in the maximum norm. The checker proves a Newton
correction less than one tenth of this radius and a contraction norm
less than one tenth on the box, hence an exact stationary point.
Across the four runs the largest upper bounds were
\(7.21\cdot 10^{-51}\) and \(2.68\cdot10^{-16}\), respectively.
The dependent four-column matching block and the slope differential
are invertible on each box. Congruence of Hessians at a stationary
point yields the displayed signs. Each saddle is isolated by the
inverse function theorem.

For the [independent nodal check](hessian_nodal.md) the same two
volume marches give \(n+1\) total zeros of \(G''\) with no zero at
the cut. The signs of \(W\) at the left and right inward axes are
\(-1\) and \((-1)^n\), respectively. Interlacing via
\((Q^3W)'=-10Q^2G''\) gives exactly \(n\) interior zeros of \(W\).
These are interval and written proofs outside Lean.

## Numerical search and limits

The [optional driver](tilt_search.py) needs NumPy, SciPy and a C++17
compiler. The default uses the four zero-based seeds 115, 2666, 558
and 580 corresponding to orders 2 through 5. To replay the survey use

~~~sh
python3 -B research/detached/general/tilt_search.py --survey
~~~

The driver evaluated the projected gradient on all 33,912
[stored rows](../../census.md) at orders 0 through 5. Using each
sample and its 21 nearest neighbors in the six shooting coordinates,
232 rows minimized the gradient norm locally in this sample, 90
maximized the objective locally and 481 had a negative definite
fitted Hessian with an estimated Newton step shorter than the leading
singular value of the displacement array. These overlapping filters
selected 754 initial guesses. They only rank candidates.

Of these guesses 38 gave a solution meeting the numerical acceptance
criteria. Clustering within \(10^{-5}\) in the six coordinates produced
seven points, the four asymmetric saddles and three near the symmetric
saddles of orders 1, 3 and 5. We found no maximum. The remaining
716 attempts gave no accepted result. This is not an exclusion for
any region. Poor conditioning, gaps in the census, nonconvergence or
the minimum amplitude filter can hide other critical points. The
rigorous certificate does not depend on the survey.
