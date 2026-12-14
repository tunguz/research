# Intermediate angular transitions at high order

Fix a compact band \(J\) inside \(0<K<K_*=32/729\). Order the two
axes and include the affine resonances in the order-\(n\) fibers.
In this note a critical value refers to the projection onto \(K\),
not to projection onto the slope ratio or onto initial data.

The [band theorem](TAIL_BANDS.md) confines the possible critical
values to exponentially small neighborhoods of finitely many levels.
We refine each such neighborhood into **finitely many signed scales**,
with a relative error that is itself exponentially small. This separates
an inner interval with no transitions and gives a fixed analytic test
for the counts between the scales. We also determine the topology
across each scale with its bounding levels marked, without assuming
that the limiting zeros are simple.

These are written arguments, conditional on the analytic estimates
in the cited notes. The scales have an implicit description. The subsequent
[all-angle argument](FULL_PROJECTION.md#3-uniformity-in-angular-constant)
excludes all additional angular critical points on any such
fixed band for sufficiently high orders. Thus an empty list
suffices in the location theorem. The argument below is independent
of that computation.

[Section 9](#9-an-explicit-interval-and-a-finite-order-exclusion)
also gives a concrete interval. It excludes every order up to
57 at or above an explicit angular level between the order-58 and
order-59 resonances. It also proves a strict gap between the
order-58 maximum and the order-59 resonance. At all sufficiently
high orders the same
interval has the full one-disk description.

## 1. Location theorem

As in the [long-interval analysis](FIXED_K_TAIL.md), write
\[
 K=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2,\qquad
 d(K)=\frac{2\pi\sqrt{3m-1}}{\sqrt{25-35m}},\qquad
 s_n(K)=\exp(-(n+1)d(K)).
\]
Use a slightly larger compact interior band so all points of \(J\)
are interior to the working band.

**Theorem.** There is a finite list of quadruples
\[
 (e,\sigma,r,D),\qquad
 e\in J,\quad \sigma\in\{-1,1\},\quad
 r\in\mathbb Q,\quad r\ge1,\quad D>0,
\]
and there are constants \(C,\eta>0\) so that every critical value
\(K\in J\) at every sufficiently large order satisfies, for some
entry in the list,
\[
 \boxed{\displaystyle
 K=e+\sigma D\,s_n(e)^{1/r}(1+\epsilon),
 \qquad |\epsilon|\le C e^{-\eta n}.}                         \tag{1}
\]
For each fixed \(e\) this rules out any transition within
\(c\,s_n(e)\) of \(e\), for some \(c>0\), including at \(e\)
itself. If the full stable matching gradient does not vanish at
the limiting shots, only \(r=1\) is needed. In that case the
coefficient \(\sigma D\) is the reciprocal of a single partial
derivative of a normalized limiting function.

Sections 4 and 5 give exact tests for the branch counts on the
complement of (1) and the surface between two regular levels
bracketing one window. Sections 6–8 determine actual transitions locally under
three checkable hypotheses on derivatives of the limiting test.

The result applies to any fixed compact intermediate band. The
[upper strip](NEAR_EXTREMAL.md) and the [small positive strip](TAIL_FACES.md)
supply the other two ranges at high orders, if one uses their
respective written and computer-assisted arguments. The asymptotic order cutoff is existential. Section 9 makes
the upper angular cutoff explicit at sufficiently high orders.

## 2. A normalized analytic test

We record the inputs carefully because control of the coefficient
multiplying the small exponential matters for (1).

Take the [positive extreme](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
of the log slope ratio, with incoming initial data
\(A=(\log G,\log P)\) at the smaller axis of unit inward slope.
The limiting offset cut is \(R(K,A)\ge w\), with \(w=-H+1/2\)
and \(H\) sufficiently large. On a finite union of boxes \(\mathcal O\),
with all functions extending to a neighborhood of the closures,
the exact test and our normalization are
\[
 \Phi(K,A)+s_n(K)c_n(K,A)=0,\qquad
 f=-\frac{\Phi}{c_\infty},\qquad
 b_n=\frac{c_n}{c_\infty},\qquad
 f(K,A)=s_n(K)b_n(K,A).                                     \tag{2}
\]
Here \(c_\infty>0\) and \(\Phi,c_\infty,R\) are real analytic.
Keep only \(K\) in the working band and \(R\ge w\). The negative
extreme is a reflected copy. Between the two extremes there are
two smooth graphs with \(K\) and log ratio as coordinates. Hence
all critical points in the band can be studied on the positive
side and reflected.

We use three regularity properties.

1. All limiting zeros of \(f\) approached by \(f>0\) in the
   retained region are interior to \(\mathcal O\). See the
   [compactness observation at the cut](TAIL_BANDS.md#2-a-fixed-analytic-cut).
   At the two crossings with \(R=w\), the differentials
   \(d_A f,d_A R\) are independent. For this last statement choose
   \(H\) large as in the [uniform cut near the double end](ADS_BAND_TOPOLOGY.md#2-relation-of-s-to-the-high-order-surface).
   The two crossings are on the regular graph tails, with nonzero
   offset derivative by [the sphere analysis, (15)](ADS_SPHERE.md#the-offset-tends-monotonically-to-minus-infinity-on-each-tail).
2. Put \(\lambda=G_{xx}(0)\) at the unit left slope. At the only
   limiting affine shot in the retained region, \(d_A f,d_A\lambda\)
   are independent and \(R>w\). The sign of the non-affine mode at
   the left axis is \(-\operatorname{sgn}\lambda\). See the
   [affine crossing argument](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber).
3. For some \(a>0\), on the boxes
   \[
                 \|b_n-1\|_{C^2}\le C e^{-a n}.               \tag{3}
   \]
   Here \(C^2\) includes \(K\). We give the upgrade from the
   \(C^1\) convergence in the band theorem below.

For (3) use the [exact coefficient formula, (4) and (8)](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
In proper time, with passage length \(T_n\), the coefficient is
\[
 c_n=e^{-\gamma(T_n-\pi(n+1)/\omega)}
       [p_0+P_s(r(T_n),\Gamma(T_n))]
       \exp\!\left(-\int_0^{T_n}\chi\,dt\right),
 \quad \gamma=\sqrt{3m-1},\quad \omega=\sqrt{25-35m}/2 .
\]
The [two half-interval comparisons](TAIL_OFFSETS.md#1-analytic-tests-with-exponential-errors)
give errors bounded by \(C e^{-\delta(T_n-t)}\) from the
incoming solution and \(C e^{-\delta t}\) from the outgoing one.
On the respective halves integrate these bounds for the analytic
function \(\chi\), whose derivative is bounded and which vanishes
at the equilibrium. Add the exponentially decaying omitted tails
on the two half-lines. The resulting integral differs from the sum
of the limiting integrals by \(O(e^{-\delta' T_n})\).
Also \(P_s(r,0)=0\) and \(\Gamma(T_n)=O(e^{-\gamma T_n/2})\).
The same cited comparison for the lifted angle gives
\(T_n-\pi(n+1)/\omega=-\psi/\omega+O(e^{-\delta' T_n})\),
with \(\psi\) the incoming phase correction. All estimates are uniform
on a slightly enlarged compact set and \(T_n\asymp n\).
This proves (3) for values.

The fixed complex neighborhoods in the
[band passage proof](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme)
bound the holomorphic extensions of \(c_n\) after rotation by
the free phase and substitution of the bounded length correction.
They imply uniform bounds through fourth derivatives on slightly
smaller real neighborhoods. Apply real difference quotients first
to the value error and then to its first derivatives, with step
the square root of the current exponential error and using the
next two bounded derivatives. This gives (3) on the original boxes,
possibly reducing \(a\). Division by \(c_\infty\) is harmless.

## 3. A finite list of powers and coefficients

The key restriction is on an analytic function independent of \(n\).
Choose a small positive rational \(\delta\) with
\(\delta\max d<a\), using the working band. At a critical point
of (2), \(d_A f=s_n d_A b_n\), because the full differential of the
matching equation is nonzero by the band theorem. Thus for large
orders we have
\[
    0<f<1,\qquad |d_A f|\le f^{1+\delta}.                     \tag{4}
\]
All points satisfying (4) in the closed retained boxes form a globally
subanalytic set \(Y\). The rational power ensures this directly.
Only its small positive values of \(f\) will matter.

The projection onto \(K\) of \(\overline Y\cap\{f=0\}\) is finite.
Indeed \(\Phi=-c_\infty f\) and (4) imply
\(|d_A\Phi|\le B|\Phi|\) on \(Y\) for a constant \(B\).
Apply the [finite exceptional set proof](TAIL_BANDS.md#4-location-of-all-critical-values-on-the-band)
with this \(B\). At any fixed \(K\), the analytic gradient inequality
in \(A\) keeps (4) away from \(f=0\) on the compact slice.
In particular we can study each limiting level \(e\) one side at a
time, using \(K=e+\sigma t,\ t>0\).

**Cell estimate.** On the part of \(Y\) with small \(t>0\) and
\(f\to0\), finitely many pairs \((b,r)\), with \(b>0\) and
\(r\ge1\) rational, suffice for
\[
             f=b\,t^r(1+O(t^\nu))                             \tag{5}
\]
with some \(\nu>0\) uniform over that finite list.

Here are details proving uniformity over all points of the moving
slices, including singular ones. Use cylindrical globally subanalytic
cell decomposition in the order \(t,A_1,A_2\) and the one-variable
Puiseux theorem. The relevant general results are
[Valette, *On subanalytic geometry*, Theorem 1.2.3 and Proposition 1.8.4](https://guillaume-valette.u.matinf.uj.edu.pl/images/articles/subanalytic.pdf).
Shrink the positive \(t\) interval so every cell under consideration
projects onto it. On each cell choose a definable section \(A(t)\)
by taking the graph value or midpoint in each successive coordinate.

Every two points of a fixed \(t\) slice of a cell can be joined
inside that slice by a piecewise smooth path of length at most
a common constant \(L_0\). Indeed join each point vertically to
the graph value or midpoint in \(A_2\), then use that graph over
the intervening \(A_1\) interval. This graph is bounded and has
uniformly finitely many monotone pieces, by decomposing its
differentiability and derivative-sign sets with \(t\) first.
The sum of the horizontal length and the total vertical variation
bounds the graph length. Graphs over a point need only the vertical
segments. One may integrate on open smooth pieces and pass to
their endpoints by continuity.

Initially \(|d_A\log f|\le1\) on the cell. Therefore all values of
\(f\) on the slice differ from the chosen one by factors between
\(e^{-L_0}\) and \(e^{L_0}\). A cell whose section stays away from
zero can be discarded. Otherwise its section has
\[
         f(e+\sigma t,A(t))=b t^r(1+O(t^\mu)),
           \qquad b>0,\quad r,\mu>0,\quad r\in\mathbb Q
\]
by Puiseux expansion. Now (4) improves the log-gradient bound on
the entire slice to \(O(t^{r\delta})\). Integrating along the same
paths gives (5), taking \(\nu\le\min(\mu,r\delta)\).

The bounded Puiseux coordinates satisfy \(A'(t)=o(1/t)\).
Differentiating the section expansion using its convergent series
and using \(d_A f\cdot A'(t)=o(t^{r-1})\) gives
\[
         \sigma f_K(e+\sigma t,A(t))=rb t^{r-1}+o(t^{r-1}).
                                                                    \tag{6}
\]
As \(f_K\) is bounded this forces \(r\ge1\).
At **every** limit point of this cell the same limiting value of
\(f_K\) follows by taking a definable curve to that point,
parametrizing by \(t\), and repeating (6) with (5).
Here one can use [analytic curve selection, Lemma 2.2.3](https://guillaume-valette.u.matinf.uj.edu.pl/images/articles/subanalytic.pdf#page=47).
Thus \(r=1\) gives \(\sigma f_K=b\) at the limit, and \(r>1\)
requires the full gradient \(df=0\) there. This proves the cell
estimate and its derivative assertion.

At an exact critical point, (2), (3) and (5) first imply
\(t\le C e^{-c n}\), since \(d\) is bounded below on the band.
Consequently
\[
 s_n(e+\sigma t)=s_n(e)(1+O(nt)),\qquad
 t=b^{-1/r}s_n(e)^{1/r}(1+O(e^{-\eta n})).
\]
This proves (1) with \(D=b^{-1/r}\) and a common \(\eta>0\) after
decreasing the exponent as needed. Repeated entries can be deleted.
Distinct windows are disjoint at large orders by comparing the sign,
the exponential rate and then the leading constant.

The same proof applies to the entire interpolation
\[
      f(K,A)=(1-u)s_n(K)b_n(K,A)+u s_n(e),\quad 0\le u\le1,   \tag{7}
\]
for \(K\) in a fixed small neighborhood of \(e\) containing no other
limiting level. In fact the ratio of the \(A\)-derivative of the
right side to its value is at most \(|d_A\log b_n|\), and the
right side stays above a fixed multiple of
\(\exp(-(n+1)\max d)\). The total differential cannot vanish
at a zero by the analytic gradient bound on \(f\), because the
perturbation derivative is \(O((n+1)f)=o(f^\theta)\) for any
fixed \(\theta<1\) there. Hence (4) applies throughout.
For a point satisfying (4) on (7), both terms give exponential
smallness, and after the preliminary bound on \(t\) their sum
has the same leading coefficient as in (2).

## 4. Exact counts between the scales

For a given limiting level \(e\), set \(s=s_n(e)\). For
\(K\) near \(e\) outside the windows (1), define
\[
 \begin{aligned}
 \mathcal C(K,s)&=\{A:(K,A)\in\mathcal O,\ R(K,A)\ge w,\
                                               f(K,A)=s\},\\
 N_\xi(K,s)&=b_0\!\left(\mathcal C(K,s)
                \cap\{-\xi\lambda>0\}\right)-1,
                        \qquad \xi\in\{-1,1\}.
 \end{aligned}                                                 \tag{8}
\]
Here \(b_0\) counts connected components. On these regular levels
the following table gives the exact counts at order \(n\), with
\(N=N_++N_-\) and \(\rho_n=(-1)^{n+1}\).

| Space at fixed angular constant | Number of connected components |
|---|---:|
| Ordered, resonances included | \(1+2N\) |
| Ordered, non-affine, left mode sign \(\xi\) | \(1+N_\xi+N_{\rho_n\xi}\) |
| Ordered, non-affine, both signs | \(2+2N\) |
| Non-affine modulo reflection, even order | \(1+N\) |
| Non-affine modulo reflection, odd order | \(2+N\) |

These integers are determined by the fixed analytic data in (8).
Evaluating them still requires the real geometry of these zero sets.

Indeed (7) at this fixed \(K\) consists of compact regular curves
throughout the interpolation. The compactness and cut and affine
transversality of Section 2 apply uniformly. Lift the \(u\)-direction
in the implicit charts, tangent to the cut boundary and at the
affine intersection, then combine by a partition of unity.
This gives a diffeomorphism preserving the sign labels and the
affine point. The exact positive extreme has two boundary points
of opposite sign, so it is one interval and some circles.
The interval contains the unique affine resonance on this side
by sign change. Its two halves account for the two subtractions
of one in (8). The negative extreme is the reflection of the
positive one, multiplying the left sign by \(\rho_n\). The
two intervening graphs join the intervals into a single
distinguished circle and leave the other circles paired.
Removing the two resonances cuts the distinguished circle into
the two signed arcs. This gives the table.

In particular the numbers in the gaps between successive windows
eventually stabilize, even if the gaps themselves shrink to zero.
For example, on one side of \(e\), order the finitely many distances
\(D s^{1/r}\). Between consecutive distances of the same power,
use their arithmetic mean as the sample distance. Between distinct
powers use their geometric mean. Sample at \(e\) for the inner gap
and at a fixed regular level for the outer gap. For small \(s\) these
distances separate the corresponding windows and are functions of
\(s\) involving only positive rational powers and constants.

For completeness, at these samples the fixed model (8) is regular
for **all** small positive \(s\). At any critical point of this
model \(d_A f=0\), so (4) and (5) force
\[
            |K-e|=D s^{1/r}(1+O(s^{\nu/r}))
\]
with the corresponding sign, contradicting the sampling rule.
At \(K=e\) use the fixed-slice estimate directly. The cut and affine
transversality persist. Varying \(s\) between any two sufficiently
small positive values now gives a product by the same lifting
argument on the intervening compact parameter interval.
The exact counts at the samples thus stabilize. The exact fibers
are constant up to diffeomorphism on each intervening gap by lifting
\(K\) on the compact regular surface, preserving the marked arc
and the cut. Outside the fixed neighborhoods of the limiting levels
use the [band theorem](TAIL_BANDS.md#4-location-of-all-critical-values-on-the-band)
or the same fixed-slice argument on that compact set.

## 5. What can be recovered inside one window

Fix one entry of (1) and choose constants \(0<D_-<D<D_+\) bracketing
no other coefficient with the same \(e,\sigma,r\). For \(s=s_n(e)\)
put
\[
       I_s=\{e+\sigma v s^{1/r}:D_-\le v\le D_+\}.
\]
For large orders it contains the chosen window and no other window.
With the two bounding levels marked, the **whole surface** of the
positive extreme over \(I_s\) is diffeomorphic to
\[
 \mathcal S_s=\{(K,A)\in\mathcal O:
                      K\in I_s,\ R(K,A)\ge w,\ f(K,A)=s\}.     \tag{9}
\]
This preserves the affine intersection and the two sign regions.
It need not identify the interior values of \(K\).

For the proof, follow (7) over \(I_s\). The total differential is
nonzero on the interpolated surface as shown at the end of Section 3.
At both marked end levels it is nonzero in \(A\) by (1) applied
to (7). The cut and affine equation meet all these surfaces and
end levels transversely by Section 2. Thus the same implicit lifts,
now tangent also to both marked end levels, give (9) without any
requirement on interior critical fibers.

The topology in (9) is independent of all sufficiently small \(s>0\).
The total analytic gradient bound suffices inside, and (5) with
\(d_A f=0\) gives transversality at the two levels uniformly for
small \(s\), since \(D_\pm\) avoid the list. Trivialize moving end
levels by \(K=e+\sigma v s^{1/r}\) before lifting \(s\) between
two arbitrary small positive values. The full surface is then
obtained from two copies by the [band gluing](TAIL_BANDS.md#3-total-smoothness-and-topology).
The gluing only depends on parity and the marked signs.

This provides two tests that can force an actual transition
associated to the entry. Unequal counts on its two sides force
a critical point. Even with equal counts, a marked surface (9)
which is not a product forces a critical point, because a proper
submersion with the stated boundary and affine transversality
would admit a \(K\)-preserving product. A product with equal counts
still permits cancelling critical points. The assertion gives no
upper bound on their number inside the window.

## 6. A local rule for a simple limiting tangency

Here is a sufficient condition for resolving an actual window.
Suppose \(A_0\) is an interior retained shot at \(K=e\) with
\[
 f=0,\quad d_A f=0,\qquad f_K\ne0,\qquad
 H=d_A^2 f\ \text{invertible}                                 \tag{10}
\]
at \((e,A_0)\). This shot is away from both the cut and the
affine crossing. In a fixed sufficiently small neighborhood, for
all sufficiently large orders there is precisely one critical
point on the positive extreme. The critical constant satisfies
\[
                 K_c=e+\frac{s_n(e)}{f_K(e,A_0)}
                      +O(s_n(e)e^{-\eta n}).                  \tag{11}
\]
It is a Morse point whose index is the number of negative eigenvalues
of \(-H/f_K(e,A_0)\). A point on the reflected extreme occurs at
exactly the same angular constant.

In fact the map \((K,A)\mapsto(f,d_A f)\) has invertible derivative
at the indicated point, with determinant \(f_K\det H\).
The perturbed map from (2), obtained by subtracting
\((s_n b_n,s_n d_A b_n)\), converges in \(C^1\) there by (3).
On a small closed ball its derivative, after multiplication by
the inverse limiting derivative at the center, differs from the
identity by at most \(1/2\). Subtract this normalized map from
the identity to get a contraction taking the ball to itself for
large \(n\). This proves existence and uniqueness and bounds the
displacement by \(O(s_n(e))\). Taylor expansion of (2), using
\(d_A f=0\) at the center and \(s_n(K_c)/s_n(e)=1+O(ns_n(e))\),
gives (11). The implicit Hessian of \(K\) on the sheet converges
to \(-H/f_K\).

When this is the only positive-extreme critical point in the window,
increasing \(K\) across a minimum adds one circle to \(N_\xi\)
and across a maximum removes one, where
\(\xi=-\operatorname{sgn}\lambda(A_0)\).
At a saddle one circle splits in two or two merge, counting the
distinguished interval as a circle by joining its endpoints
externally. Equivalently, compare the two counts from (8).
For the saddle assertion, cap the two cut edges by a product
strip so that the interval is closed on each regular level.
This can be done orientably, since the two ends of an oriented
interval induce opposite boundary signs. The resulting oriented
surface has only one index-one attachment. The attaching arcs lie
on the same boundary circle or on distinct circles, giving the split
or merge. The surgery is disjoint from the affine point and no
unaffected circle changes its sign. Formula (8) then gives the
full change, with the reflected partner included.

If all accessible limiting stationary zeros satisfy (10), they
are isolated and hence finite by compactness. Every actual critical
point at large order must lie near one of them by (2) and (3).
If in addition their pairs \((e,1/f_K)\) are distinct, (11)
separates their levels and the preceding rules exhaust the
intermediate transitions at large orders. Neither hypothesis has
been verified for this problem.

## 7. Vanishing full gradient with invertible planar Hessian

Condition \(f_K\ne0\) in (10) can be dropped if one allows a
different count. Suppose \(f=d_A f=0\) and \(H\) is invertible.
Solve \(d_A f(K,A(K))=0\) near the given shot and put
\(g(K)=f(K,A(K))\). Both functions are analytic by the implicit
function theorem. If \(g\) vanishes identically, there are no
high-order critical points in a sufficiently small neighborhood.
Otherwise write
\[
          g(e+t)=b t^r+O(t^{r+1}),\qquad b\ne0,\quad
          r\in\mathbb Z_{\ge1}.
\]
**Each** sign \(\sigma\) satisfying \(b\sigma^r>0\) gives exactly
one critical point there on the positive extreme, at
\[
 K_c=e+\sigma (s_n(e)/|b|)^{1/r}(1+O(e^{-\eta n})).           \tag{12}
\]
There are no others in that neighborhood. These critical points
are Morse, with indices given by the negative eigenvalues of
\(-\sigma H\).

To see this, put \(F_n=f-s_n b_n\) and solve
\(d_A F_n(K,A_n(K))=0\) in the same neighborhood, using uniform
invertibility near the original point. The contraction argument
of Section 6 in the \(A\) coordinates gives
\(A_n-A=O(s_n(K)e^{-a n})\), by (3). For
\(g_n(K)=F_n(K,A_n(K))\), stationarity and the chain rule give
uniformly
\[
 \begin{split}
 g_n(K)&=g(K)-s_n(K)(1+O(e^{-a n})),\\
 g_n'(K)&=g'(K)+O((n+1)s_n(K)).
 \end{split}                                                   \tag{13}
\]
In particular the identically zero case is excluded. Otherwise
the sign requirement and the preliminary exponential smallness of
\(|K-e|\) follow from the first line at a root. Substitution as
in Section 3 gives (12). For each permitted side, at one half
and twice the predicted distance the signs of \(g_n\) are opposite.
Throughout this interval the leading derivative of \(g\) dominates
the second-line error in (13), making the crossing unique and
\(g_n'\) of sign \(\sigma\). The implicit Hessian is
\(-d_A^2 F_n/g_n'\), giving the stated index.

## 8. A split inside a single window

A vanishing planar Hessian eigenvalue can produce two local
transitions much closer together than their distances from the
limiting level. The following test detects such a pair even when
the circle counts on the two sides of the window agree.

Suppose \(f=d_A f=0\) at an interior limiting shot, \(a_0=f_K\ne0\),
and \(H\) has rank one. Translate the shot to \(A=(x,y)=(0,0)\)
and diagonalize \(H\), with \(f_{xx}=f_{xy}=0\), \(f_{yy}=h\ne0\).
Solve \(f_y(K,x,Y(K,x))=0\) and put \(g(K,x)=f(K,x,Y(K,x))\).
Assume
\[
   g_x(e,x)=b x^k+O(x^{k+1}),\qquad
   k\ge2,\quad b\ne0,\qquad c=g_{Kx}(e,0)\ne0 .               \tag{14}
\]
Here \(k\) is an integer. For \(F_n\) as in Section 7, use the
corresponding functions \(Y_n,g_n\). Let \(\bar K_n\) be the
unique nearby solution of \(g_n(K,0)=0\). It satisfies
\(\bar K_n=e+s/a_0+o(s)\) with \(s=s_n(e)\).

**Local count.** For all large orders the critical points nearby
on the positive extreme are in bijection with the real roots of
\[
                       b z^k+c/a_0=0 .                       \tag{15}
\]
At the critical point indexed by \(z\),
\[
 \begin{split}
 x_c&=s^{1/k}(z+o(1)),\\
 K_c&=\bar K_n-\frac{k c z}{(k+1)a_0^2}
                    s^{1+1/k}+o(s^{1+1/k}).
 \end{split}                                                   \tag{16}
\]
It is Morse with index equal to the number of negative entries in
\((-h/a_0,-k b z^{k-1}/a_0)\).
In particular, even \(k\) gives either zero transitions or two
at distinct levels. In the latter case one is a saddle and the
other an extremum. Odd \(k\) gives one transition. The center in
(16) uses the actual one-variable test. Replacing it by just
\(e+s/a_0\) would need a stronger error estimate.

For the proof, solve the \(y\) equation by uniform inversion. Just
as in (13) we have \(Y_n-Y=O(s_n(K)e^{-a n})\) and
\[
 \begin{aligned}
 g_n &= g-s_n(K)(1+O(e^{-a n})),\\
 g_{n,K}&=g_K+O((n+1)s_n(K)),\\
 g_{n,x}&=g_x+O(s_n(K)e^{-a n}),\qquad
 g_{n,xx}=g_{xx}+O(s_n(K)e^{-a n}),\qquad
 g_{n,Kx}=g_{Kx}+o(1).
 \end{aligned}
\]
For the two second derivatives, differentiate the stationary
equation, for example \(g_{n,xx}=F_{n,xx}-F_{n,xy}^2/F_{n,yy}\)
on its graph. The assertions for \(\bar K_n\) follow by scalar
inversion as \(g_{n,K}\) is bounded away from zero.

With \(t=K-e\), the Taylor formulas are
\[
 \begin{aligned}
 g(e+t,x)&=a_0 t+O(t^2+|tx|+|x|^{k+1}),\\
 g_x(e+t,x)&=b x^k+c t+O(|x|^{k+1}+|tx|+t^2).
 \end{aligned}
\]
At any critical point \(g_n=g_{n,x}=0\), the second equation gives
\(|x|^k\le C(|t|+s_n(K)e^{-a n})\) on a sufficiently small box.
Use this in the first equation, absorbing terms with the small
factor \(|x|+|t|\), to get \(|t|\le C s_n(K)\).
Thus \(nt\to0\) exponentially, \(s_n(K)/s\to1\),
\(t=s/a_0+o(s)\) and \(x=O(s^{1/k})\).

Now write \(K=e+T_n(x)\) for the local graph \(g_n=0\).
Uniformly for \(x=s^{1/k}z\) with bounded \(z\), the same scalar
estimate gives \(T_n(x)=s/a_0+o(s)\), since
\(|x|^{k+1}=o(s)\). Also \(T_n'=-g_{n,x}/g_{n,K}=O(s)\)
on this scale. Consequently
\[
   \frac{g_{n,x}(e+T_n(s^{1/k}z),s^{1/k}z)}s
                        \longrightarrow b z^k+c/a_0
\]
in \(C^1\) on bounded intervals. The derivative claim follows
from the second derivative estimates and
\(g_{xx}=k b x^{k-1}+O(|x|^k+|t|)\).
All roots of (15) are simple and the preceding bound locates
every possible critical point in one such interval. This proves
the count. Integrate \(T_n'\) from \(0\) to \(x_c\) and use
\(b z^k=-c/a_0\) to obtain (16). The diagonal pivots of the
planar Hessian of \(F_n\) are \(F_{n,yy}\) and \(g_{n,xx}\),
which proves the index rule after division by \(-F_{n,K}\).

In the two-root case there is exactly one additional small
circle locally between the two transitions. To verify this,
Taylor expansion in \(y-Y_n(K,x)\) gives
\(F_n=g_n+\operatorname{sgn}(h)\,v^2\) after multiplying that
difference by a smooth nonzero factor to obtain \(v\).
At fixed \(K\), the sign of \(g_n\) is
\(\operatorname{sgn}(a_0)\operatorname{sgn}(K-e-T_n(x))\).
For a level between the two extrema, \(e+T_n(x)=K\) has three
simple roots in a small fixed \(x\) interval. Indeed it has two
nondegenerate turning points and opposite endpoint values relative
to \(K\), by (14) with even \(k\). Exactly one bounded interval
between consecutive roots has \(v^2>0\) in its interior, with
the two signs of \(v\) joining at each end. Its diameter tends
to zero and it is disjoint from the through arc. Just outside
the pair there is only one root and no such local circle.
All of this occurs at the same non-affine sign. Reflection gives
a second occurrence on the opposite extreme. Simultaneous changes
elsewhere are not excluded.

## 9. An explicit interval and a finite-order exclusion

Put
\[
 \gamma_\dagger=\frac{121}{4096},\qquad
 m_\dagger=\frac{1+\gamma_\dagger^2}{3},\qquad
 K_\dagger=8m_\dagger^3(1-m_\dagger)^2(1-2m_\dagger)
           \simeq0.04389562218948888 .
\]
This is an explicit **cutoff for the estimates**, not a claimed
critical value. The following statements separate effective and
asymptotic conclusions.

* On \(K_\dagger\le K<K_*\) every order \(n\le57\) is absent.
  This conclusion uses the rational calculation below.
* We have \(K_{58}<K_\dagger<K_{59}\). At \(K_\dagger\) every
  order \(n\ge59\) has two ordered affine resonances and
  non-affine profiles of each sign by the
  [fixed-level arcs](lean/BifurcationFixed.lean).
  Only the presence of order 58 at this level is undecided here.
* Define \(K_{\rm cut}=K_{\rm hom}((1-0.000854)/3)\).
  Then \(K_\dagger<K_{\rm cut}<K_{59}\) and
  \[
     \boxed{\max_{0\le j\le58}M_j<K_{\rm cut}.}
  \]
  For every \(K_{\rm cut}\le K<K_{59}\) the set of occurring
  non-affine orders is **exactly** \(59,60,\ldots\), with both signs
  present at each. This determines which orders occur, leaving the
  number of connected families at a given order separate.
* For all **sufficiently large** orders the whole space over
  \(K_\dagger\le K<K_*\) is one disk with the resonances included.
  Its sole critical point is the nondegenerate maximum. Its fibers
  are a circle below the maximum, a point at the maximum and empty
  above. This uses the earlier limiting transversality certificates.
  No value of the order cutoff is implied by the number 59.

For the last assertion choose \(\widehat K>K_\dagger\) in the
[upper disk strip](NEAR_EXTREMAL.md), fixed below \(K_*\).
At large order \(K_n>\widehat K\). On the compact band
\([K_\dagger,\widehat K]\), every limiting retained shot of
Section 2 has \(d_A\Phi\ne0\) by the
[explicit outer test](ADS_EXTERIOR.md) and the
[inner test](ADS_INNER.md) in [canonical coordinates](ADS_CANONICAL.md).
Indeed \(K\) decreases with \(m\) on the upper branch, so
\(0<\gamma\le\gamma_\dagger\) there. The gradient assertion is
unchanged by invertible changes of the two initial coordinates.
A sequence of critical points of orders tending to infinity in
this band would, after reflection and passage to a subsequence,
yield \(f=d_A f=0\) at such a shot by (2), a contradiction.
The proper smooth projection on the band at large orders is
therefore a product. It respects the affine arcs by their
transversality and can be chosen equivariant by averaging a lift
of the unit \(K\) direction over reflection. Attached to the
disk above \(\widehat K\), it is a product collar. This proves the
claim with a uniform but unspecified order cutoff. The passage
through this compact band is needed because the limiting
transversality computation does not itself analyze finite fibers.

### A lower bound for the proper length

Let \(ds=dx/\sqrt Q\) on \([-1,1]\), let \(\ell\) be the total
proper length, and put \(B=(\pi/\ell)^2\). For
\(K\ge K_\dagger\) take
\[
    b=0.000874,\qquad m_0=(1-b)/3,\qquad
    a=\frac{2m_0}{3(1-m_0)}+\frac{2m_0}{3(1-2m_0)} .
\]
All terminating decimals here are exact rationals. The homogeneous
level at \(m_0\) is below \(K_\dagger\).
The [weighted mean argument](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
uses only this lower bound on \(K\), without any assumption on
the order. Thus
\[
 B\le b+3m_0\left(\frac{32}{3\pi^2}-1\right)
                       \frac{1-a}{(1+\sqrt a)^2}
       <1.0508b,\qquad \ell>8287/80 .                        \tag{17}
\]
Use \(\sqrt a>0.998\) and \(\pi>3.1415\). Independently the
[sharper length estimate](PHASE_LOWER.md) at \(b=0.0008731\)
gives \(\ell>106.32\), since its corresponding homogeneous level
is also below \(K_\dagger\). The first bound suffices through
order 55. We use the second for orders 56 and 57.

For \(K\ge K_{\rm cut}\) use the same sharper estimate at
\(b=0.000854\). In this case \(\log(1+4/b)<9\), so
\(B\le b(1+9b^2)\), giving \(\ell>107.502\) by
\(\pi>3.14159\).

### A smaller drift cost

Write \(R=G^2P,\ U=\log R,\ p=Q_x/\sqrt Q\) in this section only.
The [energy identity](ORDER_PHASE.md#2-a-phase-with-controlled-drift)
and the conjugated mode \(Y=Q^{7/4}W\) give, between nodes,
\[
 \begin{gathered}
 D=6G-4+R/G^3+KG^3/R^2,\qquad
 pU_s=D+U_s^2/4+3((\log P)_s)^2/4,\\
 y=Y_s/Y,\quad y_s=-y^2-V,\quad
 V=35G/2-5/2-35p^2/16,\qquad p_s=6G-2-p^2/2 .
 \end{gathered}
\]
In particular \(D\le p^2\). For \(D>0\) use
\[
 |R_s|\ge RD(1+D/(4p^2))/|p| .
\]
The same monotonicity argument as in the
[proper-length bound](ORDER_LENGTH.md#1-a-bound-on-rg2p)
shows that \(R\) is nondecreasing and then nonincreasing,
and \(D\le0\) at its maximum, even at an endpoint.

For the upper length bound alone, the weaker assumption
\(K\ge k=0.043895589\) suffices at every order. This extension
will be used in [the order intervals](ORDER_WINDOWS.md).
We have \(0<R<0.049505\). Indeed take
\(\rho=0.99999879\).
Then \(k>K_*\rho^3\), so minimizing in \(R\) gives
\(D\ge6G-4+2\rho/(3G)\). At a maximum of \(R\) this implies
\(G\le g_{\max}=1.0011/3\). The minimizer
\((2K)^{1/3}G^2\) lies below \(0.049505\) there. For \(r=0.049505\)
the strictly convex function
\[
             D_r(g)=6g-4+r/g^3+k g^3/r^2
\]
is positive for \(g\le g_{\max}\). Its tangent at \(g=0.3336633\)
has negative slope and positive value at \(g_{\max}\).
Thus \(R\ge r\) at the maximum would give \(D>0\).

Define \(M(R)\) by consecutive intervals, starting at zero,
with the listed right endpoints and weights.

| Right endpoint \(r\) | \(M\) | Right endpoint \(r\) | \(M\) |
|---:|---:|---:|---:|
| 0.005 | 0.6 | 0.041 | 8.9 |
| 0.010 | 1.1 | 0.044 | 11.5 |
| 0.015 | 1.9 | 0.046 | 13 |
| 0.020 | 2.7 | 0.047 | 14 |
| 0.025 | 3.3 | 0.048 | 15 |
| 0.0285 | 4.6 | 0.049 | 25.5 |
| 0.032 | 5.3 | 0.0494 | 46.5 |
| 0.0345 | 6.4 | 0.0495 | 80 |
| 0.037 | 7.1 | 0.049505 | 140 |
| 0.039 | 8.1 | | |

For \(g=G\ge g_c=0.33375\) in each interval,
\[
             D\ge D_r(g)>0,\qquad RD\ge rD_r(g).             \tag{18}
\]
Indeed the minimizer of \(D\) lies above \(r\), and \(D_r\)
is positive and increasing at \(g_c\), hence also above it.
The derivative in \(R\) of the convex function \(RD\) at \(r\)
is at most \(6g-4+2r/g^3-k g^3/r^2\).
This is negative at \(g_c\) and decreasing up to \(g=1\),
by \(6-6r/g^4-3kg^2/r^2<0\) on that range.

### A variable-frequency phase

Set
\[
 \begin{gathered}
 A=0.54915,\qquad \Omega=1.82555,\qquad
 p_0=1.7,\qquad S=0.06,\\
 B_0(p)=1+0.30p^2+0.02p^4+0.075p^6 .
 \end{gathered}
\]
On \(|p|\le p_0\) put
\[
 w=\Omega/B_0,\qquad \beta=\frac{p^2 B_0'}{4B_0}.
\]
Here primes indicate differentiation in \(p\). For \(|p|>p_0\)
use \(w=w_0=w(p_0)\) and
\(\beta=\operatorname{sgn}(p)(\beta(p_0)+(35/8)(|p|-p_0))\).
Set
\[
 z=y+\beta,\qquad
 F=A\arctan(z/w)+\Gamma(p),\qquad
 \Gamma'(p)=\begin{cases}
     H(|p|),& |p|<p_0,\\
     2/(p^2-S),& |p|>p_0 ,
 \end{cases}
\]
with \(\Gamma\) continuous, odd and zero at zero. Here
\[
 H(u)=\begin{cases}
 0.73+0.20u,&0\le u\le0.8,\\
 0.89,&0.8\le u\le1.05,\\
 0.89-0.64(u-1.05),&1.05\le u\le1.30,\\
 0.73-0.27(u-1.30),&1.30\le u\le1.70 .
 \end{cases}
\]
We claim
\[
                  F_s\le-1+M(R)|R_s| .                      \tag{19}
\]
At a breakpoint the two evaluations agree if \(p_s=0\),
so it suffices to establish the inequality almost everywhere
off the breakpoints or with that equality.

For the low range put \(q=p_s=6g-2-p^2/2\) and \(v=z/w\).
Direct differentiation gives
\[
 -F_s-1
 =\frac{Aw}{1+v^2}\left[
 \frac{\beta^2+V-\beta' q}{w^2}
 +2v\frac{-\beta+(w'/w)q/2}{w}+v^2\right]-1-H(|p|)q.
\]
The choice of \(\beta\) simplifies the mixed term. Put
\[
 \begin{split}
 T&=\frac{p^4(B_0')^2}{16}+V B_0^2
  -q\,\frac{2pB_0 B_0'+p^2 B_0 B_0''-p^2(B_0')^2}{4},\\
 \mathcal H(g,p)&=
 \begin{pmatrix}
  A T/\Omega & -A(3g-1)B_0'\\
  -A(3g-1)B_0' & A\Omega
 \end{pmatrix}
 -(1+H(|p|)q) B_0\,\mathrm{Id}.
 \end{split}                                                   \tag{20}
\]
Then \(B_0(1+v^2)(-F_s-1)\) is its quadratic form on \((1,v)\).
The matrix is affine in \(g\). Its definiteness is unchanged
by \(p\mapsto-p\), so take \(0\le p\le p_0\) in the checks.
Since \(D\le p_0^2\) and \(D\ge6g-4+2\rho/(3g)\) we have
\(g>0.10\). For \(g\in[0.332,g_c]\) it suffices to check
positive definiteness at the two \(g\) endpoints without drift.

For a box \(g\in[a,b]\) in either remaining range, choose
\(D_0>0\) and \(J_0\ge0\) with \(D\ge D_0,\ M R D\ge J_0\).

* For \(a\ge g_c\), take \(D_0=D_r(a)\) and
  \(J_0=M r D_0\) by (18), separately for each row.
* For \(0.10\le a\le b\le0.332\), the function
  \(6g-4+2\rho/(3g)\) is decreasing and positive on the box.
  Its value at \(b\) gives \(D_0\). For \(J_0\), set
  \(Z=R/g^2,\ H_b=6b^2-4b\). Then
  \[
      RD=g[(6g^2-4g)Z+Z^2+K/Z]
              \ge g[H_bZ+Z^2+k/Z].
  \]
  For each weight row \(r_-<R\le r\), minimize the bracket
  on \([r_-/b^2,r/a^2]\), with \(+\infty\) at zero.
  Its derivative \(H_b+2Z-k/Z^2\) is strictly increasing.
  Sixteen bisections keep the constrained minimizer inside
  an interval \([l,h]\). The bracket is then bounded below by
  \(H_b h+l^2+k/h\). Multiply by \(aM\) if this is positive
  and otherwise use zero. Taking the least of the row bounds
  gives \(J_0\) for the box.

Discard any \(p\) interval with upper endpoint squared below
\(D_0\). Otherwise \(p>0\) in the nonnegative admissible
test range, and (19) follows from positivity of
\[
        4p^3\mathcal H(g,p)+
              J_0(4p^2+D_0)B_0\,\mathrm{Id}.                 \tag{21}
\]
This uses the bound \(M|R_s|\ge J_0(4p^2+D_0)/(4p^3)\).
Again it suffices to check the endpoints \(g=a,b\).

The verifier checks (20) and (21) as matrix polynomials of
degree at most 17 in \(p\). Use the four intervals defining
\(H\), first subdividing \([0,0.8]\) into twenty equal parts.
On each interval substitute \(p=c+(d-c)t\) with \(0\le t\le1\).
A matrix polynomial \(\sum_j C_jt^j\) has degree-17 Bernstein
coefficients \(\sum_{j\le i}C_j\binom{i}{j}/\binom{17}{j}\).
Since the basis forms a nonnegative partition of
unity, positive definiteness of all these coefficients suffices.
If necessary the program bisects the interval by the midpoint
de Casteljau recursion, retaining a common positive integer
scale on each child. If these tests do not decide a \(g\)
box, it bisects that box and requires both children to pass.

For the high range put \(t=1/|p|\). The shift in \(z\) gives
\(z_s=-y^2-V_1,\ V_1=25/4-35g/4\).
With \(C_0=A w_0\) it suffices to prove
\[
 C_0\frac{y^2+V_1}{w_0^2+z^2}
        \ge \frac{12g-4-S}{p^2-S}-M(R)|R_s|.
\]
For \(g\le(4+S)/12\) this follows by signs. On a remaining box
\(g\in[a,b],t\in[c,d]\) discard \(D_r(a)c^2>1\) and otherwise
bound the right side by \(t^2 T_1\), where
\[
      T_1=\frac{12b-4-S}{1-Sd^2}
                     -\frac{M r D_r(a)}d(1+c^2 D_r(a)/4).
\]
Write \(L(t)=35/8-((35/8)p_0-\beta(p_0))t=t|\beta|\).
After clearing the denominator, the quadratic in \(z\) has
leading coefficient \(C_0-t^2 T_1\) and minimum
\[
 C_0\left(V_1-\frac{T_1 L(t)^2}{C_0-t^2T_1}\right)
                   -w_0^2t^2T_1 .
\]
Check that both are positive. For the fraction use \(d\) in the
denominator and \(L(c)\) for \(T_1\ge0\), \(L(d)\) otherwise,
bounding the fraction above. Elsewhere bound \(t^2T_1\) above by
using \(d\) or \(c\) according to the sign of \(T_1\), and
\(V_1\) below using \(g=b\).

These tests use only rational arithmetic. The
[verifier](verify_diagram_strip.py) checks (19) with the two low
endpoint tests, 511 terminal \(g\) intervals and 4,283 high
reciprocal-\(p\) boxes, including the discarded boxes.
Run it with `python3 -B verify_diagram_strip.py`.
The earlier inner and outer tests used for the separate disk
statement were also replayed. The [inner program](verify_ads_inner.cpp)
passed 102,530 tangent tests and 13,818 exclusions, and the
[outer program](verify_ads_exterior.cpp) passed 83,085 cells.

Finally integrate (19) over the \(n+1\) nodal intervals.
The arctangent term drops by \(A\pi\) on each, since \(y\) goes
from \(+\infty\) to \(-\infty\), with the same signs for the shift
at the two axes. The \(\Gamma\) terms telescope. The total
variation of the primitive of \(M\) along \(R\) is bounded by
twice its integral from zero to \(0.049505\). Hence
\[
 \begin{aligned}
 \ell&\le A\pi(n+1)+2\int_0^{p_0} H(u)\,du+
     \frac4{p_0}\sum_{j=0}^\infty
       \frac{(S/p_0^2)^j}{2j+1}+2\int_0^{0.049505} M(v)\,dv\\
     &<0.54915\pi(n+1)+5.642 .
 \end{aligned}
\]
The two integrals, including the factors of two, are \(2.6868\)
and \(0.5854\). The series term including its prefactor is below
\(2.3695\) by summing through \(j=7\) and majorizing the rest
geometrically. Using \(\pi<3.1416\), for \(n\le55\) this
contradicts (17). For \(n\le57\) it gives \(\ell<105.772\),
contradicting \(\ell>106.32\) at \(K\ge K_\dagger\).

For \(n\le58\) it gives \(\ell<107.497\), contradicting
\(\ell>107.502\) at \(K\ge K_{\rm cut}\). These exclusions include
the affine resonances. Each supremum is attained after adjoining
those resonances by [fixed-order compactness](BRANCH_TOPOLOGY.md),
so the strict gap holds also for the suprema. Finally
\(K<K_{59}\le K_n\) for \(n\ge59\) gives both non-affine signs by
the fixed-level arcs, as claimed.

## 10. Remaining tasks

An unconditional enumeration would require evaluating the stationary
zeros of the limiting stable test, handling the degenerate ones, and
controlling the orders below the asymptotic cutoff. The
[Jacobi test](ADS_JACOBI.md) gives necessary conditions on limiting
stationary shots. A power \(r>1\) would require even the
[full-gradient conditions](ADS_STABLE_PAIRS.md).
No extra circle or intermediate critical constant is asserted to
exist here. The estimates also do not prove that every extra circle
would be detached when \(K\) varies.
