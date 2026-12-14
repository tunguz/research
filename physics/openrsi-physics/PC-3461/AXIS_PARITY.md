# Fixed warp at one axis and tests for detachment at every order

Use ordered axes and \(\Lambda=-1,\ c=1\). Use the same unit inward
slope and completed orders as in [the ray theorem](ADS_RAYS.md).
The initial data and three ratios used below are
\[
 g=G(0),\quad p=P(0),\quad D=G''(0)+2(1-g)(p-g),\quad
 K=2gpD,\qquad J=2D/p,\quad L=p/g,\quad H=D/g .
\]
Work in the positive octant, allowing arbitrary initial data even
when the profile fails to close. The letter \(S_n\) denotes the
non-affine regular solutions with \(n\) interior zeros of \(W=G'''/G\),
together with the regular affine resonances of that order. Write
\(C_n\) for the component containing the resonance curve. Its
non-affine points are attached to Kerr. Indeed one can take a path
to the resonance curve and stop at first contact, by local path
connectedness. Every other component is detached and has one sign
of \(W(0)\). Conversely a signed component missing Kerr in its
closure cannot lie in \(C_n\).

**Results for every integer \(n\ge0\).**

* At **every** \(0<g<1,\ J>0\), the component \(C_n\) has a member
  with the prescribed \(g,J\). There are finitely many members of
  \(S_n\) there, with odd local parity in \(C_n\) and even parity
  on every detached component. Both the first and last \(K\) in
  \(C_n\) increase strictly with \(n\). At most one order on this
  cut can contain an affine member.
* At fixed \(g,p\) or \(g,D\), two curves from the zero-constant
  problem give exact parity away from the curves, including which
  sign is forced away from resonances. In particular whenever
  \[
            0<g\le 9/25,\qquad 1299/1000\le p/g\le1301/1000 ,
  \]
  there is an attached member of **every completed order**. For
  \(g\ge1/3,\ p\ge2g(1-g)\) within this strip these members are
  non-affine with \(W(0)>0\). This strengthens the existence
  conclusion on the smaller [fixed-axis box](FIXED_AXIS.md).
* A nonisolated slice of a detached component at a single \(g\)
  forces at least **three** different members of \(S_n\) for every
  \(J\) in an open interval there, two detached and one in \(C_n\).
  In §4 we give a test accounting also for singular components.
* The local [cubic exclusion test](INTERIOR_SUPPORT.md) extends to
  **all** detached components, even those with \(\inf K=0\). The
  proof in §5 uses a one-sided family of linear objectives at
  both endpoints.
* For each fixed order and all \(g\) sufficiently close to 1,
  §6 gives uniqueness **simultaneously for all** \(J>0\). As
  \(J\) varies, \(K\) has exactly one critical point, a
  nondegenerate maximum asymptotic to a positive multiple of
  \((1-g)^{1+\sqrt5}\).

These results do not prove all the exclusions needed for general
connectivity. The boundary graphs use the computer-assisted
[simple-axis theorem](SIMPLE_RAYS.md). The arguments here are
outside Lean.

## 1. Three cuts with \(g\) held fixed

All are straight half-lines. The parameter increases from zero
to infinity.

| Additional datum held fixed | Parameter | Parity in \(C_n\) |
|---|---|---|
| \(J>0\) | \(p\), with \(D=Jp/2\) | \(1\) |
| \(L>0\) | \(D\), with \(p=gL\) | \(\mathbf1_{g<A_n(L)}\) |
| \(H>0\) | \(p\), with \(D=gH\) | \(\mathbf1_{g<B_n(H)}\) |

Here \(A_n(L)\) is the value of \(g\) at the A–C boundary solution
with \(p/g=L\), including the limiting affine resonance at \(L=1\).
Similarly \(B_n(H)\) is the first warp value on B–C at \(D/g=H\).
Both are analytic and take values in \((0,1)\). In the last two
rows omit equality with the corresponding graph when computing
the parity in \(C_n\) or \(S_n\). The parities in \(S_n\) equal
those in \(C_n\). Every detached component has parity zero on all
three cuts, **including** on the graphs. All parity assertions
use the nearby distinct-root count of [ADS_RAYS, §2](ADS_RAYS.md#2-parity-without-a-regularity-assumption-on-the-shooting-map).
Thus odd parity always gives existence. Even parity alone does
not rule out a single tangency on an exceptional cut.

### Control near the lower ends

At any fixed order, \(S_n\) is closed in the octant, locally
analytic, with \(0<d_n<g+p+D<M_n\), by
[ADS_RAYS, §1](ADS_RAYS.md#1-local-and-global-control-of-the-sets).
Consider any sequence with \(K\to0,\ g\to g_0>0\). If a slope
degenerates then the first end must be the degenerating one,
since the opposite limiting warp is zero. Then \(g_0=1\) and
\(p,D\to0\), by the [degeneration list](ADS_PASSAGE.md#1-the-two-sides-of-the-long-region).
For comparable slopes the \(L=0\) interior cases have zero warp
at both ends by [the limit classification](ADS_COMPONENTS.md#2-the-possible-limits).
The remaining cases with \(g_0>0\) are exactly A–C or B–C, by
[the simple-axis theorem](SIMPLE_RAYS.md). In these cases
\(g_0<1\), and respectively \(p\) or \(D\) has a positive limit.
Moreover all sufficiently nearby positive members belong to \(C_n\)
by the collars in that theorem.

Consequently the first projection to \((g,J)\) is proper over
\((0,1)\times(0,\infty)\). Indeed \(p\to0\) would give \(D\to0\)
and violate the list. The second and third projections are proper
over the complements of their respective graphs. For detached
components even projection to \(g\) alone is proper on \((0,1)\).
All these conclusions are sequential, hence uniform over compact
subsets of the indicated bases. Every cut with properness has
finite intersections by one-variable analytic continuation and
the upper bound on \(g+p+D\). Even on an omitted graph the total
count is finite. The collar there is an analytic graph in the
ratio and \(K\), including the divided sheet at resonance. Fixing
the ratio and the prescribed \(g\) can give infinitely many
positive matches approaching zero only by giving an interval,
excluded by the same continuation argument.

### Lower endpoints compared with the origin and infinity

Use small and large neighborhoods given by the bounds on \(g+p+D\).
For a finite list of orders the neighborhoods can be common.

* With \(g,J\) prescribed, take \(p\) sufficiently small, and
  decrease \(g\) at fixed \(p,J\) to a small **positive** value
  already chosen within the small neighborhood when \(p=D=0\).
  This connecting path misses \(S_n\) by the preceding compactness
  on the closed \(g\)-interval.
* At \(g<A_n(L)\) decrease \(g\) at fixed \(L\) and sufficiently
  small \(D>0\) in the same way. At \(g>A_n(L)\) increase \(g\)
  through 1 until reaching the large neighborhood. There is no
  limiting obstruction at \(g=1\), since \(p=gL\) stays positive.
  Regular profiles have \(g<1\). The B–C argument holds with
  \(H,D,p\) in place of \(L,p,D\).
* For a detached component one may always connect to the small
  neighborhood by decreasing \(g\) as above. The A–C and B–C
  crossings at zero are excluded for that component.

The upper ends are in the large neighborhood. Thus for the first
row and the below-graph cases the two ends have the same comparison
as the homogeneous path from the small to the large neighborhood
in [ADS_RAYS, §3](ADS_RAYS.md#3-a-transverse-path-and-the-order-of-the-components).
Above the graph both ends connect to the large neighborhood.

To spell out the parity argument, on a generic nearby cut the
intersections are transverse crossings of disjoint analytic graphs
in the cut coordinates by the square-free preparation in ADS_RAYS.
One can append the connecting paths, smooth the corners away from
the component in question, and approximate in \(C^1\) by a polynomial
path preserving these crossings. Straight interpolation compares
it with the homogeneous reference path for the small-to-large
case, or a path in the large neighborhood for the large-to-large
case. Endpoints stay in the same convex neighborhoods, and the
path parity is invariant by ADS_RAYS, §2. The reference path
crosses \(C_n\) once and no detached component. This proves the
table by the local definition of parity at exceptional parameters.

### Strict ordering

For \(i<j\) one has \(A_i(L)<A_j(L)\) and \(B_i(H)<B_j(H)\).
Equality is impossible since the same jet determines the entire
boundary germ, with a unique order also for the regular divided
mode at resonance. If the first inequality were reversed, take
\(A_j(L)<g<A_i(L)\) and small \(D>0\). There is a path from the
small neighborhood to this jet avoiding \(C_i\), followed by one
to the large neighborhood avoiding \(C_j\). The first hit of
\(C_j\) would precede the first hit of \(C_i\), contradicting
the nesting theorem in ADS_RAYS. The second inequality follows
by the same argument.

For any two orders where the table gives one, the connecting
paths at the bottom of the cut can be taken simultaneously
disjoint from both completed orders by compactness as above.
Apply the first-hit and last-hit assertions of ADS_RAYS to
the extended cut. Since \(K\) increases on each cut, both
extreme \(K\)'s on \(C_n\) increase strictly with order.

## 2. Which sign is forced

Along each cut
\[
     W(0)=-\tfrac{10}3\big[D-2(1-g)(p-g)\big].
\]
There is at most one affine candidate. In the first row it exists
when \(J<4(1-g)\), in the second when \(L>1\), and in the third
always. Omit any cut with an order-\(n\) affine resonance for this
sign computation, as well as the graph equalities of §1. Put
\(\chi\) equal to the entry of the table, and define \(e\) as follows.

* Set \(e=0\) if the candidate is absent or fails to close as a
  regular affine profile.
* Otherwise use the [affine coordinates and spectrum](BIFURCATION.md)
  \(b,t,E_n(t)\) and set \(e=\mathbf1_{bE_n(t)>10/3}\).

Then the pair of parities (positive, negative) in \(C_n\) is
\[
       \begin{cases}
       (\chi+e,e) & \text{at fixed }g,L,\\
       (e,\chi+e) & \text{at fixed }g,J\text{ or }g,H ,
       \end{cases} \qquad\text{in }\mathbb F_2^2 .
\]
Every detached component is of constant sign, so this also gives
the pair in \(S_n\).

Here is the endpoint comparison at the candidate. Its polynomial
profile has
\[
    G=g+u x,\qquad Q=x+(3g-1)x^2+u x^3,\qquad
    u=p-2g(1-g)=g(L-2+2g),\quad L>1.
\]
It closes when \(u<0\), or when \(g<1/3\) and
\((1+g)^2-4gL>0\). Indeed this is precisely the test for a
simple positive first root of \(Q/x\). If \(u<0\), at \(x=-g/u\)
the quadratic equals \(g(L-1)/u<0\), so \(G\) is still positive
at the root. Positivity of \(P\) follows from \(K>0\) and the
expanded constant formula, which at a zero gives
\(K=-GQ(P')^2\le0\). A nonclosing candidate stays nonclosing
upon increasing \(L\) at fixed \(g\) along the affine jets, giving
a path to the large region.

When \(bE_n(t)<10/3\) decrease \(b\) to zero at fixed \(t\).
The limiting jet is \(g=1/3,\ p=4/9,\ D=4/27\), with \(K=32/729\).
Continue by scaling all three coordinates upward. This path avoids
\(S_n\). When \(bE_n(t)>10/3\), first decrease \(|t|\) to zero
at fixed \(b\), preserving the inequality by spectral monotonicity,
then increase \(b\) toward 1 on the homogeneous path to enter the
small region. Thus the portion from the candidate to the upper
end has parity \(e\) by §1's comparison. Splitting at that point
and reading the sign of \(W(0)\) gives the formulas. If no candidate
exists all signs are negative. A fixed candidate is a resonance
of at most one order by simplicity and ordering of the spectrum.

## 3. Two explicit regions below the A–C graph

First \(A_0(L)>3/14\) for \(1\le L\le11/7\). At \(L=1\) the
formula is \(A_0(1)=2t_0/(1+3t_0)\) with \(t_0>1/4\) by the
[resonance calculation](BIFURCATION.md#4-the-admissible-part-of-each-curve).
If \(1<L\le11/7\) and \(g=A_0(L)\le3/14\), then
\(G'(0)=g(L-2+2g)\le0\). At the opposite C end \(G'<0\).
The left mode is positive and has no interior zero, so \(G'''=GW>0\)
and \(G'\) is strictly convex. Hence \(G'<0\) inside. This
contradicts \(\int(6-28G)Q^3W=0\), obtained by integrating
\((Q^4W')'=(6-28G)Q^3W\) between the regular simple ends.

The sharper assertion on the strip in the introduction is
\[
     A_0(L)>9/25 \qquad (1299/1000\le L\le1301/1000).
\]
Run [axis_parity.py](axis_parity.py) with python-flint 0.6, using
`python3 -B axis_parity.py`. The [replay](axis_parity_replay.txt)
uses the same rigorous initial series and interval flow as
[SHOT_EXAMPLES](SHOT_EXAMPLES.md). At \(g=9/25,\ p=gL,\ D=0\)
the initial derivative is \(p-2g(1-g)\), the second derivative
is \(-2(1-g)(p-g)\), and the divided mode is regular. On 500
closed rational cells covering the indicated \(L\)-interval,
the finite cuts all pass (4) and (5) of
[NODAL_DOMAINS](NODAL_DOMAINS.md#1-finite-decisions-from-one-end)
with no previous zero. These are strict **finite-time** tests only.
Nothing is inferred about a singular cap at \(K=0\).

For each such \(L\), by continuity the finite tests persist when
\(g\) is increased slightly and \(D>0\) is sufficiently small.
The shots are then in the lower open set \(L_0\) of
[the nodal partition](NODAL_DOMAINS.md#2-two-open-sets-for-each-order).
Suppose \(A_0(L)\le9/25\). Start at the slightly increased \(g\).
At the other end choose \(g'<1\) close enough to 1 that all
sufficiently small \(D>0\) give escape. Indeed at the limiting
jet \(g=1,\ p=L,\ D=0\), one has \(G_x(0)=L>0,\ Q_x(0)=1\)
so the finite escape inequalities hold just inside, and persist.
The whole intervening compact \(g\)-interval lies strictly above
the graph, hence misses \(S_0\) for all sufficiently small fixed
\(D>0\) by §1. These paths satisfy \(0<K<32/729\) and the sign
is positive throughout for sufficiently small \(D\). This joins
\(L_0\) to \(H_0\) without meeting \(S_0\), a contradiction.

The ordering in §1 now gives the strip assertion for every order.
When \(g\ge1/3,\ p\ge2g(1-g)\) there, the affine candidate cannot
close. The positive-sign existence follows directly from §2.
In fact no \(D\) above the affine value can give a regular solution.
The [fixed-axis bound](FIXED_AXIS.md#2-locating-the-high-orders)
\(B(m(K))\ge g^2p\ge B(g)\) gives \(K\le k(g)\) by monotonicity
on \([1/3,1/2]\). But
\(K_{\rm aff}=4gp(1-g)(p-g)\ge k(g)\), by evaluating at
\(p=2g(1-g)\) and then increasing \(p\).

## 4. A necessary multiplicity for detached components

Fix an order and one detached component \(T\). At every fixed
\(0<g<1\) its slice is compact by §1. In the \((p,D)\) quadrant
this is a real analytic set with no interior, by finiteness on
the radial cuts. It is a finite graph with even valences, allowing
isolated points. This is the same planar argument using local
Weierstrass preparation and conjugate pairs as in
[the fixed-constant graph proof](COMPACTNESS.md#4-fixed-k-slices).
In particular a slice with any nonisolated point contains an
embedded circle, by following an edge in a finite even graph.

Use the diffeomorphism to coordinates \((\log J,\log p)\).
Every vertical line meeting the open bounded region inside that
circle has two distinct intersections with the circle, one on
each side of an interior point. The first coordinates of interior
points contain a nonempty open interval. For each corresponding
\(J\), §1 gives a third point in \(C_n\), and all three values of
\(K=Jgp^2\) differ. This argument applies even if the matching
equation has multiple zeros along the circle.

In particular it suffices for absence of detached components at an
order to establish both assertions below.

1. Every non-affine regular matching point has nonzero matching
   differential or an indefinite full Hessian of the matching angle.
2. There is no open set of \((g,J)\) with at least three distinct
   completed solutions per pair.

Indeed a component avoiding the excluded singular case has smooth
matching points. At any singular point with indefinite Hessian,
write the equation on small radial segments from that point and
divide by squared radius. The limiting quadratic form on the unit
sphere has a regular zero by taking a combination of eigenvectors
of opposite signs. The implicit function theorem gives arbitrarily
near smooth matching points, still in the same component by local
connectedness. A smooth two-dimensional patch has an open subpatch
where projection to \((g,J)\) has full rank, by the constant rank
theorem and finiteness of every fiber. Its fixed-\(g\) sections are
nonisolated. More directly, on the resulting open set of \((g,J)\)
there is a detached member on each cut. On a dense open subset
the parity on this component counts distinct intersections, hence
there must be at least two. The third is attached by §1. This
contradicts assertion 2.

## 5. Extending the cubic exclusion test to zero angular constant

An independent test is available using **only positive regular
profiles** even when the hypothetical detached component is
noncompact. We use the notation of [INTERIOR_SUPPORT](INTERIOR_SUPPORT.md),
normalizing the interval to \([0,1]\):
\[
 t=\log K,\quad U=\log(G^2P),\quad
 y=(U_L-2t/3,U_R-2t/3),\qquad k=(a,b)=(Q'(0),-Q'(1)).
\]
Write \(\theta\) for the matching angle, \(\Pi=(y,k)\), and
\(\mathcal C\) for the symmetric cubic of that proof. These
letters are local to this section.

**Theorem.** Every detached component \(T\) satisfies at least one
of the following alternatives.

1. At a point of \(T\), \(d\theta=0\) and the full Hessian is
   semidefinite, of either sign, allowing zero.
2. On an open patch of \(T\), \(d\theta\ne0\) and the restricted
   binary cubic has strictly negative discriminant. More precisely,
   for an open dense set of directions
   \[
     N=(n,m)\in S^3\subset\mathbb R^2\times\mathbb R^2,\qquad
     n_1+n_2>0 ,
   \]
   the objective \(N\cdot\Pi\) attains its maximum. At **every**
   maximizing profile, matching is smooth, and the tangent
   \(\eta\) with \(dy(\eta)=-m,\ dk(\eta)=n\) gives
   \(\mathcal C(\eta,\cdot,\cdot)\) negative definite.

The compact case was proved in [INTERIOR_SUPPORT, §5](INTERIOR_SUPPORT.md#5-the-full-cubic-and-an-exclusion-by-its-discriminant)
for both extreme values. Here the hemisphere restriction allows
one extreme value also for components approaching zero.

**Proof.** By the [boundary exclusions](SIMPLE_RAYS.md), all
zero-constant limits of \(T\) have two C ends. In particular,
at **both** axes in their unit inward coordinates, \(p,D\) stay
bounded above and away from zero as \(K\to0\). Otherwise there
would be a subsequence with a limiting end contradicting the
positive jets of [a C–C limit](DETACHED_CONNECTIVITY.md#1-the-cc-zero-set).
The quantities \(g,p,D\) defined with the appropriate slope
factors are invariant under the interval normalization. Thus
\[
      U_i=2t-\log(4p_iD_i^2),\qquad
      y_i=\tfrac43 t-\log(4p_iD_i^2),\quad i=L,R.
\]
Also \(0<a,b<1\). Consequently \(N\cdot\Pi\to-\infty\) as
\(K\to0\), uniformly on each compact set of directions in the
open hemisphere. Given a relatively compact open neighborhood
of directions there, compare with one fixed member of \(T\).
All maxima are attained on a common compact truncation
\(T_\delta=T\cap\{K\ge\delta\}\), strictly away from its lower
boundary, by fixed-order compactness and closedness of \(T\).
Choose \(\delta\) small enough that even \(K\le2\delta\)
is excluded from maximization throughout that neighborhood.

Suppose alternative 1 fails. For clarity, here is the adaptation
of the compact argument. The singular set in the truncation is
compact and is locally contained in a smooth curve, since its
Hessian has rank at least two. The ambient \(d\Pi\) has rank
at least two there by the endpoint identity for \(dy\). The unit
covectors killing that ambient differential at some singular
point form a closed set of measure zero. Locally they are covered
by a curve parameter and a circle angle, taking normals to two
independent columns. For directions outside this set no maximum
is singular. Indeed otherwise the nonzero ambient differential
of the objective gives a local coordinate. On the open half-ball
above the maximum the angle has no zero, since all nearby regular
matches belong to this component. Its fixed sign there contradicts
indefiniteness at a critical zero, by the quadratic expansion along
two directions in that half-ball.

Directions of contacting balls for the compact image
\(\Pi(T_\delta)\) are dense. For a target unit direction \(N\)
take a farthest point of this image from \(-R N\), then let
\(R\to\infty\). The outward contact normals tend to \(N\) by
boundedness. For a contact direction inside the neighborhood
and outside the closed exceptional set, all maximizing profiles
are smooth, interior to the truncation, and map to the same
contact point. If the ball radius is \(R_0\), twice differentiating
the squared-distance inequality along the surface gives
\[
 \mathcal C(\eta,v,v)\le-|d\Pi(v)|^2/R_0 .
\]
Here we used the Lagrangian immersion and curvature identity
(6)–(7) of INTERIOR_SUPPORT. They apply locally with no compactness
hypothesis. The right side is strictly negative for \(v\ne0\).
Smoothness and strict definiteness at all maxima are open conditions
by compactness of the same truncation and continuity at smooth points.
Since the initial neighborhood was arbitrary this proves the
open dense claim. The [binary discriminant calculation](INTERIOR_SUPPORT.md#binary-discriminant)
gives strict negativity there and on a neighborhood of any such
profile.

**Further necessary condition.** If alternative 1 fails, for every
\((c_1,c_2)\) with \(c_1+c_2\ne0\) some profile of \(T\) has a
regular first variation satisfying
\[
 \delta K=0,\quad \delta U_L=1/a,\quad\delta U_R=-1/b,
 \qquad(\delta a,\delta b)=(c_1,c_2).
\]
Indeed choose a maximum of \(\log(b/a)+c\cdot y\) for positive
sum, a minimum for negative sum. The log ratio is bounded because
the C–C limits have two simple axes. The same truncation argument
gives an interior extremum. Now apply the local smooth or singular
extremum argument of [INTERIOR_SUPPORT, §6](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes).
In particular the singular argument uses that absence of alternative
1 forces the ambient objective differential to vanish there. This
reasoning gives no such extremum for zero sum on a noncompact
component.

Neither the exclusion in §4 nor that in §5 has been checked on
the entire lower-order matching set. In particular the degree-one
projection in §1 allows additional pairs, and the compactness
used in §5 gives no numerical cutoff.

## 6. An entire fixed-warp diagram near \(g=1\)

Fix \(n\). There is \(g_n<1\) such that for every \(g_n<g<1\)
the full completed order at this prescribed first warp is one
analytic open arc parametrized by \(0<J<\infty\). Every member
is non-affine with negative left sign, and attached to Kerr.
On this arc \(p\) decreases strictly and \(D\) increases strictly.
The angular constant tends to zero at the two ends and has just
one stationary point, a nondegenerate maximum \(K_{\max,n}(g)\).
Thus at these fixed \(g,n\) the count at a positive level \(K\)
is \(2,1,0\) according as \(K\) is below, equal to or above
this maximum. There is a constant \(c_n>0\) such that
\[
 K_{\max,n}(g)\sim c_n(1-g)^{1+\sqrt5},\qquad
 J_{\max,n}(g)\longrightarrow2 .
\]
The maximum decreases strictly with \(g\). The restriction
\(g>g_n\) is existential and depends on order.

**Proof.** A sequence with \(g\to1\) at this fixed order must
have \(K\to0\) by compactness and the strict endpoint bound.
The list of §1 forces the constant half-line at the degenerating
first end. Thus all profiles for \(g\) close to 1 belong to the
single type-0 chart of [the large-ratio theorem](SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio).
In its parameters \(\epsilon>0,-1<\rho<1\), the jets satisfy
the **exact** identities
\[
 p=\frac{\epsilon(1-\rho)}{2\sqrt{2g}},\qquad
 D=\frac{\epsilon(1+\rho)}{2\sqrt{2g}},\qquad
 J=2\frac{1+\rho}{1-\rho},\qquad
 K=\tfrac14\epsilon^2(1-\rho^2).
\]
Indeed on the constant half-line \(Q=y+2y^2\), and the time of
[ADS_PASSAGE, §1](ADS_PASSAGE.md#the-regular-shooting-variables)
is \(\log(2y/(1+2y))\). Thus in (3) there the singular coefficient
is \(\sqrt2\,\delta p\) by its \(y^{-1/2}\) asymptotic. The
product identity gives \(\sqrt2\,\delta D\) for the other one.
Multiplying by \(\sqrt g\) as prescribed in (4) there gives the
displayed formulas.

Let \(\nu=(\sqrt5-1)/2\). The height satisfies
\[
          1-g=\epsilon^\nu(\lambda_n+o(1)),\qquad \lambda_n>0,
\]
uniformly **including two derivatives** of the error by
\(\partial_\rho,\epsilon\partial_\epsilon\) up to both closed
sides. Here the independence of \(\lambda_n\) from \(\rho\)
matters. To verify it, take the notation of
[ADS_PASSAGE, §4](ADS_PASSAGE.md#4-the-passage-estimate),
with fixed incoming cut \(S=M\), outgoing cut \(s=s_0\),
and \(\exp(-T)=M\epsilon/s_0\). By the simple exterior match
of SLOPE_ARCS, \(z_*\) at the outgoing cut tends to its fixed
negative exterior value \(z_n\) with the same derivative control.
By (17) and the explicit limiting variation preceding (18) there,
the incoming unstable coordinate satisfies
\[
   e^{\nu T}z(0)\longrightarrow
                 \frac{z_n Z_1(M)}{M^\nu c_+}.
\]
On the other hand this coordinate as an analytic function of
the incoming data has expansion
\[
   z(0)=Z_1(M)(g-1)+O((g-1)^2+\epsilon).
\]
The coefficient may depend on \(\rho\), but stays bounded away
from zero by (11) there, with \(c_+>0\) independent of \(\rho\).
Inversion therefore gives
\(\lambda_n=-z_n/(s_0^\nu c_+)\). The convergence just used
holds on the complex neighborhoods with bounded imaginary part
of \(T\) in the cited passage proof. Invert on smaller ones and
apply Cauchy there for the stated derivative control.

Hence \(g\) decreases strictly with \(\epsilon\) for all sufficiently
small \(\epsilon>0\), uniformly in \(\rho\). At fixed such upper
cutoff for \(\epsilon\), \(g\) stays uniformly below 1. By the
sequence argument at the start, shrinking the \(g\)-interval if
necessary, all profiles lie below this cutoff. Thus for each
prescribed \(g\) close enough to 1 there is exactly one
\(\epsilon(g,\rho)\) at every \(\rho\), with
\[
  \log\epsilon(g,\rho)
   =\nu^{-1}\log((1-g)/\lambda_n)+o(1)
\]
in the \(C^2\) norm in \(\rho\), by implicit differentiation.
This proves the claims for \(p,D,J\) and uniqueness. The left
sign is negative since \(p<g\), and attachment follows from §1.
The stationary condition on \(K\) is
\(\rho/(1-\rho^2)=\partial_\rho\log\epsilon(g,\rho)\).
The left side increases from negative to positive infinity with
derivative at least 1. The right side and its derivative tend
uniformly to zero. Thus there is exactly one transverse root
tending to zero, giving the asserted maximum with
\(c_n=\lambda_n^{-2/\nu}/4\) since \(2/\nu=1+\sqrt5\).
Strict decrease in \(g\) holds at each fixed interior \(\rho\),
hence also at the maximum.
