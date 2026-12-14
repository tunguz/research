# Detecting detached high-order components at fixed angular levels

Use the normalized negative-Λ problem with axes ordered. Fix the sign
\(\xi\) of \(G'''/G\) at the left end, and call a non-affine
component **detached** if its closure misses Kerr. The order \(n\)
counts the interior zeros of this mode. Both the order and sign are
locally constant off Kerr.

A potential difficulty with counts at fixed \(K\) is that a detached
component might only occur inside a moving interval converging to a
single level from one side. We rule this out for all sufficiently
high orders. The useful extra fact is strict nesting of the enclosed
regions as the order increases.

## A finite set of levels

Take a closed band \(J=[K_1,K_2]\) in \(0<K<K_*=32/729\), with
the lower end strictly inside the [small positive strip](TAIL_FACES.md)
and the upper end strictly inside the [upper disk strip](NEAR_EXTREMAL.md).
One may also use the high-order extension of the latter in
[the transition analysis, §9](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion).
All statements here concern sufficiently large orders. Let \(E\)
be the finite exceptional set on this band from
[the band theorem, §4](TAIL_BANDS.md#4-location-of-all-critical-values-on-the-band).
Take \(T\) to consist of **every level in \(E\)** together with
one interior sample in each interval of \(J\setminus E\). All these
choices are independent of \(n\).

**Theorem.** At all sufficiently high orders the following hold.

1. **Every detached component meets a regular fiber at some \(t\in T\).**
   There it contains at least one entire additional circle disjoint
   from the distinguished circle through the resonances.
2. In the positive extreme of the log slope ratio, the detached
   components of sign \(\xi\) can be labeled consistently from one
   order to the next. Each label has a strictly nested sequence of
   closed angular intervals, either strictly expanding throughout or
   strictly contracting throughout. Both endpoints converge exponentially
   to levels in \(E\). If both limits are \(e\), the intervals shrink
   **across** \(e\) and the component meets \(K=e\) at every large
   order. In this case the limiting shots all satisfy the full
   stationary condition \(f=df=0\) of the normalized analytic test.
3. Write \(D_\xi\) for the number of those labels and \(m_\xi(t)\)
   for the [stabilized number of additional circles](TAIL_STABILIZATION.md)
   of sign \(\xi\) at the positive extreme. Then
   \[
      D_\xi\le \sum_{t\in T}m_\xi(t),\qquad
      \#\{\text{ordered components of sign }\xi\text{ at order }n\}
         =1+D_\xi+D_{(-1)^{n+1}\xi}.
   \]
   The \(1\) is the unique component of this sign meeting Kerr in
   closure. In particular, if both extra-circle counts vanish on
   \(T\), both signed loci are connected at every sufficiently high
   order, even if there are topology changes in the moving windows.

This is a reduction of the question to fixed levels. It does not
evaluate the integers \(m_\xi\) or settle connectivity at every
order. Extra circles alone do not prove detachment. Section 4 gives
the precise incidence test needed if they occur. The argument uses
the written results and interval certificates cited here and is
outside Lean.

## 1. Identifying the closed surfaces

Use the [positive extreme and two rectangles](TAIL_BANDS.md#3-total-smoothness-and-topology)
on \(J\). This extreme is the region near the large positive end
of \(r=\log(k_R/k_L)\), truncated by the fixed analytic cut \(R=w\).
Its two cut edges run between the two end levels. At either end
level the full fiber is one regular circle. The positive extreme
there is just one interval containing the affine point, with two
cut endpoints. Thus all boundary edges of this extreme and its
affine arc belong to the same component.

Upon removing Kerr, the two rectangles are connected per sign and
each reaches a fiber at \(K_1\). Every point there is attached,
as are all points below \(K_1\) or above \(K_2\) by the strip
theorems. A point on the component containing the affine arc has
a path in that component to the arc. Stop at its first affine
contact to see attachment while keeping the sign. The remaining
components of the positive extreme are smooth compact connected
surfaces without boundary, off the cut, affine arc and both end
levels. They are open and closed in the full order space since
the cut is the only gluing to the rectangles and these surfaces
lie in the interior of the band. They are detached. The reflected
extreme supplies one reflected copy of each. This also follows
from [the band topology calculation](ADS_BAND_TOPOLOGY.md).
There are no other possibilities.

## 2. A monotone deformation between consecutive orders

For the positive extreme use the common open boxes in
\((K,A)\in\mathbb R^3,\ A=(\log G_L,\log P_L)\), from the
[normalized test](TRANSITION_DIAGRAM.md#2-a-normalized-analytic-test).
The retained set has \(K\in J,\ R\ge w\). Write the exact equations
at orders \(n,n+1\) as
\[
       f=g_j,\qquad
       g_j(K,A)=e^{-(j+1)d(K)} b_j(K,A),\qquad j=n,n+1.
\]
Here \(d>0\) on the compact band, \(f\) is analytic and
\(b_j\to1\) in \(C^1\). In particular \(0<g_{n+1}<g_n\)
uniformly for all sufficiently large \(n\), since
\(g_{n+1}/g_n=e^{-d}b_{n+1}/b_n\). This comparison is at the
**same point** in the common three-dimensional space.

Put \(g_u=(1-u)g_n+u g_{n+1}\) for \(0\le u\le1\), with
\(F_u=f-g_u\). The notation \(g_u\) in this interpolation refers
to the real parameter \(u\). At a zero,
\[
  \|d g_u\|\le C(n+1)g_u,\qquad
  \|df\|\ge c f^\theta,\qquad 0<\theta<1 .
\]
The second bound is the analytic gradient inequality used in
[the band deformation](TAIL_BANDS.md#3-total-smoothness-and-topology).
It is uniform near all relevant limiting zeros. The same argument
there applies on the faces and their intersections, and the affine
arc remains transverse. Indeed \(g_u\) is positive and exponentially
small, so the compactness observation for \(f=0\) approached by
\(f>0\) keeps all zeros inside the boxes, and
\((n+1)g_u^{1-\theta}\to0\) uniformly. Hence the interpolated
surfaces form a smooth family with faces and sign marks preserved.
In particular closed components correspond bijectively and keep
their signs even between consecutive orders of different parities.

On a closed component take the normal velocity
\[
       V_u=-\frac{g_n-g_{n+1}}{\|\nabla F_u\|^2}\,\nabla F_u .
\]
This lifts increasing \(u\), by differentiation of \(F_u=0\).
Its norm is bounded by \(C g_u^{1-\theta}\le C'e^{-c'n}\),
using also a uniform positive lower bound on \(g_{n+1}/g_n\).
Thus each family of labeled surfaces converges in the Hausdorff
metric at exponential speed to a nonempty compact connected set
in \(f=0\). The coordinate maps from the first surface converge
uniformly by summability of the speeds, and their limit has this
set as its image.

## 3. Nesting and detection

Each labeled closed surface is embedded in \(\mathbb R^3\).
It separates a bounded and an unbounded side. The continuous
nonvanishing normal \(V_u\) points either strictly out of the
bounded side everywhere or strictly into it everywhere, by
connectedness. This choice persists along the family and at the
join to the next interpolation since both velocities there are
positive multiples of \(-\nabla(f-g_{n+1})\).

The closures of the bounded regions therefore nest strictly.
In detail, on a short parameter interval the next surface is a
normal graph in a tubular neighborhood of the current one with
strictly signed displacement. Its bounded side contains the
previous closure in the outward case, and its closure is contained
in the previous bounded side in the inward case. Compactness
allows a finite subdivision on each unit interpolation. The
bounded regions need not stay in the analytic boxes for this
argument. Only their boundary surfaces are deformed there.

The \(K\) coordinate has its maximum and minimum on the boundary
of each such region, since it is a nonconstant linear coordinate
on the ambient space. The image of the connected boundary is
the entire closed interval between these two values. Strict
nesting of the bodies gives strict nesting at **both** ends
of the intervals. Their endpoint limits are in \(E\), since each
endpoint is a critical value on the exact order surface and the
band theorem places every such value exponentially close to \(E\).

If the two limits differ, a selected sample between them lies in
the interval for every sufficiently large \(n\). If they agree,
only inward nesting is possible. The common limit \(e\in E\) then
lies strictly inside every interval of this family. In this case
the intersection of the nested closed bodies is nonempty and
contained in \(K=e\). Every limiting surface point is in this
intersection, and conversely every point of the intersection is
arbitrarily close to the boundaries by the shrinking \(K\)-width.
Every point of the intersection is therefore a zero of \(f\).

### Exact criterion for collapse

A collapsing label exists in the positive extreme **if and only if**
there is a nonempty compact connected set \(Z\) at a single level
\(K=e\), off the affine locus and in the interior of the retained
region, with an open neighborhood \(V\) satisfying
\[
                    f|_Z=0,\qquad f>0\quad\text{on } V\setminus Z.
\]
In particular this concerns the sign of the normalized test,
which is positive on the side used for the order surfaces.

For necessity take \(Z\) to be the nested intersection just obtained.
At a point of \(Z\) take any straight line through it whose direction
has a nonzero \(K\) component. That point is strictly inside every
late body, by strict nesting. The two extreme points of the line
in each such body are distinct and lie on its boundary. Both converge
to the point of \(Z\) by the shrinking angular width. Along the short
segment between them, Rolle's theorem gives a zero of the directional
derivative of \(f-g_n\). Since \(g_n\to0\) in \(C^1\), the directional
derivative of \(f\) vanishes at the limit. Three independent such
directions give \(df=0\). The argument takes place inside the common
analytic neighborhood of the limiting shots. Full stationarity
excludes the affine arc and cut by transversality. The limiting set
stays away from both end levels by the two strip theorems, which
give an open collar at each end containing no detached profiles.
Thus \(Z\) is in the retained interior.

Take a small open neighborhood of \(Z\) inside one late bounded
body and the retained interior. Each point of this neighborhood
outside \(Z\) eventually leaves the shrinking bodies. During the
continuous deformation it must meet an interpolated boundary,
where \(f=g_u>0\). This proves necessity. In particular both
endpoint windows in the [scale theorem](TRANSITION_DIAGRAM.md#3-a-finite-list-of-powers-and-coefficients)
must have powers \(r>1\) for a collapsing family.

Conversely, restrict to a smaller open neighborhood of \(Z\) with
compact closure in \(V\) and in the retained interior off the affine
locus. On its boundary \(f\) has a strictly positive minimum. For
all sufficiently large orders \(f-g_n\) is positive there and
negative on \(Z\). Its zero set inside is nonempty by following a
segment from \(Z\) to the first exit. It is a union of closed
components, since none can reach the neighborhood boundary.
Every limit in this closure is in \(Z\). There are only finitely
many labels, so one occurs here for infinitely many orders and
both its endpoint limits must be \(e\). This proves sufficiency.

### Counting labels

There are finitely many labels by compactness and smoothness.
Every level in \(T\) is regular for all sufficiently large orders
by the fixed-slice estimate, including levels in \(E\).
The intersection with a detached surface is therefore a nonempty
union of circles whenever the chosen level meets its projection.
Counting one of those circles for each label proves the bound in
part 3. Reflection changes the sign by \((-1)^{n+1}\). The
[unique attached component per sign](lean/CatalogCounts.lean)
then gives the asserted total.

## 4. An incidence test if some extra circles persist

One fixed analytic model suffices. In the same retained region take
\(S=\{f=s\}\) for a sufficiently small constant \(s>0\).
Mark its boundary and the sections \(K=t\) for every \(t\in T\).
The band interpolation to the constant level preserves these
marked sections simultaneously. Indeed the same gradient estimate
applies separately on the finitely many fixed planes and at their
cuts, and the lifts may be chosen tangent to each. Use small
disjoint neighborhoods of the interior marked planes when gluing
the lifts. The affine arc and signs are preserved as in §2.

Let \(C_\xi\) be the union of the extra circles of sign \(\xi\)
in these marked sections. The interval through the affine point is
omitted. There is an exact formula over \(\mathbb Q\),
\[
 D_\xi=\operatorname{rank}\big[
       H_0(C_\xi)\longrightarrow H_0(S,\partial S)\big].
\]
Indeed the target has one basis vector per closed component since
every component with boundary is killed. A marked circle contributes
that vector if it lies on a closed component, and contributes zero
otherwise. Detection gives a circle for every closed component,
and distinct closed components contribute independent vectors.
This identifies what must still be checked to distinguish an
additional circle on the attached surface from an actual detached
family. The [subsequent evaluation](FULL_PROJECTION.md#2-from-transversality-to-uniqueness)
gives \(m_\pm=0\) at every fixed level. There are therefore no
additional circles at the finitely many marked levels for all
sufficiently high orders, so both \(D_\xi\) vanish. This is
another proof of eventual signed connectivity, independent of the
uniform critical-point argument once the fixed-level counts are known.
