# Nested components and the degree of shooting from one axis

Work with ordered axes and \(\Lambda=-1,\ c=1\). Use the unit inward
slope at the first axis, located at \(x=0\). The three initial jet
coordinates of [the component analysis](ADS_COMPONENTS.md#6-which-components-contain-these-two-sectors)
are
\[
 g=G(0),\qquad p=P(0),\qquad
 D=G''(0)+2(1-g)(p-g)=K/(2gp).
\]
The ambient parameter space is the whole open positive octant
\(\mathcal A=\{g,p,D>0\}\), whether or not the initial germ closes.
Write
\[
 L=p/g,\qquad J=K/(gp^2)=2D/p .
\]
In this note \(L,J\) without arguments always refer to the **first**
axis. Thus a ray of fixed \(L,J\) really is a straight ray from the origin,
\[
              (g,p,D)=g(1,L,LJ/2),\qquad K=g^3 L^2 J. \tag{1}
\]

For \(n\ge0\), let \(S_n\) consist of the order-\(n\) non-affine
solutions together with the regular affine resonances of that order.
The order counts the interior zeros of \(W=G'''/G\), using the
corresponding normalized linear mode on the resonances.
Let \(C_n\) denote the connected component of \(S_n\) containing
the affine resonance curve.

**Theorem.**

1. Each \(C_n\) separates a neighborhood of the origin in
   \(\mathcal A\) from a neighborhood of infinity. The components
   are nested in their order. Every continuous path between the two
   neighborhoods must meet \(C_n\). For a finite list of orders
   the neighborhoods can be taken in common, and the first hits and
   the last hits are both strictly ordered by increasing \(n\).
2. Projection of \(S_n\) to the open \((L,J)\) quadrant is proper
   and finite-to-one. On **every** ray, \(C_n\) has an odd number
   of intersections counted with the local parity of section 2.
   Every other component has even count. On an open dense set of
   rays the counts are just the numbers of distinct intersections.
3. In the quadrant, the projected resonance is a proper embedded
   line dividing the quadrant into two domains. On each domain,
   one of the two signs of \(W(0)\) on \(C_n\) has odd count and
   the other has even count. The odd sign is negative in the
   domain containing \(L<1\), positive in the domain containing
   \((L,J)=(2,1/2)\). The same signs and parities hold when all
   components of \(S_n\) are included.

In particular any fixed positive pair \(L,J\) is realized by profiles
in the distinguished component of **every order**, and by non-affine
profiles there at all but at most one order. There are strictly
increasing sequences of corresponding \(g\)'s and \(K\)'s. These
statements concern varying \(K\). They give neither uniqueness on
a ray nor a proof that all components meet the affine family.

## 1. Local and global control of the sets

Each \(S_n\) is closed **in the octant**. Convergence of the three
coordinates there keeps \(K\) bounded away from zero. Apply
[fixed-order compactness](COMPACTNESS.md) to obtain smooth convergence
along a subsequence. The limiting count is unchanged, including at
an affine limit by the compactness of the normalized modes.
Near non-affine solutions the uniform endpoint boxes and a sufficiently
large common crossing in [the matching construction](MATCHING.md)
give a local analytic equation. Indeed \(K\) is in a compact
positive strip, so one test includes every complete profile nearby,
and the reconstruction from that test is continuous in the smooth
topology. Hence the count stays fixed on its zeros after shrinking
the neighborhood. No rank hypothesis on this analytic equation is
needed.

At an affine resonance [local bifurcation](BIFURCATION.md) gives a
single additional analytic sheet including the resonance curve,
and this sheet alone constitutes \(S_n\) locally. For this assertion
in the initial jet coordinates, fixed-order compactness and uniqueness
at the first axis ensure that every element of \(S_n\) sufficiently
near the jet is in the local smooth neighborhood used in the
bifurcation theorem. The local parameters \((t,\epsilon)\) there
give an embedding into the initial jets. In fact the unit-slope
\(W(0)\) is a positive analytic multiple of \(\epsilon\) under the
change of interval. On the affine locus the jets recover the
normalized profile analytically near every regular profile. One
can see this by continuing the linear \(G\) with slope
\(p-2g(1-g)\), obtaining the cubic \(Q\) from \(Q''=6G-2\) and
the unit initial slope, then solving for its next simple zero.
This recovers the tilt \(t\). Thus the parameter derivatives are
independent. The sheet and the affine family intersect transversely
in their shared curve.

Consequently \(S_n\) is locally a real analytic zero set. Its
components are relatively open by local connectedness of real
analytic sets, for example by local subanalytic triangulation. Each
component is therefore itself locally a real analytic zero set,
and is closed in \(\mathcal A\).

There are numbers \(0<d_n<B_n<\infty\) such that on \(S_n\)
\[
                       d_n<g+p+D<B_n. \tag{2}
\]
For positive \(K\) bounded away from zero this follows from
compactness. For \(K\to0\), normalize to the fixed interval and
use [the simple-end and rescaling analysis](ADS_COMPONENTS.md).
At an end whose slope stays positive the jets converge along a
subsequence. They cannot all vanish, since the three vanishing
inward jets of \(G\) would force the identically zero warp by the
regular jet equations, excluded there. At an end whose slope tends
to zero the rescaling by that slope gives convergence at the
unit-slope end. The three numbers \(g,p,D\) are invariant under
this change of scale when computed with the factors of the inward
slope in (18) of that analysis. The limiting warp is 1 or has
a zero of order one or two. In these cases respectively \(g,p,D\)
is nonzero in the limit. The same compactness statements apply to
the affine resonances, or one can use their explicit profiles.
This proves (2).

In particular inverse images of compact subsets of the quadrant
are compact by (1) and closedness. On any fixed ray the intersections
are isolated. Otherwise restriction of a local equation to the ray
gives an interval of zeros by analyticity. The points with a whole
relative neighborhood of zeros would then form a nonempty open
and closed subset of the ray, by the same argument at every limit
point. This contradicts (2). Compactness now gives finiteness.

## 2. Parity without a regularity assumption on the shooting map

Here are details of the degree argument to account for possible
singular profiles, multiple roots and changes of local equation.
Take a component \(C\) of \(S_n\). Under an analytic family of
paths \(H(t,y)\) in the octant, \(0\le t\le1\), consider intersections
with \(C\). Suppose the two path endpoints avoid \(C\). At fixed
\(y\) the intersection times are finite by the same one-variable
argument as in section 1. In particular, a path contained in \(C\)
on a subinterval is excluded by analytic continuation and the
endpoint condition.

Around one intersection time, restrict a local real analytic
equation for \(C\) to the family and apply Weierstrass preparation
in \(t\). On a sufficiently small time interval and parameter box,
the intersections are exactly the distinct real roots of a monic
polynomial with analytic coefficients in \(y\). Here all roots
of the polynomial stay in a small complex disk centered at the
original time, so no real root escapes the chosen interval.
Over the fraction field of the analytic parameter germs take
the square-free part of this polynomial. Off a proper analytic
exceptional set it specializes to a monic polynomial of fixed
degree with simple roots and the same distinct roots as the
original one. Indeed one may exclude the zeros of the denominators,
of its discriminant, and of the denominators in the divisibilities
in both directions between the original polynomial and a power of
its square-free part. Real roots of this polynomial have a fixed
parity, because nonreal roots occur in conjugate pairs.

Define the **local parity** as that generic parity. It is independent
of the equation for the same local zero set, by intersecting the
two open dense good sets of parameters. For simultaneous treatment
of finitely many intersection times take disjoint such intervals.
By closedness and compactness of the path segment no extra intersections
can occur outside them for nearby parameters. The sum of the local
parities is locally constant in the parameter. To see this even
at an exceptional parameter, compare the two finite covers of the
intersections on an open set of nearby parameters where both generic
counts apply. This also proves additivity under splitting an interval
at a point which is not a root. At a transverse intersection with
a smooth sheet the local parity is one by the implicit function
theorem.

We use this observation in two ways.

* In any one-parameter analytic homotopy of paths with endpoints
  avoiding \(C\), the generic parity is constant. In particular a
  path with a single transverse intersection cannot be deformed
  this way to a disjoint path.
* For (1), use the full two-parameter family of nearby rays, cutting
  them off uniformly inside the small and large regions of (2).
  The sum of the parities is constant throughout the quadrant.
  On an open dense subset of this quadrant it counts the number
  of distinct intersections modulo two. Indeed the local good
  sets above are open and dense in their neighborhoods. At such
  a parameter the distinct real roots vary as disjoint analytic
  graphs of the two parameters. Their individual parities are
  one even if the chosen matching equation vanishes to higher
  order all along a graph.

The same argument applies to \(S_n\) itself. This convention never
assigns multiplicity according to an arbitrary defining equation.

## 3. A transverse path and the order of the components

The path of homogeneous profiles
\[
 p=2g(1-g),\qquad D=2g(1-g)(1-2g),\qquad 0<g\le1/3
\]
meets \(S_n\) only at its homogeneous resonance. The final point
is merely an ambient jet with \(K=32/729\). The resonance is
transverse on the path, since in the affine coordinates of
[BIFURCATION.md](BIFURCATION.md) the path has \(t=0,\ b=1-3g\),
and the intersection with the additional sheet is the curve
\(b=b_n(t)\). The resonance values of \(g\) increase strictly
with \(n\). Continue from the final point by scaling the three
coordinates up together. All points of this continuation have
\(K\ge32/729\), so none is in any \(S_n\).

For a finite list of orders choose common bounds in (2) and a
compact segment of this extended path starting below the small
bound and ending above the large one. We can use an analytic
reference path with the same transverse intersections, in the
same order. Smooth the corner in a small ball disjoint from these
finitely many closed sets and approximate in \(C^1\) by polynomials,
for instance by uniformly approximating the derivative and
integrating. Transversality keeps one intersection near each chosen
resonance by strict monotonicity of a local defining function on
the path, and compactness outside those neighborhoods excludes
other intersections.

If a continuous path between the two regions avoided \(C_n\),
uniform polynomial approximation would give an analytic one
avoiding \(C_n\), preserving positivity and both endpoint
inequalities. Join it to the reference path by straight interpolation
in the octant. The two endpoint regions are convex, so the analytic
homotopy has endpoints disjoint from \(C_n\) at every stage.
This contradicts section 2. Thus \(C_n\) separates the two regions.

The same interpolation compares the degree of the reference path
with a generic ray. Indeed choose a ray in the open dense set
where intersections are disjoint analytic graphs. In the coordinates
\((g,L,J)\) the ray crosses each graph transversely. In the homotopy
the generic count near that end is therefore its actual count.
This gives odd degree for \(C_n\), even degree for every other
component, since each misses the reference path, and odd degree
for \(S_n\). Local constancy as above extends these degrees to
all rays in the stated parity convention.

For \(i<j\) the connected sets \(C_i,C_j\) are disjoint, including
their affine points by simplicity of the mode spectrum. The
reference path shows that \(C_j\) lies in the component of
\(\mathcal A\setminus C_i\) containing the large region, and
\(C_i\) lies in the component of \(\mathcal A\setminus C_j\)
containing the small region. Separation therefore orders both the
first and last intersection times on every path as claimed.
In particular on any fixed ray the smallest and largest values of
\(g\) on \(C_n\) strictly increase with \(n\). Each sequence has
a finite positive limit since \(0<g<1\). These two limits need
not be assumed equal.

## 4. The two signs on a ray

The regular initial mode equation gives
\[
 W(0)=-\frac{10}{3}G''(0)
 =\frac{10g}{3}\left[2(1-g)(L-1)-\frac{LJ}{2}\right].
\]
For \(0<g<1\) this can vanish only for \(L>1\), and then at the
unique candidate
\[
                    g_{\rm aff}=1-\frac{LJ}{4(L-1)} . \tag{3}
\]
Vanishing on a regular profile is equivalent to being affine by
uniqueness of the regular mode. It follows that the projected
resonance curve is injective, and its parametrization by \(t\)
is an immersion by (3) and the analytic recovery of \(t\) from
the affine jets. It is proper by section 1, since the resonance
locus is closed in \(S_n\) and its parametrization has continuous
inverse. Thus it is a proper embedded copy of the real line in
the open quadrant. Its complement has two connected components,
as follows by identifying the quadrant with the plane and applying
the Jordan curve theorem after one-point compactification.

Away from this projected curve sign is locally constant at all
the roots on \(S_n\), so the parity calculation works separately
on each sign. For \(L<1\) only the negative sign is possible.
At \(L=2,\ J=1/2\), (3) gives \(g_{\rm aff}=3/4\), whereas
\(K=2g^3<32/729\) forces \(g<3/4\), so only the positive sign
is possible. Since the total degree is odd, these two test sets
lie in different components of the complement. This proves the
claimed sign rule, for \(C_n\) and for \(S_n\). For each other
individual component, sign is constant everywhere and its degree
is even by section 3.

Finally a fixed ray meets at most one affine profile by (3), and
an affine resonance has just one order. The increasing first hits
from section 3 therefore give non-affine profiles at all but at
most one order, at the prescribed \(L,J\), with increasing \(K\)
by (1).
