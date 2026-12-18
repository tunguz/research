# Connected families with two vanishing endpoint warp values

Consider the zero-angular-constant limit of the normalized negative-Λ
problem. A **C end** means a simple axis of \(Q\) where both \(G\) and
\(P\) have simple zeros and \(L=P/G>0\) extends through the end. We
consider two such ends, denoted C–C, and keep their order. Write \(n\)
for the number of interior zeros of \(W=G'''/G\), \(\eta\) for its left
sign, \(k_L,k_R>0\) for the inward slopes of \(Q\), and
\(r=\log(k_R/k_L)\). Use the regular analytic scalar jets of
[the compactness theorem](ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes).
The limits here have \(K=0\). The geometries in the original negative-Λ
problem have \(K>0\).

## Results

The allowed pairs are \(n=1,\ \eta=+\) and every \(n\ge2\) with either
sign. For **each** allowed pair the following hold.

1. The C–C locus has exactly one component with unbounded \(r\). It has
   two ends and attains **every** real \(r\). There are at most finitely
   many other components. Each is a compact finite graph, possibly a
   single point. At generic \(r\) the first component contributes an odd
   number of solutions, and each other component an even number.
2. For **each bounded interval of log ratios** and every sufficiently small
   positive \(K\), the corresponding C–C part of the positive fiber has
   a connected family realizing the whole interval on the Kerr-attached
   component of that sign. There is a connected set of its limits
   realizing the interval in the two-ended C–C component. A detached
   component can contribute only even counts at generic \(r\) in this
   part of the positive fiber.
3. At every odd order with the indicated sign, the two-ended component
   contains a reflection-symmetric solution that is a limit of attached
   solutions. There are finitely many symmetric C–C solutions. On the
   two-ended component their half-valences sum to an odd integer.
4. If detached positive components of this order and sign approach a
   C–C limit, then the C–C problem must have either a nontransverse
   match or a **compact regular circle**. The latter forces pairs of
   distinct C–C solutions with coincident slope ratio and endpoint
   invariants, specified in §5. In particular it would suffice to prove
   transversality in one radial direction at every C–C match to rule out
   this way of approaching zero.
5. **At every sufficiently high order the C–C graph of each sign is
   one smooth line.** Every member lifts to attached positive solutions.
   The count is exactly one per sign except possibly when \(|r|\)
   is within a fixed constant of \(2\pi(n+1)/\sqrt{15}\). At odd
   orders there is exactly one symmetric C–C member per sign.
6. At high orders there are **uniform bounds** on both the number of
   critical points of \(r\) and the number of C–C solutions at any
   given \(r\). Inside the remaining strip a single real analytic
   function per incoming sign gives the eventual counts for fixed
   offsets outside a finite exceptional set.
7. For **positive \(K\)** sufficiently small and high orders the full
   order circle has uniformly bounded ratio multiplicities and
   critical point counts. There are at least ten ratio critical
   points, including local minima of both signs at \(r>0\).
   Four analytic functions give exact signed counts in the middle strip outside
   \(O(K+e^{-cn})\) neighborhoods of finitely many limiting offsets.

**Update on items 5–7.** The [completed derivative signs](research/detached/general/ends.md#3-consequences-for-counts-at-prescribed-slope-ratio)
remove the exception in item 5. At every sufficiently high order
the C–C line has one profile per sign for every real \(r\), with
no critical point of the ratio. In the positive-\(K\) middle strip
the C rows each contribute one solution and B has exactly one
minimum. Row A requires separate analysis.

These statements use the [exterior uniqueness certificate](EXTERIOR_COUNT.md)
and the [large-ratio theorem](SLOPE_ARCS.md). They are independent of
the finite-order calculation for A–C and B–C. Sections 6–8 also use the
[face certificate](TAIL_FACES.md) and [connection certificate](TAIL_CONNECTION.md).
The high-order cutoff and bounds are existential. The possibility of
additional C–C components at lower orders and of detached families in
the positive interior remains open. The [symbolic checks](verify_detached_connectivity.py)
cover identities used below. The compactness and topology arguments
are written proofs.

## 1. The C–C zero set

In unit inward slope at either axis use the two positive jets
\[
 p=G_y(0),\qquad D=G_{yy}(0)+2p,\qquad
 \lambda=D/(2p)=L(0).
\]
Here \(y\) is inward volume distance in this normalization. In arbitrary
slope \(k\), use \(kG_y(0)\) and \(k^2G_{yy}(0)+2p\). In particular \(p\)
is a jet, distinct from the vanishing value of \(P\) on this face.
The [interlacing argument](SIMPLE_ENDS.md) excludes order zero and
negative order one. It gives
\[
 \eta=\operatorname{sgn}(1-\lambda_L),\qquad
 \eta_R=(-1)^{n+1}\eta=\operatorname{sgn}(1-\lambda_R).
\]
In particular neither endpoint value of \(L\) equals one.

Use the intrinsic volume coordinate
\(x=Q_x-\tfrac32 Q(\log(GP))_x\), obtained by translation since
\(J=0\). Set \(R=Q_x,\ z=Q(\log L)_x/2,\ \ell=\log L\). Thus \(z\) is
the variable called \(d\) in [the interlacing proof](SIMPLE_ENDS.md).
The endpoints are \(-2k_L,2k_R\) by the simple zeros. In particular
\[
 T=2(k_L+k_R),\qquad
 \frac1T\int G\,dx=\frac14,\qquad \int L\,dx=T .
 \tag{1}
\]
These follow from \(Q_{xx}=6G-2,\ z_x=1-L\) and \(z=0\) at either end.

At the section \(x=0\) scale to \(Q(0)=1\). The three coordinates
\((R,z,\ell)\) there determine the state since
\[
 A=Q(\log G)_x=(R-x)/3-z,\qquad
 6G=4-e^\ell+\tfrac23 R^2-Rz-z^2 \quad(x=0,\ Q=1).
 \tag{2}
\]
The second equality is the energy constraint. Right shooting uses the
same orientation at the cut, reversing \(R,z\) from the inward
coordinates. Each cap gives a local real analytic surface in this
three-dimensional section. To see the rank, start from the unit-slope
jet data, continue to the intrinsic cut and perform the scaling.
An infinitesimal variation killing all three section coordinates kills
the Cauchy data there by (2), hence the entire normalized interior
solution by ordinary uniqueness. The zero of \(Q\) at the original
axis is simple, so its position and slope have zero variation as
well. By regular dependence in the axis jets this kills both jet
variations. The same argument gives uniqueness from either cap or
from the section state. In particular local matching is a scalar
analytic equation in the two left jets, including at a tangency.

For later use one can keep \(K\) as an extra coordinate. At each
end recover \(g=G(0)=K/(2pD)\) in inward coordinates from the full
jets \(p=G_y(0)+2g(1-g)\), \(D=G_{yy}(0)+2(1-g)(p-g)\) in unit slope.
The section condition \(X=Q_x-\tfrac32 Q(\log(GP))_x=0\) remains
transverse locally since \(X'=1-\tfrac32 J=1\) on the reference
interior. Use \(Q=1\) there. The constraint solves for \(G\) by
(2) and the implicit function theorem, because the additional
term \(J=K/(G^3L^2)\) vanishes identically at \(K=0\) as a function
of the section states. This gives a scalar analytic residual
\(F(K,p,\lambda)\) near each such match. Here \(\lambda=D/(2p)\)
is used as a jet coordinate also for \(K>0\). It equals the limiting
value of \(L\) only at \(K=0\).

Nearby zeros with \(K>0\) are genuine positive matches. Both \(g\)'s
become positive and the inward derivatives of \(G\) stay positive
at the ends. Simple zeros and interior positivity of \(Q\) persist.
An interior zero of \(P\) would imply \(K=-GQ(P')^2\le0\) by the
expanded constant formula. Order and sign persist by regular
convergence of the mode and simplicity of its zeros.

## 2. Compactness and the two ends of the zero set

We give the details allowing **boundary solutions themselves** in
the compactness and end argument. This avoids assuming in advance
that all these solutions lift to \(K>0\).

Normalize on a fixed volume interval. Then \(k_L+k_R=T/2\) and
\(0<G<1\). The proof of [compactness through a simple end](ADS_COMPONENTS.md#1-the-interior-and-simple-ends)
applies directly with \(J=0\). In detail, the mode and its finite
zero count give uniform bounds on the number of monotonicity
intervals of \(G\). The bounded second derivative of \(Q\) gives
\(C^1\) compactness of \(Q\). A zero interval of its limit would
give local convergence to \(G=1/3\) on a subinterval and a
positive limiting Liouville potential over arbitrarily long proper
distance, impossible at fixed order. On positive intervals the
energy bounds give smooth local convergence. The integrals in (1)
bound \(L\) and \(G\), and the smooth convergence at a simple end
uses only the equations of \(Y=G_{xx}\) and \(W\). The argument
excluding pinching uses the weighted monotonicity of
\((2\log G+\log P)_x\) in the interior and the limiting end
equations. These hold unchanged for the C–C sequence, since the
fields are positive in the open interval. This gives a positive
interior and the [same alternatives for the ends](ADS_COMPONENTS.md#2-the-possible-limits).

When \(r\) stays bounded both ends are simple. The alternatives
with \(L=0\) in the interior have mean \(1/6\) or \(1/5\), excluded
by (1). Thus \(L>0\) in the interior. The two limiting endpoint
warp values remain zero, forcing C at each end by the jet table.
The limit cannot be affine since a positive affine function cannot
vanish at both ends. Smooth convergence through the ends therefore
preserves the order and sign. This proves compactness on every
closed bounded \(r\)-interval.

Suppose now \(r\to+\infty\). The left slope tends to zero and
the right end stays simple. The [unit-slope rescaling and intermediate
rescaling](ADS_COMPONENTS.md#7-the-end-rescaling-and-a-second-finiteness-theorem)
again apply directly. The rescaled bounds needed there are the
energy bound in the interior, the finite mode count, and local
bounds on integrals of \(L,J\). The last bounds follow by integrating
the fluxes with \(J=0\) and using the finite end fluxes, also at
a C axis. The exclusion of pinching and the translation argument
at infinity are interior arguments. In particular \(G\to1\) at
infinity on the unit-slope limit, and \(L=0\) along that limit.
On intermediate scales the limit is \(G=1,\ Q=2y^2\). At the
unit-slope axis we still have \(g=0\), excluding the constant
half-line. Smooth jet convergence and the
[zero transfer through the negative potential region](ADS_COMPONENTS.md#8-the-node-count-at-a-degenerating-end)
give only
\[
\begin{array}{c|c|c|c}
 \eta & \alpha & \text{left surviving jet} &\text{exterior order}\\ \hline
 +&1 &p& n-1\\
 -&2 &D& n-2 .
\end{array} \tag{3}
\]
Indeed the half-line has respectively zero or one internal
mode zero and the intervening piece adds one. These solutions
use the unique half-line of each indicated type and the unique
exterior at the indicated order. In particular
\(\lambda_L\to0\) in the first row and \(\lambda_L\to\infty\)
in the second.

The [passage coordinates](ADS_PASSAGE.md#the-regular-shooting-variables)
use the two small jets as positive multiples of
\(\epsilon(1\pm\rho)\), with a common smooth positive adjustment
depending on the surviving jet. The C condition here sets \(g=0\),
so we are on one **closed side**, \(\rho=1\) or \(-1\). To see that
the [coverage argument](ADS_PASSAGE.md#coverage-of-the-local-description)
still applies, the analytic incoming cut extends to both sides
by the same formula for \(L/\epsilon\) at fixed positive inward
distance. Between the cuts \(L>0,\ K/L^2=0\). Failure of the
small-passage bounds would give a violating point on a bounded
incoming segment, an intermediate scale, or a fixed outgoing
segment. Each is excluded by the convergences above and the
closed-side incoming estimates. The passage uniqueness and the
exterior implicit equation therefore cover every such sequence.

Conversely, [the simple exterior root and scale relation](SLOPE_ARCS.md#2-the-complete-set-in-the-region-of-large-ratio)
give exactly one solution on this closed side for every sufficiently
large \(r\), since \(r=-\log\epsilon+\log\beta_{n-\alpha}+o(1)\)
with the corresponding logarithmic derivative estimate. Existence
on the side also follows by taking \(\rho\) to that endpoint with
\(r\) fixed in this chart. In this limit \(\epsilon\) stays positive,
the left \(p,D\) are positive, and the right \(p,D\) stay positive
near the simple exterior jet. Compactness through both simple ends
for the approximating positive solutions gives the required C–C
solution. The chart is transverse to the level of \(r\), and
matching in the boundary face is transverse by the same implicit
equation in the outgoing variable. The change from the surviving
jet to this variable is regular for \(\epsilon>0\) by the incoming
inverse in the passage proof. Reflection gives the unique other
end \(r\to-\infty\), with \(\eta_R\) in place of \(\eta\).

## 3. Graph, radial parity and reflection

Project into the left \((p,\lambda)\) plane with \(p>0\) and
\(\operatorname{sgn}(1-\lambda)=\eta,\ \lambda>0\). This strip has
one exceptional point \(E=(p_e,\lambda_e)\), the simple cap of
the exterior obtained at \(r\to-\infty\). It belongs to the strip
by the sign and the nonzero mode at the surviving end. It cannot
be a finite match, since its solution from that axis reaches a
degenerate opposite end. By §2 the projected locus is closed in the
punctured strip. There it has the local analytic equation of §1
with no extra accumulation from distant charts. This last assertion
uses compactness on bounded \(r\)-intervals and uniqueness from the
first cap.

The local equation cannot vanish on an open set. Otherwise the
points where the projected locus has interior would form a
nonempty open and closed subset of the punctured strip by analyticity.
This is impossible because the strip is connected after deleting one
point, while \(p\) is bounded above on the locus by §2. The same
argument on each ray of fixed \(\lambda\ne\lambda_e\) shows that
the intersections are isolated and hence finite. Indeed the only
possible noncompact limits are the two ends just located.

The [local Weierstrass argument](COMPACTNESS.md#4-fixed-k-slices)
now gives a graph of even valences, allowing isolated points.
Cut at \(r=\pm R_0\) sufficiently far in the two tails. The graph
between the cuts is compact and finite, and has just two
odd-valence vertices, the cuts themselves. They lie on a common
component by the degree sum formula. Restoring the tails gives
one two-ended component, and all others are compact. Each compact
component containing an edge contains a cycle.

The following parity rules concern counts of distinct solutions away
from exceptional projection values.

* For \(r\) the two-ended component has odd count, and each compact
  component even count. There are only finitely many exceptional
  \(r\)'s. On the compact piece this follows from analytic
  parametrization of the finitely many arcs, including at their ends
  by the local analytic curve theorem. Equivalently use the restricted
  analytic charts and monotone decomposition. Subdivide at projection
  extrema and singular vertices, including any constant edges. At a
  generic cut the sum of degrees on one side gives the claimed parity.
  At a nongeneric level one may instead assign each connected piece of
  the level the parity of the incident half-edges leaving toward smaller
  \(r\). This agrees with the parity toward larger \(r\) by the same
  degree sum.
* For generic \(\lambda_L\ne\lambda_e\) the two-ended count is odd on the open interval
  joining \(\lambda_e\) to \(0\) for positive sign or to \(+\infty\)
  for negative sign. It is even elsewhere in this generic range.
  Each compact component contributes even count. Genericity is local off
  \(\lambda_e\), using compactness above closed intervals inside the
  sign range avoiding that value. This follows by cutting off the tails
  beyond all preimages of the chosen interval and applying the same
  argument. Every value strictly between the limiting values is
  attained on the two-ended component.

Reflection preserves the sign for odd \(n\) and exchanges signs
for even \(n\). For an odd order, the fixed points on the full
C–C graph are finite. Indeed at \(x=0,\ Q=1\) they are exactly
\(R=z=0\) by uniqueness. Such data have \(0<L(0)<4\) by (2),
where \(0\) now denotes the intrinsic center. At \(L(0)=1\) the
solution stays at \(L=1\), which is impossible. For a fixed order
and sign, the possible values of \(L(0)\) are compact by \(r=0\).
They are locally analytic zero sets on the center line by the
cap immersion and uniqueness. On either side of one an accumulation
would give an interval of solutions by the identity theorem, then
the whole corresponding open interval, contradicting compactness.
In fact the center values must satisfy
\[
 \operatorname{sgn}\big(L(0)-1\big)=(-1)^{(n-1)/2}\eta .
\]
The flux \(z\) starts with sign \(\eta\), has \(n\) simple interior
zeros by interlacing, and is odd. Its sign just before the middle
zero is the sign of \(L(0)-1\), since \(z_x=1-L\).

In the reflection quotient each such fixed vertex has exactly
half its original valence. A preserved incident half-edge would be
fixed pointwise near the vertex, since an increasing involution of
an interval is the identity. This contradicts finiteness. Nonfixed
vertices keep their valence. The two cut ends of the two-ended
component contribute one vertex of valence one in the quotient.
The sum of the half-valences at the fixed vertices is therefore
odd. On each invariant compact component it is even. Reflection
pairs any remaining components.

## 4. Which parts arise on positive attached components?

Fix \(R_0\) sufficiently large as in §3 and work in
\(|r|\le R_0\). For \(K>0\) sufficiently small, select the C–C part
by
\[
               g_L<\sqrt{K/2},\qquad g_R<\sqrt{K/2}. \tag{4}
\]
For the allowed signs and orders, the exceptional two profiles
with interior \(L=0\) are impossible in a small-\(K\) limit by
their orders and signs. Thus each limiting simple end is A, B
or C. In A or B, \(g\) has a positive limit, and in C,
\(g=K/(2pD)=O(K)\). No equality in (4) is possible for all
sufficiently small \(K>0\), by compactness. Consequently the
selected part is both open and closed in the truncated fiber.
It contains neither Kerr attachment, since the two limiting
affine endpoints have types A and C.

At \(r=R_0\) the [large-ratio list](SLOPE_ARCS.md#1-branches-and-transitions)
has exactly one point selected by (4). For the positive sign this
is the C end of arc 1, and for the negative sign the C end of
arc 2. The right jet is of C type in the limit in either case.
The other cut has exactly one such point by reflection. The cuts
are transverse by the strict small-\(K\) inequalities in the
large-ratio chart. Both selected points are on the attached
component by [the crossing argument](SLOPE_ARCS.md#3-connection-to-kerr).

By the [positive fiber graph theorem](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant),
the truncated part selected by (4) is a finite graph with even
valences except at these two cut points. They therefore lie on
one component \(H_K\), entirely attached when \(K\) varies.
It takes every value of \(r\) between the cuts. The same generic
parity rule as in §3 holds in this truncated graph. In particular
a detached component, being a union of connected components on
restriction to the graph, has even count at generic \(r\) in this
part. Any such nonempty contribution forces at least three C–C
profiles there in total. A detached graph can also have isolated
vertices invisible to generic counts.

Take any sequence \(K\downarrow0\). The compact sets \(H_K\)
have a Hausdorff-convergent subsequence in the compact closure in
normalized jets, or in the smooth profile topology by compactness
through the simple ends. Its limit is connected, belongs to the
C–C graph, and contains both unique cut points from §2. This proves
the assertion on a connected set of attached limits in the
two-ended component. For odd \(n\), \(H_K\) is invariant by
uniqueness of its two cut vertices and their common component.
It contains a reflection-fixed solution, since otherwise the
quotient would have exactly one odd vertex. Taking a convergent
subsequence of such fixed points gives a symmetric solution in
the same limiting component. One can enlarge \(R_0\) to contain
any prescribed bounded interval before applying the argument.

Consequently, for every bounded interval of \(r\), at every
sufficiently small \(K>0\) and **all** the allowed orders and
signs, attached solutions realize the whole interval. On the
finitely many low orders use the argument just given, taking
the minimum of their cutoffs. On the remaining orders use
the [high-order arc theorem](TAIL_ZERO.md#9-consequence-for-prescribed-slope-ratios)
and [small-level circle theorem](TAIL_FACES.md) for attachment.
This uniform assertion concerns availability on the attached
family. The particular inequalities (4) were used at fixed order.

## 5. Two obstructions to detached escape through C–C

Call a C–C match **regular** if the two cap surfaces of §1
are transverse in the section, equivalently
\(d_{p,\lambda}F(0,p,\lambda)\ne0\). If every C–C match is
regular the two-ended component is a smooth line and every
other component is a smooth circle. Over a compact truncation,
the implicit theorem gives a collar for each component at
\(K\ge0\), including the two transverse cuts of the main line.
More explicitly the nearby matched family is a smooth surface
with \(K\) a submersion, also on the cut boundaries. Lift unit
speed in \(K\) tangent to the boundaries using local implicit
charts and a partition of unity. Compactness gives a common
time and the inverse flow. By compactness in §4, for this order
and sign no other selected matches on the truncated strip can
approach zero.

Thus if there is no other component, every nearby positive
profile in the C–C part belongs to \(H_K\) there. The
[large-ratio attachment](SLOPE_ARCS.md#3-connection-to-kerr)
covers the outside. Consequently a detached sequence approaching
a C–C limit requires at least one of the following phenomena.

* **Tangency.** A matched C–C solution admits a nonzero first
  variation satisfying both linearized cap conditions and
  \[
          \delta r=\delta u_L=\delta u_R=0,\qquad
                   u_i=\log(p_i^3\lambda_i^2).
          \tag{5}
  \]
  Variations use the normalized section, so translation and scale
  have already been removed.
* **Coincidences on a compact regular circle.** For every real
  \(c\ge0\), some two different members on that circle have
  identical
  \[
           (r,\ u_L-c\,u_R).
           \tag{6}
  \]
  There is also a pair with equal \((r,u_R)\). Unless some pair
  has all three invariants equal, uncountably many pairs are
  required.

Here is a proof, including equivalence of (5) to a tangency.

### Contact form at the intrinsic center

Write \(\mathrm d\) for parameter differentiation and use
\(U=3\log G+\ell,\ h=-(\log G+\ell)/2\). At \(K=0\) the
[flux form](ADS_VARIATION.md#pointwise-first-variation)
\[
 \mathcal F=U_x\,\mathrm dQ+2Q\,\mathrm dU_x
 -(Q_x-QU_x/2)\,\mathrm dU+6Q h_x\,\mathrm dh
\]
is constant along the interior on parameter variations within
the zero face. Indeed the same pointwise computation holds
with the \(J\) term omitted throughout. Since \(Q=1\) at
the section, \(U_x=R-z,\ h_x=-(R/3+z)/2\), the form becomes
\[
 \alpha=2\,\mathrm dR-2\,\mathrm dz
                -R\,\mathrm d\log G+z\,\mathrm d\ell,\qquad
 \alpha\wedge\mathrm d\alpha
       =\frac8{6G}\,\mathrm dR\wedge\mathrm dz\wedge\mathrm d\ell,
 \tag{7}
\]
where the last formula follows from (2). Thus \(\alpha\) is a
contact form in the interior section.

In physical inward distance \(y\) near a C end, write
\(Q=ky+O(y^2),\ G=py/k+O(y^2),\ L=\lambda+O(y)\).
We may vary at fixed \(y\) since the form annihilates translation
along the solution by \(U_{xx}=-U_x^2/4-3h_x^2\). With inward
orientation the limiting flux is
\[
   3\,\mathrm dk+\tfrac{k}{2}\mathrm d\log(p^3\lambda/k^3)
     +\tfrac{3k}{2}\mathrm d\log(p\lambda/k)
   =k\,\mathrm d\log(p^3\lambda^2).
\]
Consequently, on the two **separate** shooting surfaces the
pullbacks of (7) are
\[
              \alpha_L=k_L\,\mathrm du_L,\qquad
              \alpha_R=-k_R\,\mathrm du_R .                    \tag{8}
\]
In particular, along any regular matched curve,
\(\mathrm du_L+e^r\mathrm du_R=0\).

### The infinitesimal test

Let \(v\) be a nonzero common tangent to both surfaces
annihilating \(u_L\), hence also \(u_R\) by (8). It lies in
\(\ker\alpha\). On each surface, contraction of the exterior
derivative of (8) gives
\[
   (\iota_v\mathrm d\alpha)|_{T_i}
       =(\mathrm d\log k_i)(v)\,\alpha|_{T_i}.
\]
If the planes are equal, such a \(v\) exists, and the two
multipliers coincide because the restriction of \(\alpha\)
is nonzero by the jet coordinates. This gives (5).
Conversely if the multipliers agree, the covector
\(\iota_v\mathrm d\alpha-(\mathrm d\log k_L)(v)\alpha\)
kills both planes. It is nonzero since \(\mathrm d\alpha\)
is nondegenerate on the contact plane by (7). The two tangent
planes must therefore coincide. This argument requires only
a common linearized solution, without assuming a curve of
matches tangent to \(v\).

### The circle test

On a compact regular circle the map to
\((e^r,u_L-c\,u_R)\) is an immersion for each \(c\ge0\).
Indeed \(\mathrm d(u_L-c\,u_R)=-(e^r+c)\mathrm du_R\),
so a zero tangent would give (5). Put \(s=e^r,\ w=u_L-c\,u_R\).
Then
\[
                \oint\frac{\mathrm dw}{s+c}
                          =-\oint\mathrm du_R=0 .
\]
An injective immersion would give a simple closed plane curve
in \(s>0\). Green's theorem would make this integral nonzero,
since the enclosed domain also has \(s>0\) and the derivative
of \(1/(s+c)\) is strictly negative. This proves (6). Use
\(\oint s\,\mathrm du_R=-\oint\mathrm du_L=0\) for the other
projection. Any pair serving two values of \(c\) has both
\(u_L,u_R\) equal, proving the cardinality assertion.

There are two independent coordinates in which to test the
pair at \(c=0\). Normalize \(k_L=1\), so the slopes, positions
and length agree for both solutions. In volume \(x\), and in
the angular coordinate \(v=x-z\), define respectively
\[
          G(x),\qquad f(v)=G(x)/L(x).
\]
Both intervals have the same endpoints and \(v_x=L>0\).
The difference between the two solutions in **each** coordinate
has zero integral and zero first moment. In volume this follows
by integrating the difference of \(Q_{xx}=6G-2\) with fixed
values and slopes. In angle set \(\widehat Q(v)=Q(x)L(x)\).
Then \(\widehat Q_v=R+2z,\ \widehat Q_{vv}=6f-2\) with the
same endpoint values and slopes, proving the other assertion.
At the left, \(G_x=p_L\) and \(f_v=p_L/\lambda_L^2\).
Equality of \(u_L\) gives
\(p_L/\lambda_L^2=p_L^4 e^{-u_L}\), and the two \(p_L\)'s
must differ by jet uniqueness. Hence the two differences start
with identical strict signs and must each change sign at least
twice. Otherwise a linear weight makes the weighted integral
strictly one-signed. The same argument applies to the variation
in (5), since \(\delta k_R=0\) in the unit left normalization
and a nonzero jet variation with \(\delta u_L=0\) must vary
\(p_L\).

### A sufficient one-direction test

If \(\partial_p F(0,p,\lambda)\ne0\) at fixed \(\lambda\)
for every C–C match of the given order and sign, all matches
are regular and \(\lambda_L\) is a local coordinate throughout.
There is no compact circle since \(\lambda_L\) would have an
extremum there. The two-ended component would therefore be a
single graph over the interval of §3, with exactly one point
at each value there. The collar argument then excludes every
detached sequence approaching C–C at that order and sign.
Neither the radial test nor the exclusion of both alternatives
(5)–(6) has been established in general.

To check the algebra of (1), (2), (7), (8) and the two moment
coordinates, run the following with SymPy installed.

~~~sh
python3 -B verify_detached_connectivity.py
~~~

## 6. Complete connectivity of the boundary problem at high order

There are constants \(N,C>0\) such that, for every \(n\ge N\)
and either sign, the **entire** C–C locus at \(K=0\) is a
single smooth line of transverse matches. Every point lifts
to an attached solution at sufficiently small positive \(K\).
There is exactly one reflection-symmetric member of each sign at
odd orders. Moreover the C–C count at a prescribed \(r\) is
exactly one per sign if
\[
 \big||r|-a_n\big|\ge C,\qquad a_n=(n+1)\,2\pi/\sqrt{15}.
 \tag{9}
\]
The cutoffs are existential. The theorem concerns the limiting
face and makes no assertion of connectivity throughout the
positive angular range.

It is important to check regularity for a sequence **on the face**
before using the positive-\(K\) circle theorem. Otherwise there could
be extra solutions existing only at zero.

### Applying the long-passage tests on the face

Suppose there were nontransverse C–C matches at unbounded
orders. The [classification of long profiles](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles)
applies with \(K\) identically zero. We detail the extension.
The total proper length diverges by separation of the mode
zeros. On interior translates the Riccati and energy bounds
apply since \(0<G<1,\ L>0,\ J=0\). At an inward unit-slope
axis the bounds on the scalar jets use the integrated regular
mode equation and the interior of a fixed short segment. They
hold unchanged for \(g=0,\ p,D>0\), also directly by
[the quarter-interval estimate](TAIL_FACES.md#1-the-finite-domain).
Triple vanishing would give \(G\equiv0\) by the analytic germ
and finite-time Riccati blowup. Hence in each limiting cap with
two positive jets the face must be C. If there is just one
positive jet, the type is 1 or 2. All arguments for complete
interior translates and the number of transitions use only
the bounded interior equations and the mode. After reversal
if necessary there are three possibilities in the notation
of the cited proof.

1. **Two long sides.** Both caps approach the double end.
   The [two-sided calculation at zero](TAIL_ZERO.md#uniform-range-of-the-two-sided-calculation)
   uses the nonzero frequency and end-map determinant at the
   upper root \(m=1/2\). It gives \(a_n-|r|\to+\infty\) and an
   invertible derivative at fixed ratio and sign.
2. **One long side with a face cap.** The incoming C cap tends
   to \(E_+\), and the opposite cap approaches the double end.
   The [exact one-sided equation](TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
   in the incoming face coordinates is
   \(\Phi+e^{-a_n}c_n=0\), with \(c_n\) bounded in \(C^1\)
   locally at the limiting cap. The radial derivative of \(\Phi\)
   at that cap is nonzero by
   [the face certificate](TAIL_FACES.md#6-uniqueness-and-topology).
   Thus the derivative of the matched residual is nonzero.
   In this case \(r-a_n=O(1)\).
3. **One long side with a vertex passage.** The cap tends to
   the type-1 or type-2 vertex followed by the unique
   [transverse connection](TAIL_CONNECTION.md) to \(E_+\).
   Here the [vertex equation](TAIL_ZERO.md#the-outgoing-analytic-equation)
   is
   \[
       (\Phi+e^{-a_n}c_n)(z_*,j,H(z_*,j,0),0)=0 .
   \]
   The variables \(z_*,j\) here refer to the passage section
   and are independent of the flux \(z\) of §1. The graph
   estimates apply on the closed side, \(j\ne0,\ j\to0\),
   with \(H_{z_*}=o(1)\). The derivative of the residual
   in \(z_*\) thus tends to the nonzero connection derivative.
   The chart is invertible at each of these points by the
   [incoming graph construction](TAIL_ZERO.md#the-incoming-graph),
   which explicitly includes both closed sides. The incoming
   cut persists by the same three-region comparison used in §2.
   Here \(r-a_n\to+\infty\) by the scale formula (13) there.

In all three cases the derivatives test the **linearized** matching
equations. For clarity, a common tangent to the two cap surfaces
of §1 propagates as a solution of the linearized interior equations
across every transverse cut. In case 1 one can impose zero
variation of \(r\) on a nonzero such tangent if the two planes
coincide. This would solve the homogeneous linearized two-sided
system, impossible by its [nonsingular matching derivative](FIXED_K_TAIL.md#5-the-two-sided-matching-equations).
In cases 2 and 3 the eliminated passage variables are obtained
by contractions, with the linearized equations invertible in the
eliminated variables. The remaining length is obtained by the
[phase equation](TAIL_STABILIZATION.md#3-the-exact-tests-near-the-extreme)
with nonzero derivative. These constructions and their derivatives
hold at \(K=0\) by the extensions cited above. The divided mode
at either end is legitimate even when \(G\) vanishes there,
by the [regular end transfer](TAIL_ZERO.md#regular-end-surface-near-the-double-end).
Thus every common tangent must annihilate the displayed scalar
residual in the two free incoming coordinates. A whole common
tangent plane would annihilate both partial derivatives, which
the corresponding test excludes. This rules out all three cases.

### Global conclusion and ratio counts

At each sufficiently large fixed order, regularity now gives
a line and possibly compact smooth circles by §3. A compact
circle would lift by the collar argument in §5 to a compact
component of a nearby positive fiber. It would be open as
well as closed there by the local implicit charts, and disjoint
from the resonances. This contradicts the
[single small-\(K\) circle](TAIL_FACES.md#return-to-large-finite-order)
at high order. Thus the line is the entire locus. Local lifts
exist everywhere on it, and the same positive circle with its
two resonance points proves attachment. At odd order reflection
is an involution of the line interchanging its two ends, so it
has exactly one fixed point.

For (9) the count is already at least one by §3. Along a sequence
with \(a_n-|r|\to+\infty\) only case 1 is possible. The
two-sided inverse gives uniqueness per sign, with the same
argument as for positive \(K\). Alternatively two distinct
regular solutions would both lift keeping \(r\) fixed by the
invertible derivative in case 1, contradicting the positive
interior count for sufficiently small \(K\).

If \(r-a_n\to+\infty\), only case 3 is possible. For a given
sign there is exactly one vertex and one closed side, since
the left jets have \(g=0\) and either \(p\) or \(D\) survives.
In that chart the outgoing equation has a unique local root
for fixed small \(\epsilon\) and the selected side. This follows
from the nonzero connection derivative and the implicit estimate
used in case 3, substituting the incoming \(j,h\) at fixed
\(\epsilon,\rho=\pm1\). The
[uniform scale estimate](TAIL_EXTERIORS.md#the-incoming-scale)
and its [ratio application](TAIL_EXTERIORS.md#3-the-three-extrema-and-the-exact-ratio-test)
give
\[
            r=a_n-\log\epsilon+O(1),\qquad
            \partial_{\log\epsilon}r=-1+o(1).
\]
Here \(K\) is constant on the closed side. To justify the derivative
estimate there, first use (8) of the cited scale argument and its
uniform derivatives for \(-1<\rho<1\). At each large fixed \(n\)
and small fixed \(\epsilon>0\) the implicit equation and the two
finite cap maps extend analytically through the selected side.
Thus their values and logarithmic derivatives at the side inherit
the same uniform error bounds by continuity. Hence two roots
with identical \(r\) and sign are impossible. Indeed both would
have \(\epsilon\to0\) and lie on the same monotone chart for all
large indices. The case of large negative \(r\) follows by
reflection. Failure of common constants in (9) would give a
sequence with one of these diverging margins, completing the proof.

## 7. Uniform bounds and a one-variable transition test on C–C

For all sufficiently large orders, the number of distinct C–C
solutions at any prescribed \(r\) is bounded **independently of
the order and the ratio**, including at critical values. The
same uniform boundedness holds for the number of critical points
of \(r\) on the whole C–C line. Here is a limiting count test for
the bounded-width region omitted in (9).

Use \(r\ge0\) and set \(w=r-a_n\). For the positive sign put
\(I_+=(0,1)\), and for the negative sign put \(I_-=(1,\infty)\).
For \(\lambda\in I_\eta\), let \(A_\eta(\lambda)=(p,2p\lambda)\)
be the two positive jets of the unique limiting C cap tending to
\(E_+\) in [the face theorem](TAIL_FACES.md). Define
\[
        B_\eta(\lambda)=\mathcal R(0,A_\eta(\lambda))
\]
using the limiting log ratio offset in
[the one-sided equation (8)](TAIL_ZERO.md#analytic-one-sided-test-on-a-face).
The divided mode fixes the order convention in this offset.

There is a finite set \(E_\eta\) of offsets such that for each
\(w\notin E_\eta\), the eventual number of sign-\(\eta\) solutions
at \(r=a_n+w\) equals
\[
             \#\{\lambda\in I_\eta:B_\eta(\lambda)=w\}.
             \tag{10}
\]
In particular this number is odd. On bounded offset intervals,
the assertion is uniform on compact subsets avoiding \(E_\eta\).
For \(r<0\) use reflection. A finite set here controls limiting
critical offsets. It does not determine the order-dependent counts
at a multiple limiting root.

To prove the claims, on any compact subinterval of \(I_\eta\)
the radial derivative of the stable test is nonzero at the
unique incoming cap. The analytic implicit theorem gives its
analytic dependence on \(\lambda\), and the exact one-sided
test gives a single nearby root \(p_n(\lambda)\) at zero
angular constant for each sufficiently large order. The opposite
jets are near the double end and thus have \(p,D>0,\ g=0\).
Both ends are C with positive interior by the regular end
transfer and the positive interior evolution. The exact angle
lift gives the prescribed order. Local descriptions agree on
overlaps by the uniqueness near the limiting root, so the
resulting offset \(B_{\eta,n}(\lambda)\) tends to the same
real analytic \(B_\eta\) independently of cuts. Convergence
is in every fixed finite derivative norm on smaller compact
subintervals. Indeed the holomorphic bounds for the one-sided
test and the bounded slope correction there bound every fixed
derivative on such intervals, and implicit differentiation uses
a radial derivative bounded away from zero. Convergence in
higher derivatives follows successively by the difference
quotient estimate using one more bounded derivative.

As \(\lambda\) approaches the vertex end of \(I_\eta\)
(\(0\) or \(+\infty\)), \(B_\eta\to+\infty\), whereas
\(B_\eta\to-\infty\) as \(\lambda\to1\). To verify this along
any sequence of \(\lambda\)'s, for each one take a sufficiently
large order that its local root is within \(o(1)\) of the stable
jet and its offset within \(o(1)\) of the limiting offset.
Take these orders tending to infinity with \(r>0\).
The three alternatives of §6 force case 3 at a vertex, and
case 1 at \(\lambda\to1\) since the ray of ratio one has no
incoming C cap tending to \(E_+\). Reversal cannot change
these conclusions, since cases 2 and 3 at the opposite axis
have \(r<0\) at high order. The asserted limits follow.

In particular \(B_\eta\) is nonconstant and proper. For any fixed
\(C'>0\), all sufficiently high exact roots with \(|w|\le C'\)
are in the one-sided charts on a common compact subinterval of
\(I_\eta\). Otherwise a sequence of violations has a subsequence
in case 2 of §6, contradicting local coverage at its limiting
incoming cap. Enlarge the compact subinterval to put the entire
limiting preimage of \([-C',C']\) in its interior.

Choose \(C'\) larger than the constant in (9), increasing that
constant if needed to include all critical points. This is possible
since the proof of (9) gives nonzero ratio derivative in the
two diverging-margin cases. The finitely many zeros of
\(B_\eta'\) on the chosen compact subinterval have finite
multiplicities. Near a zero of multiplicity \(j\), the \(j\)-th
derivative of \(B_\eta'\) is bounded away from zero. The same
is true of \(B_{\eta,n}'\) on a smaller fixed interval for all
large \(n\), so Rolle's theorem bounds the number of critical
points there by \(j\). Elsewhere on the compact subinterval there
are none for large orders, after taking the complement of these
open intervals. Reflection and the two tails now give the
uniform bound on the full line, hence also on the number of
points in every ratio fiber.

For a precise finite exceptional set, take all critical values
of \(B_\eta\) over \([-C',C']\). For completeness there are
no further critical values needed in (10). A horizontal line
at any \(|w|>C'\) has at least one limiting preimage by the
two endpoint limits. Two distinct preimages would give a nearby
level still outside the strip with at least two simple roots.
Indeed the opposite endpoint limits force a sign-changing root.
If there is an additional tangent root, perturb toward its
attained side, avoiding the finitely many nearby critical values
by properness and analyticity. Two simple roots persist on the
exact charts and contradict (9). Thus the limiting preimage is
unique there. Inside the strip away from the exceptional set,
all limiting roots are simple, have unique nearby exact roots,
and exhaust the exact roots by compactness. The same reasoning
on each compact set of regular offsets gives uniformity. This
proves (10) and the uniform bounds.

## 8. Positive angular constants and uniform counts in the middle strip

This section concerns **actual positive solutions**. At fixed
\(K\), include the two affine resonances as in
[the circle theorem](TAIL_FACES.md). Put
\[
  a_n(K)=(n+1)\pi\gamma(K)/\omega(K),\qquad w=r-a_n(K)
\]
for \(r\ge0\), using [the upper root](TAIL_ZERO.md#3-matching-away-from-the-vertices).
For \(r<0\) apply reflection. Use the \(K\)-dependent centering
even when \(K\) is very small.

There exist \(N,K_0>0\) and a finite bound \(M\) such that,
for all \(n\ge N,\ 0<K\le K_0\), the full order circle has
at most \(M\) critical points of \(r\), and at most \(M\)
members at any prescribed \(r\), **including critical levels**.
Within the remaining fixed-width strip
\(|w|\le C\) of the [exterior count theorem](TAIL_EXTERIORS.md),
there are a fixed finite set \(E\) and constants \(b,c>0\)
such that at
\[
       \operatorname{dist}(w,E)>b(K+e^{-cn})                   \tag{11}
\]
the exact signed counts are given by the following test.
The constants and the finite set in this result are existential.

For each row of the table, take the unique incoming
\(K=0\) cap tending to \(E_+\) of the indicated jet ratio \(t\).
Here \(g,p,D\) are the full jets of §1. Take the offset
\(\mathcal R\) in [equation (8) of the one-sided test](TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
on that cap, and call the result \(B_i(t)\) with \(i\) the row label.

| Label | Missing jet | Parameter and range | Left sign |
|---|---|---|---|
| A | \(D\) | \(t=p/g,\quad 0<t<\infty\) | \(\operatorname{sgn}(t-1)\) |
| B | \(p\) | \(t=D/g,\quad 0<t<\infty\) | negative |
| C\(_+\) | \(g\) | \(t=D/(2p),\quad 0<t<1\) | positive |
| C\(_-\) | \(g\) | \(t=D/(2p),\quad 1<t<\infty\) | negative |

For every root of \(B_i(t)=w\), count one solution of the
sign in the last column. Sum over all four rows. The value
\(B_{\rm A}(1)\) is put in \(E\), so the test never uses
the sign zero. The C rows are exactly the functions from §7.
Outside the strip use the exact [interior](TAIL_ZERO.md#6-the-uniform-cut-and-the-end-chart-domain)
and [exterior](TAIL_EXTERIORS.md) counts. The test concerns
transitions of the **slope ratio on a fixed circle**, distinct
from critical values of the angular constant on the whole
surface. In particular it gives no numerical value for the
number of transitions in (11)'s excluded neighborhoods.

### Proof

The joint regime \(n\to\infty,\ K\to0\) suffices for the
stated rectangular range, by contradiction along sequences.
On each open row, the unique limiting graph is analytic by
[radial transversality](TAIL_FACES.md#6-uniqueness-and-topology).
As in §7, it has a single nearby exact matched graph on every
compact subinterval, using \(K\) to recover the missing jet
from \(K=2gpD\). Its coordinate \(t\) is the same ratio of
two nonvanishing jets. Every point gives an actual profile,
by the one-sided test for \(K>0\). The derivative estimates
in §7 give convergence of the exact offset \(B_{i,n,K}\) to
\(B_i\) with every fixed finite number of \(t\) derivatives
on compact subintervals. The affine point on row A is included
using the divided mode. The signs in the table follow from
[the axis calculation](SIMPLE_ENDS.md#2-transfer-to-the-geometric-mode).
In particular \(G_{xx}(0)=2g(1-g)(1-t)\) on A in unit
slope at \(K=0\), with a simple zero at \(t=1\).

The two endpoint limits of \(B_i\) on A and B are both
\(+\infty\). Indeed both ends go to vertices in the jet
triangle. For a sequence approaching one of them use the
exact matched graphs with positive \(K\to0\) and \(n\to\infty\)
chosen diagonally as in §7 to approximate that sequence and
its offsets to \(o(1)\), with \(r>0\). Choose the jets also
close enough that their projective directions tend to the
same vertex. By [the long-profile alternatives](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles)
only the vertex case is possible, which forces \(w\to+\infty\).
Together with §7 this makes all four limiting offsets proper
and nonconstant.

Every exact profile in \(|w|\le C+1\) belongs to the indicated
graphs on fixed compact subintervals for all sufficiently
large orders and small positive \(K\). Otherwise a violating
sequence must have a limiting open face cap by the same three
alternatives, where the local description applies. Enlarge
these subintervals so the entire limiting inverse image of
\([-C-1,C+1]\) lies in their interiors. The four image arcs in
the limiting jets are compact and pairwise disjoint, so there
is no double counting for large \(n\) and small \(K\).
The Rolle argument of §7 gives a uniform bound on the critical
points in the strip. Outside it, the two-sign interior graphs
are regular and the exterior has only three critical points for
\(r>0\), all nondegenerate by [the exterior theorem](TAIL_EXTERIORS.md).
Reflection supplies the rest. Between successive critical
points the ratio is strictly monotone, giving the uniform
bound on multiplicity.

To verify the width in (11), on the chosen compact intervals
one has
\[
   \|B_{i,n,K}-B_i\|_{C^1}\le b_0(K+e^{-cn}) .                \tag{12}
\]
For the change of the radial root this follows directly by
implicit differentiation in the one-sided equation, since
\(e^{-a_n(K)}\) is exponentially small uniformly, the derivative
in the radial variable stays away from zero and the limiting
data are analytic in \(K\). The slope correction uses the
[exponential transfer estimate](TAIL_OFFSETS.md#1-analytic-tests-with-exponential-errors).
To check uniformity through zero, the finite incoming cuts
are on compact positive interior segments, and the outgoing
end transfer extends in the two nonzero jets at \(K=0\) by
[the regular end theorem](TAIL_ZERO.md#regular-end-surface-near-the-double-end).
The rate lower bounds for \(\gamma,\omega\) are uniform
and the long time is comparable to \(n\). Thus the two
weighted comparisons in that estimate hold with a common
positive decay rate below \(\inf\gamma/2\). Splitting at
half-time gives exponentially small errors in the slope
integrals and the rotated transfers. The divided directions
are bounded away from zero even at the affine point by the
regular end transfer. Hence the same bound holds for the
lifted phase correction and slope offset. Uniform second
derivatives on slightly larger neighborhoods follow from
the holomorphic bounds of the one-sided test, so real
difference quotients give the \(C^1\) estimate with a possibly
smaller exponent. Analytic dependence of the limiting slope
correction on \(K\) now gives (12). The same \(C^1\) bound for
the change of \(G_{xx}(0)\) follows from the jet formula and
the radial estimate.

Take \(E\) to consist of \(B_{\rm A}(1)\) and all the critical
values on the chosen compact subintervals. There are finitely
many by analyticity. Interpolate linearly between \(B_i\) and
\(B_{i,n,K}\) on each interval. Set \(\delta=K+e^{-cn}\).
A critical point of any interpolant has \(|B_i'|\le b_0\delta\).
Near a limiting zero \(t_*\) of multiplicity \(j\) of \(B_i'\)
this forces \(|t-t_*|=O(\delta^{1/j})\) and thus
\(|B_i(t)-B_i(t_*)|=O(\delta^{1+1/j})\).
Away from these neighborhoods there are no such points.
So all critical values along the interpolation are within
\(O(\delta)\) of \(E\). Interpolate the axis second derivatives
as well. A zero can occur only on A at distance \(O(\delta)\)
from \(t=1\), hence only within \(O(\delta)\) of its marked
offset. The interval endpoints remain outside the target
strip by the unit margin. Choosing \(b\) large enough in
(11), no root at the prescribed level can enter, leave, lose
regularity or change sign during interpolation. This proves
the test, uniformly with no restriction on the relative rates
of the two limits.


### At least ten ratio critical points

For the same rectangular range after adjustment of its cutoffs,
the full order circle has **at least ten** critical points of
the ratio. In the bounded positive-ratio strip there are local
minima of **both signs**. This last statement locates critical
points by their incoming face, even inside the excluded windows.

Indeed on row B choose a compact parameter interval with both
endpoint offsets strictly above some interior offset, using
the two infinite limits. On this interval the nearby exact
graph is negative and attains a minimum in the interior. On A
choose a fixed \(t_1>1\) with \(B_{\rm A}(t_1)>B_{\rm A}(1)\).
The exact graph near \([1,t_1]\) has a unique affine point
near \(1\), by the simple zero of the second derivative and
the mode identity. The segment from there to \(t_1\) has
positive sign except at the resonance. Immediately on that
side \(r\) is strictly **below** the resonance value. Indeed
[the exact transverse sign](AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
at \(r>0\) gives the negative sign on the side of increasing
ratio, by strict decrease of the resonant angular constant.
This local argument uses no restriction to the upper strip.
Since the ratio at \(t_1\) is higher than at the resonance
for sufficiently large orders and small \(K\), the segment
has an interior minimum of positive sign. Both minima have
\(r=a_n(K)+O(1)>0\). They are strict by analyticity and the
finite critical point bound. They lie in the middle strip
since the interior has no critical points and the exterior
has only maxima. Adding the three exterior maxima and
reflecting proves the lower bound.
