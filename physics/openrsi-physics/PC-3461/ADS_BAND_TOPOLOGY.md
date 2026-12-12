# The topology of high orders from recollapsing shots on a band

This gives Betti number formulas for the **whole** high-order
surface on a compact angular band. In particular it gives an
exact test for compact components in the interior of the band.
It uses open sets of regular left-axis data. The opposite cap of
a recollapsing shot can be singular.

Fix \(J=[K_1,K_2]\subset(0,32/729)\), \(K_1<K_2\). Let
\[
 \mathcal R=\{(K,U_L,h_L):K\in J,\quad
                    (U_L,h_L)\in\mathcal U_K\},\qquad
 \mathcal F=\mathcal R\cap\{K=K_1\ \text{or}\ K=K_2\}
\]
where \(\mathcal U_K\) is the open recollapse domain in the
[reflection theorem](ADS_REFLECTION.md). The initial slope is one.
All homology is over \(\mathbb Q\). Write \(b_j\) for Betti numbers
and
\[
          r_j=\operatorname{rank}
           \big(H_j(\mathcal F)\longrightarrow H_j(\mathcal R)\big).
\]
Let \(M_n(J)\) denote the space of regular profiles of order \(n\)
over \(J\), including the two affine resonances at each level and
with the axes ordered.

**Theorem.** For all sufficiently large \(n\), \(M_n(J)\) is
an orientable compact smooth surface and
\[
 \boxed{\begin{aligned}
  \#\text{components}
    &=2\big(b_0(\mathcal R)+b_2(\mathcal R)
                       +b_1(\mathcal F)-r_1\big)-1,\\
  \#\text{closed components}
    &=2\big(b_0(\mathcal R)-r_0+b_2(\mathcal R)\big),\\
  \text{sum of genera}
    &=2\big(b_1(\mathcal R)-r_1\big).
 \end{aligned}}                                                \tag{1}
\]
The closed components lie strictly inside the band, off the
affine locus, and occur in pairs exchanged by reflection. Thus
the number of such pairs equals the sum of the following two
numbers.

* The number of components of \(\mathcal R\) disjoint from
  \(\mathcal F\).
* The number of **bounded** components of
  \(\mathbb R^3\setminus\operatorname{int}_{\mathbb R^3}\mathcal R\).
  Each lies in \(K_1<K<K_2\) and can contain stable shots as
  well as escaping shots. No positive-volume assumption on it is
  needed.

The first obstruction forces the finite-wing condition
[(4) of the maximum test](ADS_MAXIMUM.md) at a \(K\) in the open
band. If \(K_2\) is in the range of the
[near-extremal disk theorem](NEAR_EXTREMAL.md), (1) also holds
on the entire upper strip \(K\ge K_1\).

For instance, if \(m_++m_-=0\) at both ends of \(J\), the
high-order surface on the band is a single annulus precisely
when \(\mathcal R\) is connected with \(b_1=b_2=0\).
The criterion involves no high-order parameter. Its evaluation
for general bands is still open. In particular this note does
not assert that either of the two obstructions occurs.

## 1. A common compact three-dimensional domain

We use a compact version of \(\mathcal R\). Here are details of the
uniformity in \(K\), including when the stable sphere has singular
intersection with the regular left plane. The sphere at each \(K\)
is in \((U_L,h_L,\tau_L)\) coordinates, allowing singular left
caps. Its extension over \(J\) is compact. Indeed, locally in \(K\)
use a common small Lyapunov ellipsoid on the stable graph near
\(E_+\), with strictly inward derivative as in
[the orbit sphere](ADS_SPHERE.md#3-the-sphere-of-stable-orbits).
Finite transport to a simple left cap is analytic, including
the parameter. At the missing pole use
[the graph construction](ADS_SPHERE.md#4-the-missing-pole).
All asymptotics there hold uniformly near a fixed interior
\(K\) by the uniform wing estimates, so the extension is continuous.
The resulting parametrization retaining \(K\) is injective, hence
a topological embedding over each closed subband. These images
give the same spheres on overlapping bands. In particular the
bounded sides, and hence \(\mathcal R\), are uniformly bounded
in the axis variables.

Use the defining function \(\Psi\) from
[the planar cut](ADS_SPHERE.md#5-which-side-and-how-to-cut-off-d),
now in the variables \((K,U_L,h_L)\) with zero set the regular
section of the spheres, negative precisely on \(\mathcal R\).
We describe why the construction applies jointly. Off the missing
pole curve \(D(K)\) the local ambient analytic tests vary
analytically in \(K\), with nonzero spatial differential.
Near that curve put \(v=U_L-U_d(K),\ z=h_L-h_d(K)\).
The zero set is a graph \(v=F_*(K,z)\), continuous
and \(O(z^2)\) uniformly on \(J\), smooth off \(z=0\).
Indeed the determinant bound in (13) of the sphere construction
is strict uniformly on compact interior bands. Thus the graph
proof applies with a common small radius, and on the punctured
chart smoothness follows by finite analytic transport and
the implicit theorem. Continuity at the center follows from
the quadratic estimate.

For convenience straighten just a smaller neighborhood of the
pole curve by an ambient homeomorphism preserving \(K\).
Choose smooth cutoffs \(\chi(z),\eta(v)\) equal to one near zero
and supported inside the chart, and use
\[
                 v\longmapsto v-\eta(v)\chi(z)F_*(K,z).
\]
First fix \(\eta\), then take the support in \(z\) so small
that \(|\eta'\chi F_*|<1/2\) and \(\eta(F_*)=1\) there.
The map is increasing with a continuous inverse and is the identity
off the chart. In these new coordinates the pole graph is smooth,
being flat near its center. Each initial regular plane
at fixed angular constant is carried to itself. This change is used only
for the open sets and their compact retracts. Choose the support
sufficiently far into the two tails that the cut points and the
entire retained matching region in section 2 are unchanged.
This is possible after fixing the offset cut as in that section,
since that region of the limiting zero set is compact away from
the pole curve.

Thus a smooth oriented local defining function suffices throughout
the graph chart, with its planar gradient bounded away from zero
near the graph. Elsewhere glue by partitions of unity using positive
smooth multiples of the local analytic tests. These tests are
taken in unmodified coordinates off the changed neighborhood, so
the gradient bounds of the band proof still apply there.

For all sufficiently small \(\epsilon>0\) put
\[
 \begin{aligned}
     R&=\{\Psi\le-\epsilon,\ K\in J\},\\
     S&=\{\Psi=-\epsilon,\ K\in J\},\qquad
     F=R\cap\{K=K_1\ \text{or}\ K=K_2\}.
 \end{aligned}                                                  \tag{2}
\]
They are smooth compact manifolds with possible corners and
\(\partial R=S\cup F\), with common boundary
\(\partial S=\partial F\). Indeed near every limiting zero away
from \(D(K)\) use the gradient bound of
[the band proof](TAIL_BANDS.md#3-total-smoothness-and-topology)
for the full analytic test and for its two endpoint restrictions.
It gives \(|d\Psi|\ge c|\Psi|^\theta\), \(\theta<1\), on a small
strip of negative values, with the same assertion on each
of the two faces. A positive smooth factor preserves the estimate
after shrinking, including at singular zeros. The graph derivative
bound suffices near \(D(K)\).

Also \((R,F)\) is a deformation retract of
\((\mathcal R,\mathcal F)\). On the negative strip decrease
\(\Psi\) at unit speed by a smooth vector field tangent to the
two faces there, using the nonzero differentials just proved
to construct local fields and a partition of unity. Stop each
trajectory at \(-\epsilon\). A trajectory from any one negative
level only needs a compact substrip. In particular \(R\) has
the desired Betti numbers and inclusion ranks.

## 2. Relation of \(S\) to the high-order surface

The positive extreme in [the band theorem](TAIL_BANDS.md) is
diffeomorphic as a marked surface to \(S\) with one rectangular
strip removed. The strip lies near \(D(K)\) and joins the two
end faces. Its removal adds two edges between the faces.

To verify this, take the cut by \(R_{\rm off}=w=-H+1/2\) for
sufficiently large fixed \(H\), where \(R_{\rm off}\) is the
limiting log ratio offset denoted \(R\) in that theorem. Use
[the offset at the two tails](ADS_SPHERE.md#6-planar-topology-including-nongeneric-sections)
on the zero set of \(\Psi\). For each \(K\) the cut meets the
zero set at exactly two regular transverse points near \(D(K)\).
The asymptotic derivative in (15) there is bounded away from zero
uniformly on \(J\), and the rest of the zero set outside a small
graph neighborhood is compact, with offset bounded below there.
Indeed the estimates giving (15) are uniform on compact interior
\(K\) intervals and the analytic offset is defined on every
regular stable shot except \(D(K)\), including the divided
mode at the constant shot \(A(K)\). A fixed outer edge of each
tail has bounded offset by compactness, giving uniform divergence
in the limit to the pole. Thus the two transverse cut points vary
smoothly with \(K\), on opposite sides of the pole in the graph.
On \(S\) they persist for small \(\epsilon\). The intervening
portion in that graph is a rectangle, by its graph coordinate
\(z\) between the two cut values at each \(K\).

On the retained part use the common analytic boxes of
[the fixed band cut](TAIL_BANDS.md#2-a-fixed-analytic-cut).
Every limiting zero there approached by negative values within
the band is in the matching charts. For clarity, any stable shot
off \(D(K)\) admits the local divided-mode test
\(\Phi+\varepsilon_n c_n=0\), \(c_n\to c_\infty>0\), by the
finite germ, a sufficiently late cut and the stable passage in
that theorem. The limiting offset is defined by the same lifted
phase and scale. At the stable shot the test is positive and
at a fixed nearby negative point it is eventually negative.
Intersecting on successively shorter segments yields true
profiles tending to the shot, allowing \(K\) to vary within
the enlarged band. If \(R_{\rm off}\ge w\), the margin
\(w>-H\) includes these in the extreme, which proves the chart
inclusion. Near a cut point the local continuations of \(R_{\rm off}\)
off the zero set are taken from these charts. Compactness and
transversality there show that the remainder of \(S\) after
removing the graph strip is precisely its part in the charts
on the side \(R_{\rm off}\ge w\).

Near this compact retained limit, \(\Psi\) equals a positive
smooth unit times the chart function \(\Phi\). Interpolate the
unit to one while keeping the level \(-\epsilon\) and the cut
fixed. The gradient bounds for the full space and all the faces,
including the cut and its intersections with the end planes,
hold as in [the deformation proof](TAIL_BANDS.md#3-total-smoothness-and-topology).
At the cut one can use the transverse regular crossings directly.
Hence lifting the interpolation parameter tangent to these faces
gives the claimed diffeomorphism to (5) of that proof. This uses
the negative side throughout and requires no transversality
of the planar zero section away from the cut.

Write \(S'\) for the remaining surface. Cutting the rectangle
does not disconnect the component containing it, since at an
end level the removed interval in a boundary circle has a
connected complementary arc joining its two ends. Moreover both
end levels are involved and the two new edges each run from one
level to the other. Thus \(b_0(S')=b_0(S)\),
\(\chi(S')=\chi(S)+1\), and the closed components are unchanged.

Now \(M_n(J)\) is formed from two copies of \(S'\) and two
rectangles as in [the band gluing](TAIL_BANDS.md#3-total-smoothness-and-topology).
These rectangles join just the two copies of the cut component.
Every other component has one copy in each extreme, with those
copies exchanged by reflection. The affine arcs are on the cut
component since their two end points are on the main circles
through the cuts by the fixed-level theorem. If \(c(X)\) denotes
the number of closed components of a surface, we obtain
\[
 \begin{aligned}
        b_0(M_n(J))&=2b_0(S)-1,\qquad c(M_n(J))=2c(S),\\
        \chi(M_n(J))&=2\chi(S),\qquad
        b_0(\partial M_n(J))=2b_0(\partial F)-2 .              \tag{3}
 \end{aligned}
\]
The Euler characteristic follows by adding two rectangles
along four intervals. The boundary count follows either from
the same gluing at the two levels or from the fixed-level
formula and the sphere theorem. Orientability follows
from the gluing of the two copies of the orientable \(S'\).
Choose orientations so they extend over one connecting rectangle.
Both connecting rectangles attach across the same two parallel
edges of the cut, and the edge pairing either preserves both signs
or exchanges them, so the orientations extend over the second
rectangle as well.

## 3. Homology of the side face

For this part \(R\) is just a compact three-dimensional domain
in a slab of \(\mathbb R^3\), with faces \(F\) in the two bounding
planes and remaining boundary \(S\). We may round transverse
corners when using collars or fundamental classes. Then
\[
 \begin{aligned}
 b_0(\partial R)&=b_0(R)+b_2(R),\\
 c(S)&=b_0(\partial R)-r_0,\\
 b_0(S)&=b_0(\partial R)+b_1(F)-r_1,\qquad
 \chi(S)=2\chi(R)-\chi(F).                                    \tag{4}
 \end{aligned}
\]

Here are proofs including the role of the supporting planes.
Mayer–Vietoris on \(R\) and the closed exterior in \(\mathbb R^3\),
using collars of their common boundary, makes
\(H_2(\partial R)\to H_2(R)\) surjective. The kernel has dimension
\(b_0(R)\) by the exact sequence of the pair \((R,\partial R)\):
\(H_3(R)=0\) and each component has one relative fundamental
class. This proves the first line. The same Mayer–Vietoris
sequence in degrees zero and one shows that the number of bounded
components of the closed exterior is \(b_0(\partial R)-b_0(R)\).

For each connected component of \(R\), just one of its boundary
components faces the unbounded exterior of that component taken
alone. In fact the outward collar of each connected boundary
component is connected, and the preceding component count applied
to the one domain gives as many exterior components as boundary
components. Every exterior component meets the boundary. All
points on a supporting end plane are on this outer boundary,
by moving straight into the exterior half-space. Thus the number
of boundary components meeting \(F\) is precisely the number of
components of \(R\) meeting \(F\), namely \(r_0\).
The others are exactly the closed components of \(S\).

Next the kernel of \(H_1(F)\to H_1(R)\) equals that of
\(H_1(F)\to H_1(\partial R)\). Indeed \(H_1(\partial R)\)
injects into the direct sum for \(R\) and its exterior by
Mayer–Vietoris. Every cycle in \(F\) dies on the exterior
side by moving it into the two exterior half-spaces. To compute
the latter kernel put \(C=\partial F=\partial S\).
In \(H_1(C)\) the kernel of the map induced by inclusion into \(S\)
has dimension \(b_0(S)-c(S)\). It is spanned by one oriented
boundary sum for each component of \(S\) having boundary, by
the relative fundamental classes of these surfaces. Its
intersection with the analogous kernel for \(F\) has dimension
\(b_0(\partial R)-c(S)\). In fact using the edge orientations
induced by \(S\), both spans simply require equal coefficients
on all circles bounding the same component of the respective
surface. These conditions together identify the coefficients
throughout each connected component of the glued boundary
meeting \(C\). By Mayer–Vietoris for \(S\cup F\) the kernel on
\(H_1(F)\) is the image in \(H_1(F)\) of that first span.
Its dimension is \(b_0(S)-b_0(\partial R)\), proving the third
component formula. Finally \(\chi(\partial R)=2\chi(R)\)
by doubling \(R\), since a closed orientable three-manifold
has zero Euler characteristic. The common boundary circles
have Euler characteristic zero, giving the asserted
\(\chi(S)\).

Substitution of (4) into (3) proves the first two lines of (1).
For the last, use
\[
 b_0(\partial F)=b_0(F)+b_1(F),\qquad
 \chi(F)=b_0(F)-b_1(F)
\]
by planarity, then the orientable surface formula for genus
summed over components. This yields exactly \(2(b_1(R)-r_1)\).

## 4. Interpreting the two obstructions

By the deformation retract, \(b_0(R)-r_0\) counts components
of \(\mathcal R\) disjoint from the two end slices.
Such a component is a component of the entire open recollapse
domain, with \(K\)'s confined to the band. In fact any path to
the outside would first meet an end slice, and open connected
domains are path connected. Hence the finite-wing test of
[the maximum theorem](ADS_MAXIMUM.md#3-consequences-for-open-domains)
applies.

For the second count consider the closed exterior
\(E_\epsilon=\mathbb R^3\setminus\operatorname{int} R\) for
the domains (2). As \(\epsilon\) decreases to zero, these sets
decrease to
\(E_0=\mathbb R^3\setminus\operatorname{int}_{\mathbb R^3}\mathcal R\).
For \(0<\epsilon'<\epsilon\) sufficiently small, each component
of \(E_\epsilon\) contains a component of \(E_{\epsilon'}\).
Indeed any point in the difference can be moved to
\(\Psi=-\epsilon'\) by increasing \(\Psi\) inside the compact
intervening strip. This path stays in \(E_\epsilon\).
Since both exteriors have the same finite component count by
section 3, inclusion gives a bijection of components.
Take a sequence \(\epsilon\downarrow0\) and compactify at infinity.
The unbounded component at each stage contains the exterior
of a common large ball. Thus the nested intersections are
connected by compactness, are mutually separated, and exhaust
the compactified \(E_0\). Removing infinity leaves the unbounded
component connected because it contains the entire exterior of
that ball. For example any separation after removing infinity
would have one part disjoint from the exterior and hence still
give a separation before removal. Thus \(E_0\) has exactly
\(b_2(R)\) bounded components. Each avoids the two end planes,
which are in the unbounded component.

Finally if \(K_2\) is in the near-extremal range there is exactly
one upper boundary circle, capped by one disk in the
[upper limit construction](TAIL_BANDS.md#5-including-the-upper-limit).
This circle belongs to the component that also meets the lower
level through the two connecting rectangles. Capping it
changes neither the component counts in (1) nor the sum of
genera. This proves the assertion for the upper strip.
