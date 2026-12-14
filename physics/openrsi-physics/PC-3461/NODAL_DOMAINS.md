# Counting detached components with open sets of initial data

Take ordered axes, \(\Lambda=-1,\ c=1\), and unit left slope.
A component of the non-affine solutions is **detached** if its
closure in the regular problem misses the affine family. Solve from
a regular left axis and retain only the shots ending at a **singular
simple cap** on the right. This is an open set \(\mathcal V\) of
triples
\[
  0<g=G(0)<1,\qquad p=P(0)>0,\qquad 0<K<K_*=32/729 .
\]
It contains no solutions of the original two-axis problem. Its
membership has a finite, strict test using only the initial value
problem. No shooting derivatives are needed.

Write \(\mathcal V_\xi\) for the part with sign \(\xi\) of
\(G'''(0)/G(0)\). Use subscripts \({\ge k}\) and \(k\) for a
restriction to \(K\ge k\) and to \(K=k\), respectively. Homology
uses rational coefficients and finite chains. The argument allows
infinite ranks. The [all-angle result](FULL_PROJECTION.md#4-angular-transitions-and-the-finite-remainder)
and [fixed-order finiteness](ADS_PASSAGE.md) now imply finiteness
of all three counts below.

**Theorem.** For either sign, the following hold simultaneously
for every sufficiently small \(k>0\).

| Detached components of sign \(\xi\), summed over all orders | Exact count |
|---|---|
| Compact | \(b_2(\mathcal V_\xi)\) |
| Reaching arbitrarily small positive \(K\) | \(\dim\ker[H_1((\mathcal V_\xi)_k)\to H_1((\mathcal V_\xi)_{\ge k})]\) |
| All | \(b_2((\mathcal V_\xi)_{\ge k},(\mathcal V_\xi)_k)\) |

Consequently **general signed connectivity at every order is
equivalent to one relative homology group vanishing**,
\[
             H_2(\mathcal V_{\ge k},\mathcal V_k)=0
              \quad\text{for all sufficiently small }k>0.        \tag{1}
\]
The same criterion holds with “arbitrarily small” in place of
“all sufficiently small”. There is also a separate formula for
each order in §3. These are written results outside Lean. They do
not establish vanishing. The cutoff in (1) is existential.

## 1. Finite decisions from one end

Let \(R=Q_x\) and
\[
 \lambda=K/(2gp)-2(1-g)(p-g),\qquad e=-10\lambda/3 .
\]
Use the [regular germ](ADS_RAYS.md) with \(G_x(0)=p-2g(1-g)\),
\(G_{xx}(0)=\lambda,\ Q(0)=0,\ R(0)=1\). Divide the mode by
\(e\) to write
\[
 \begin{split}
 G_{xx}&=eY,\qquad R_x=6G-2,\qquad Y_x=Gw,\\
 Qw_x+3Rw&=-10Y,\qquad w(0)=1,\qquad Y(0)=-3/10 .
 \end{split}                                                     \tag{2}
\]
Thus \(G'''/G=ew\). At \(e=0\) use (2) itself for the divided
mode. Interior zeros of \(w\) are simple by uniqueness. Write
\(j\) for their count up to a cut where \(w\ne0\).

The [cap trichotomy](ADS_REFLECTION.md#1-a-trichotomy-in-the-whole-cap-strip)
gives escape, a second simple cap, or the stable and double-end
alternatives. Escape is certified at a finite point by
\(G>1,\ G_x>0,\ R>0\). To treat the other alternatives put
\(dx/ds=\sqrt Q,\ Z=Q^{7/4}w\). Differentiating (2) gives
\[
 Z_{ss}+VZ=0,\qquad
 V=\frac{35G}{2}-\frac52-\frac{35R^2}{16Q}.                       \tag{3}
\]
On a stable or double-end shot \(s\to\infty\),
\(G\to m\in(1/3,1/2)\), \(R^2/Q\to4(3m-1)\), including
the constant upper shot. Thus \(V\to(25-35m)/4>0\). Sturm
comparison gives arbitrarily many zeros before finite cuts.

At a simple right cap a regular mode has a finite nonzero
endpoint value and \(Z\to0\). On a non-affine singular shot
the [cap asymptotics](ADS_ISOLAS.md#2-a-bounded-nodal-chamber)
give \(ew\sim-a(a-1)(a-2)(\ell-x)^{-3}\), where
\(a=1-\cos\tau+\sin\tau/\sqrt3\) and \(0<|\tau|<\pi/6\).
The coefficient is nonzero. For an affine shot returning to
a simple cap, \(G\) is linear and stays positive at that cap
by these same exponents. It is a regular profile. Its divided
mode may be singular. In that case reduction of order against
the regular mode \(w_r\) gives
\(w_r\int Q^{-4}w_r^{-2}\,dx\) as a second solution near
the cap, again with a nonzero inverse-cube leading term.
In either singular-mode case \(|Z|\to\infty\). There are only
finitely many interior zeros at any simple cap.

### A uniform stopping rule

At a finite point require
\[
           R<0,\qquad 32Q<R^2,\qquad 60QG<R^2 .                 \tag{4}
\]
These three strict inequalities persist to a simple right cap
and \(V<0\) for the whole remaining interval. Conversely (4)
eventually holds before every simple cap, since
\(R\to-\kappa<0\) and \(QG\to0\) by the exponent range.

To prove persistence set \(b=-R,\ B=Q/b^2,\ C=QG/b^2\), and
\(dy/dx=b/Q\). Use \(F=Q(\log G)_x,\ T=Q(\log(GP))_x\).
The [completed energy square](ADS_SPHERE.md#1-every-past-end)
gives
\[
 \tfrac34(F+b)^2\le (F+b)^2-(F+b)(T+b)+(T+b)^2
       = b^2-Q(6G+P/G+K/(GP^2)-4)\le b^2+4Q .
\]
Hence \(F/b\le-1+\sqrt{4(1+4B)/3}<1/4\) while (4) holds.
Now
\[
 (\log b)_y=2B-6C,\qquad
 (\log B)_y=-1-4B+12C<-4/5,\quad
 (\log C)_y=(\log B)_y+F/b<-11/20 .
\]
The bounds improve and \(b\) stays bounded above and away
from zero by integrability. Finite \(y\) has \(Q>0\), with
bounded logarithmic derivatives by the energy square, so
continuation applies. As \(y\to\infty\), \(Q\) decays like
\(e^{-y}\), \(dx/dy=Q/b\) is integrable and the slope limit
is strictly negative. Equation (3) gives the asserted sign.

In this tail a nontrivial \(Z\) has at most one zero. After a
zero, \(|Z|\) increases strictly and the mode cannot be regular.
The same conclusion holds immediately, with no further zero, if
\[
                  w(-40Y-5Rw)>0 .                              \tag{5}
\]
Indeed this is exactly \(ZZ_s>0\). A diverging mode eventually
satisfies (5) by convexity of its absolute value after its last
zero. Thus a shot with \(e\ne0\) belongs to \(\mathcal V\)
**if and only if** some finite cut satisfies (4) and (5).
At such a cut \(j\) is the final count.

## 2. Two open sets for each order

Fix a sign \(\xi\), so \(X=\{\operatorname{sgn} e=\xi\}\) in
the initial strip. Use either the entire \(X\) or its truncation
\(X_{\ge k}\). Write \(S_n\) for the non-affine regular shots of
order \(n\) there. Define the following relatively open sets.

* \(H_n\) consists of escaping shots and those with at least
  \(n+1\) interior mode zeros.
* \(L_n\) consists of shots passing (4) at a cut with \(j<n\),
  or passing (4) and (5) with \(j=n\).

All tests are open by finite continuation, using simplicity
and choosing nonzero cut values. In \(L_n\), the first test
allows one further zero only if the mode is singular at the
right cap. The simple-end analysis and the infinite oscillation
alternative give the disjoint partition
\[
 X\setminus S_n=L_n\sqcup H_n .                                  \tag{6}
\]
In fact \(L_n\) consists precisely of lower-order regular shots
and singular shots with at most \(n\) zeros. The same finite
tests work across \(e=0\) in the unsigned ambient space with
the affine resonances counted by the divided mode.

Write \(V_j\subset\mathcal V_\xi\) for shots with exactly
\(j\) zeros. These form a disjoint open partition of
\(\mathcal V_\xi\). From (6),
\[
 V_0=L_0,\qquad
 V_{j+1}=H_j\cap L_{j+1},\qquad H_j\cup L_{j+1}=X.                \tag{7}
\]
This last open cover is the reason one can remove all order
parameters from (1).

## 3. Counting without regularity assumptions on the zero sets

Use ordinary homology relative to the bottom plane \(K=k\)
for truncated sets, and absolute homology for untruncated sets.
Denote the corresponding rank in degree two by \(\rho\).
Then
\[
 \boxed{\quad
 \#\{\text{compact connected components of }S_n\}
                =\rho(L_n)+\rho(H_n).
 \quad}                                                         \tag{8}
\]
Here compactness is taken in the chosen space, which omits
the affine boundary and includes the bottom plane if present.
In particular a component ending at the cut can be counted.

Indeed the affine threshold is
\(p_A=(g+\sqrt{g^2+K/[g(1-g)]})/2\).
In coordinates
\((\log(g/(1-g)),\log(\xi\log(p/p_A)),\log K)\)
the ambient space is homeomorphic to \(\mathbb R^3\) or a
closed half-space. The bottom plane, if present, is exactly its
boundary. In both cases \(H_c^0(X)=H_c^1(X)=0\), for instance
by one-point compactification. The closed set \(S_n\) is locally
subanalytic by [local matching and compactness](ADS_RAYS.md#1-local-and-global-control-of-the-sets),
also after cutting by a level. In particular it is locally
path-connected and its components are open in it. Compactly
supported cohomology in degree zero counts precisely its
compact components. With \(O=X\setminus S_n\), the compact
support exact sequence and Poincaré–Lefschetz duality give
\[
 H_c^0(S_n)\ \simeq\ H_c^1(O)\
       \simeq\ H_2(O,O\cap\partial X).
\]
The disjoint union (6) proves (8), even for isolated matches or
singular intersections. There is no assumption that a matching
function changes sign.

The homology of \((X,\partial X)\) vanishes in degrees two
and three in both conventions. Relative Mayer–Vietoris in (7)
therefore gives
\[
 \rho(V_0)=\rho(L_0),\qquad
 \rho(V_{j+1})=\rho(H_j)+\rho(L_{j+1}).
\]
Summing by direct sums of chain complexes proves the count over
all orders. In particular a cycle of nonzero class in a **single**
\(V_j\) forces a compact component of order \(j-1\) or \(j\),
only \(0\) if \(j=0\), in the chosen space. This conclusion
localizes the test even when the full group has infinite rank.

## 4. Why a single lower cut works

At fixed order positive-strip compactness holds after adjoining
the resonances. The [local extra sheet](BIFURCATION.md)
has a single sign collar on each side of the connected affine
resonance curve. Thus there is one attached component per sign,
and approaching any regular affine profile makes a component
noncompact in our open sign coordinates. A compact component
in the uncut problem is detached. The only other way a detached
component can fail to be compact is by approaching \(K=0\).

Here are details to prevent spurious components after cutting.
For any fixed \(n\), take \(R\) larger than the threshold in
[the slope theorem](SLOPE_ARCS.md). Every solution with
\(|\log(k_R/k_L)|\ge R\) has a path **at its own level**
to a resonance, staying non-affine up to the final point.
This uses the signed paths in
[the fixed-level continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
and the unequal-slope counts. In particular such points cannot
belong to a compact component after truncation.

In the closed core \(|\log(k_R/k_L)|\le R\), adjoin the resonances
of the given order to the chosen sign. Mark both the resonances
and the equality faces of this core. The
[finite jet construction](ADS_COMPONENTS.md#3-finite-topology-all-the-way-to-zero-with-comparable-slopes)
is definable down to zero, including these marks. Trivialize the
map to \(K\) compatibly with the marks on \((0,\delta)\) by
definable triviality. For \(0<k<\delta\), pushing the base
coordinate up to \(\max(K,k)\) in the trivialization gives a
deformation retraction onto the truncated core, preserving all
marks and their complements. It is the identity above \(k\).

A path to a mark before clipping hence yields one after clipping.
An approach to an affine point in a positive strip can be made
by a path by local subanalyticity. A component missing both
marks even in closure at positive levels cannot leave the core.
It remains connected and nonempty after clipping by the same
retraction. Conversely, any path leaving the core first meets
an equality face, already treated. Compactness of the closed
truncated core now identifies its unmarked components missing
both marks in closure with precisely the compact components in
(8) after the cut. These correspond one-to-one to the original
detached components. The trivialization also shows that each
component reaching arbitrarily small \(K\) meets every such
cut and that a compact detached component lies above the strip.

For **all sufficiently high orders at once** the
[uniform small-level theorem](TAIL_FACES.md) supplies an entire
strip with one regular circle per level and the two marked
resonances. Its signed arcs are attached at every level and
continue as a product on compact subintervals by smooth
proper triviality with the two marks. The same clipping
argument then works with this one strip for all those orders.
Only finitely many individual cutoffs remain. This proves
the simultaneous assertion. It also proves that the number
of noncompact detached components is finite, by definability
in the finitely many remaining cores.

Finally \((\mathcal V_\xi)_k\) is open in a plane, so has
zero \(H_2\). The long exact sequence of the pair gives an
injection from \(H_2((\mathcal V_\xi)_{\ge k})\) into relative
\(H_2\) with cokernel the displayed kernel in the theorem.
To identify its rank even if both larger groups have infinite
rank, work at each order first. The pairs in (6) and the
Mayer–Vietoris isomorphisms in (7) commute with the maps
from absolute to relative homology. For absolute homology
at the cut, push the boundary of each open set slightly into
its interior by a collar. This counts precisely the compact
components in \(K>k\) by (8) there. Indeed push \(K>k\) to \(K\ge k'\) for another
\(k<k'<\delta\) by the same trivialization. There are no new
splits. A component extending to zero approaches the cut in
closure and is noncompact in \(K>k\), leaving exactly the
original compact components. The ranks per order are finite
by the core argument. Subtract there and take the direct sum.
This proves all three counts without subtracting infinite
cardinals.

## 5. A growth test that separates the high orders

Let \(V_j^*\) now include both signs of the singular shots with
\(j\) zeros, in the open angular range. Set \(B_j=b_2(V_j^*)\).
There is a nonnegative integer \(D\) such that
\[
           \sum_{j=0}^N B_j=2DN+O(1).                            \tag{9}
\]
If \(D=0\), then eventually **every** \(B_j\) vanishes. If
\(D>0\), then eventually **every pair** of successive ranks
satisfies \(B_j+B_{j+1}\ge2D\). In particular finite-dimensional
\(H_2(\mathcal V)\) alone suffices for connectivity of every
sign at all sufficiently high orders. The same conclusion follows
from vanishing at arbitrarily late consecutive pairs of indices.

Indeed write \(l_j,h_j\) for the sums over the two signs of
the absolute ranks for \(L_j,H_j\), respectively. All are finite
by (8) and §4. The [high-order component theorem](DETACHED_LEVELS.md)
gives exactly \(2D\) detached ordered components at each sufficiently
high order, all compact. Here \(D=D_++D_-\) counts the labels
at the positive extreme of the log slope ratio. Reflection supplies
the other copy. Equations (7)–(8) give
\[
 B_j=l_j+h_{j-1},\quad h_{-1}=0,\qquad
 \sum_{j=0}^N B_j=\sum_{j=0}^{N-1}(l_j+h_j)+l_N .
\]
Eventually \(l_j+h_j=2D\). This proves (9) and the consecutive
pair bound directly. It also shows that the group in (1) has
either finite rank from finitely many exceptional orders or
infinite rank with the stated linear growth. The subsequent
[high-order connectivity proof](FULL_PROJECTION.md) gives \(D=0\).
Thus \(B_j=0\) for all sufficiently large \(j\), without an
explicit cutoff or a computation of the smaller ranks.

## 6. What can be checked in finite arithmetic

A sufficient test for detachment uses a finite face-connected
union of closed cubes contained in one open sign space. Certify
every exposed face in either \(H_n\) or \(L_n\), allowing different
labels on separate boundary components. Certify an interior point
in the label opposite at least one face. By face connectivity
a path from the point to that face inside the cubes exists and must
meet \(S_n\) by (6). The component of any match found on that path cannot
leave the union and is compact. The same proof works above a cut with only the
relative boundary tested, giving compactness after clipping.
At an arbitrary cut this alone need not imply global detachment.

**One test can prove detachment at every order above a specified
index.** In the uncut test, suppose the side certified in \(H_n\)
(the point or some of the faces) passes the strict escape test
throughout the high part of the certificate. Then the same
certificate forces a compact detached
component of that sign for every \(m\ge n\). Indeed escape is
in every \(H_m\), and \(L_n\subset L_m\). This would force
\(D>0\) by (9). More generally \(\bigcup L_n\) is exactly the
open set of shots returning to a second simple cap. A compact
subset of this return set is in one \(L_n\) by a finite subcover.
Thus enclosing an escape point by a returning boundary, or a
returning point by an escaping boundary, suffices without counting
any zeros in advance. An escaping point can even be replaced
mathematically by a known stable shot. Such a shot lies in all
\(H_m\), though the finite escape certificate does not apply to it.

**Converse up to singular matches.** If a compact detached
component has even one simple matching zero (\(d\tau\ne0\)
in the three initial data), such a finite test exists in the
uncut space. Near that point the two sides have different labels. Indeed the leading divergent
coefficient of \(ew\) changes sign with the terminal cap angle,
and a cut just before the regular end leaves at most one further
zero by (4). Its count through the cut is \(n\) on both sides.
By compactness and local connectedness the component has a
relatively compact open neighborhood with closure in the sign
space meeting no other component of \(S_n\). Cover it as follows.
Take all closed cubes of a fixed sufficiently fine mesh meeting
the component, and one extra layer of neighbors in all directions.
The union lies inside that neighborhood and contains the component
in its interior. It is face-connected since the original cubes
are connected through at least corners and the extra layer fills
the intermediate faces. Its boundary therefore avoids \(S_n\).
Both labels occur inside near the simple matching zero. Choose
the one opposite some boundary point. Uniformly subdividing the
same cubes makes a cell center available in that open label,
and each boundary face small enough to lie within a strict
finite test by compactness. This proves the mathematical existence
of the certificate, independently of any particular integrator.

Consequently an undetectable compact component would have
\(d\tau=0\) throughout. It would also have semidefinite matching
Hessian everywhere. An indefinite Hessian at such a zero gives
nearby simple zeros by restricting to a two-plane of opposite
signs, dividing \(\tau\) on radius \(r\) by \(r^2\), and applying
the implicit function theorem at a simple angular zero of the
limiting quadratic form. Those zeros lie on the same component
by the isolating neighborhood. Formula (8) covers this remaining
case too. At sufficiently high orders any detached components lie
on a fixed compact angular band by [the two end strips](DETACHED_LEVELS.md).
The [nonzero full matching gradient](ADS_LAGRANGIAN.md) on that
band eliminates the singular exception. In particular **every
high-order detached component, if present, admits the finite
geometric test**.

[The interval implementation](nodal_shoot.py) uses the
[scalar Taylor expansions and tail bounds](verify_odd_peaks.py)
of [the peak calculation](ODD_PEAKS.md) with Arb balls. On each
step it proves positivity of \(G,Q\) (dividing \(Q\) by the
step coordinate at the axis) and either excludes zeros of \(w\)
or uses a fixed sign of \(Y\) to make \(Q^3 w\) strictly monotone.
It tests both step endpoints and subdivides for ambiguity.
The comparisons (4) and (5) use no asymptotic fit. A budget
failure is inconclusive. The strict finite tests are mathematical
criteria, and there is no claim that a fixed step schedule will
certify every input box.

The function `classify(g,p,K,n)` returns a low or high label.
Omit `n` to check for a singular cap with a certified count or
strict escape. `check_shell(origin,pitch,cells,witness,n)`
checks the initial sign on the entire union of a finite set of
grid cubes, the label of the center of a selected cell, and the
label on every exposed face. It also checks faces of cavities.
The result flags opposite labels, and separately indicates
whether the high label comes entirely from strict escape.

Run `python verify_nodal_domains.py` with
[the phase dependencies](requirements-phase.txt).
The replay checks the algebra, intervals and boundary tests.
It supplies neither a detached example nor a global filling
of the cycles in (1).
