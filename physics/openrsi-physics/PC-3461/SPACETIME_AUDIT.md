# Negative Λ · Continuation of spacetime isometries and lens-space descent

The [original question](sources/PC-003461.json) prescribes a compact
section and its fields. A near-horizon metric on the full Gaussian-null
coordinate product and a continuation across that product's coordinate
boundary have different groups of global isometries. Here we give a
complete continuation, its individual isometries and an extension test
for each specified local isometry germ. This includes the non-affine
solutions and allows maps moving the horizon.

**Results.** The usual negative-Λ near-horizon product embeds in a
geodesically complete analytic metric over the simply connected
anti-de Sitter plane. On the spherical cover of this continuation every
local isometry germ between two such metrics extends uniquely to a global
isometry. On a lens space a specified germ can fail to descend, with
the exact obstruction in §4. In particular **every** local self-isometry
germ of a non-affine profile of even oscillation order globalizes on
this continuation, for every compatible lens label.

The [existing classification](LENS_SPACES.md) of the profile and
lens label is unchanged. It remains a necessary condition even for
isometry between arbitrary connected geodesically complete analytic
extensions of the full products. Arbitrary additional identifications
of base coordinates are separate global choices, as explained in §5.

## 1. A complete analytic continuation

Use common units with \(\Lambda=-1\), \(c=1\), \(x\in[-1,1]\)
and \(\omega(0)=0,\ \omega'>0\). Constant metric rescaling handles
any fixed negative \(\Lambda\). Write \(Y\) for the section on the
sphere or on an allowed lens quotient, and let \(E\) denote the first
adapted generator. Thus
\[
   h=-d\log G+\gamma(E,\cdot)/G .
\]
The flow \(T_a\) of \(E\) exists for every real \(a\), preserves
\(\gamma,G\), and need not have a common period. On a base \(B\)
with metric \(g_B\) and one-form \(A\), use the metric
\[
   g((u,w),(u,w))=G(y)g_B(u,u)+
         \gamma_y(w+A(u)E,w+A(u)E) .                         \tag{1}
\]
In the original coordinates \(g_B=2\,dv\,dr-r^2dv^2,\ A=r\,dv\).
The Gaussian-null radial coordinate is \(R=G r\). Use the continuation
\[
 B=\{(\tau,s)\mid \tau\in\mathbb R,\ -\pi/2<s<\pi/2\},\qquad
 g_B=\sec^2s(-d\tau^2+ds^2),\qquad A=\tan s\,d\tau .
\]
This is the universal cover of the hyperboloid \(Z\cdot Z=-1\)
in signature \((-,-,+)\), via
\(Z=(\sec s\cos\tau,\sec s\sin\tau,\tan s)\).
On \(U=\{|\tau+s|<\pi\}\) set
\[
 v=\tan((\tau+s)/2),\qquad
 r=2(\tan s-v)/(1+v^2),\quad
 \chi=\log(\cos^2((\tau+s)/2)/\cos s).
\]
These coordinates range bijectively over the full real plane.
The base metric agrees and \(r\,dv=A+d\chi\). Hence sending the old
fiber point \(y\) to \(T_{\chi}y\) gives the isometric embedding into
\(U\times Y\). Analyticity uses the [axis germs](ADS_VERIFICATION.md),
the twist quadrature with \(P>0\) and the [disk filling](LENS_SPACES.md).
In disk coordinates the coefficients are analytic in the squared
radius and the regular cone condition cancels the apparent singularity
of the radial and angular terms. The Einstein equation continues by
analyticity.

**Geodesic completeness.** For an affinely parametrized geodesic
\(\lambda(t)=(b(t),y(t))\), put \(w=\dot y+A(\dot b)E\).
The constants \(p=\gamma(E,w)\) and \(g(\dot\lambda,\dot\lambda)\)
come from the Killing field \(E\) and the geodesic equation, respectively.
Varying the two base coordinates in the kinetic Lagrangian yields
\[
 g_B(\nabla_t(G\dot b),X)=p\,dA(X,\dot b).
\]
Indeed the momentum in base coordinate \(i\) is
\(G(g_B)_{ij}\dot b^j+pA_i\).
Define \(J\) by \(g_B(Ju,X)=dA(X,u)\). It is parallel and \(J^2=1\).
With \(d\sigma/dt=1/G\) the projected velocity \(V=db/d\sigma\)
satisfies \(\nabla_\sigma V=pJV\), so \(C=g_B(V,V)\) is constant.
On the hyperboloid with \(W=JV\) the equations become
\[
      Z'=V,\qquad V'=CZ+pW,\qquad W'=pV .                    \tag{2}
\]
The normal term in the middle equation follows by twice differentiating
\(Z\cdot Z=-1\). The last equation uses \(g_B(V,W)=0\).
This linear system extends for all \(\sigma\), preserving the Gram
matrix \(\operatorname{diag}(-1,C,-C)\), also at \(C=0\).
It gives a base path with smooth lift to \(B\) on every finite interval.

Compactness gives positive lower and upper bounds for \(G\).
Hence a finite \(t\)-interval gives a bounded \(\sigma\)-interval,
with base point and velocity in a compact set. The identity
\(\gamma(w,w)=g(\dot\lambda,\dot\lambda)-C/G\) bounds \(w\), and
therefore \(\dot y\), since \(A,E\) are bounded on the relevant compact
sets. The geodesic stays in a compact part of the tangent bundle on
every finite interval and extends by the ordinary continuation theorem.
This proves completeness for timelike, spacelike and null geodesics.
A complete connected metric cannot be an open proper isometric subdomain
of a connected smooth metric of the same dimension. A short geodesic
from inside to a boundary point in a convex normal neighborhood would
contradict completeness at its first exit.

## 2. Every local isometry on the sphere continues

Let the source and target be two metrics (1) on \(B\times S^3\),
with possibly different profiles. A local isometry preserves the
vertical tangent spaces by the [curvature splitting](NEGATIVE.md)
and [boost argument](LENS_SPACES.md#3-why-moving-the-horizon-gives-no-further-identifications).
Indeed \(dh\) is nowhere zero since
\(|\star(h\wedge dh)|=\sqrt K/G^3>0\).
The same argument works in any base gauge, since the base has curvature
\(-1\) and \(dA\) is the signed area form. Thus on a product neighborhood
the map is \((b,y)\mapsto(F(b),\phi_b(y))\).

The horizontal metric gives equality of the leaf logarithmic derivatives
of the warps. The vertical bracket of horizontal lifts, divided by
horizontal area, gives \(E/G\) up to the orientation sign
\(\delta\) of \(F\). Consequently each leaf map is a local pair
isometry after simultaneous inversion \(I\) of the two target angles
if \(\delta=-1\). This inversion preserves the section metric and warp
and negates \(E\).

We need continuation of the **given germ**. Choosing an
equivariant substitute would leave that question open.

* For a varying warp, choose a regular level patch inside the germ.
  The [local pair comparison](LENS_SPACES.md#2-isometries-on-the-cover-and-descent)
  makes the angle map affine, independent of \(x\), and gives
  \(x'=\epsilon x\), \(\epsilon=\pm1\), by analyticity and the two
  simple zeros of \(Q/G\). The warps agree up to a constant, which
  is one because \(Q''=-2+6G\) in this gauge. The pair map thus
  preserves \(E\). Its constant angular linear part satisfies the
  Gram identity on the entire open interval by analyticity. At the
  midpoint the second adapted vector is orthogonal to \(E\) and its
  length is fixed by the determinant. Its image must be the second
  target vector up to sign. Since \(\omega'>0\), the sign is
  \(\epsilon\). In the signed collapsing angles the linear part is
  the identity or \((\theta_-,\theta_+)\mapsto(-\theta_+,-\theta_-)\).
  Both extend on the sphere, as does any constant translation.
* A constant warp has constant twist scalar and cannot match a
  varying warp on an open set. Here \(|h|^2=2(1/G-1)\) fixes the warp.
  The [homogeneous formulas](POSITIVE_ISOMETRIES.md#global-identifications)
  recover the unit round metric and signed contact form. A local round
  isometry is the restriction of an orthogonal map, by matching one
  point and its tangent frame and following radial geodesics. Equality
  of the contact forms on the patch forces the orthogonal map to commute
  with the complex structure, since the corresponding linear identity
  holds on an open patch of the sphere. The extensions are exactly
  \(U(2)\) in \((z_1,\overline z_2)\). They preserve \(E\).

An isometry agreeing on an open subpatch agrees on the entire connected
germ by uniqueness along geodesics. This covers axis and critical-level
germs. Undoing the possible inversion gives
\[
  G'\circ\phi_b=G,\qquad (\phi_b)_* E=\delta E'.
\]
In particular \(F\) is a local isometry of \(g_B\). Matching the
hyperboloid position and tangent frame gives a linear ambient isometry
in \(O(2,1)\). Lift it to \(B\) with the prescribed value. This
extends \(F\) uniquely and globally. In this argument the lifted
ambient map has an inverse obtained from the inverse ambient map
with the corresponding choice of lift.

Preservation of the horizontal lifts \((X,-A(X)E)\) gives
\[
       \partial_X\phi_b=(\delta A-F^*A)(X)E' .
\]
The one-form on the right is closed and \(B\) is simply connected.
For any primitive \(\psi\), the original germ therefore extends as
\[
     (b,y)\longmapsto \big(F(b),T'_{\psi(b)}D(y)\big).            \tag{3}
\]
Here \(D\) is one fixed pair isometry composed on the target with
\(I\) if \(\delta=-1\), after absorbing a constant translation.
Conversely substitution into (1) proves that every such map is
an isometry. The extension is unique by geodesic uniqueness.

**Pointed version.** For two specified spacetime points in varying
profiles, a germ taking one point to the other exists precisely when
some allowed continuous profile comparison also satisfies
\(x'=\epsilon x\) at those points. This includes the axes. Necessity
follows from the continuation, including by continuity at a critical
level. For sufficiency, the base is transitive and the phase torus
is transitive on each orbit, even the collapsing orbits. For equal
constant profiles no point restriction is needed since the unitary
group is transitive on the sphere. These germ criteria ignore the
lens labels, by lifting neighborhoods. For a global map on the
completed quotients one must also impose the descent test below on
the same fiber transformation.

## 3. The global group and the original coordinate product

Let \(\mathcal P(Y)\) be the group of pair isometries of \(Y\).
There is a split group formula
\[
  \operatorname{Isom}(B\times Y,g)=
  \mathcal P(Y)\rtimes\operatorname{Isom}(B,g_B).
\]
The base group acts trivially when \(\delta=1\) and by conjugation
with \(I\) when \(\delta=-1\). This includes base maps reversing
time. To verify splitting, use the Lorentz frame
\((\cos s\,\partial_\tau,\cos s\,\partial_s)\) on \(B\).
Its connection matrix is \(A J\), where \(J\) interchanges the
frame vectors. In this frame write uniquely
\[
  dF=\exp(\psi_F J)\operatorname{diag}(\epsilon,\epsilon\delta),
  \qquad \epsilon=\pm1 .
\]
The connection equation for this matrix \(M_F\) is
\(dM_F+F^*A\,J M_F=M_F A J\).
It gives \(d\psi_F=\delta A-F^*A\), and multiplying matrices gives
\(\psi_{F_1 F_2}=\psi_{F_1}\circ F_2+\delta_1\psi_{F_2}\).
Thus (3) with \(D=I^{(1-\delta)/2}\) is a group section, since
\(I T_a I=T_{-a}\). Pair isometries commute with every \(T_a\).
Formula (3) and the descent below identify the entire kernel.

For a nonconstant warp on a lens quotient of order \(\ell\), the
kernel is the phase torus modulo the deck group, enlarged by the
signed exchange precisely when the profile equals its reflection
and \(q^2=1\bmod\ell\). For a constant warp it is
\(N_{U(2)}(\Gamma)/\Gamma\), with \(\Gamma\) the deck group.
Here the normalizer is all of \(U(2)\) for a scalar generator
(\(q=-1\bmod\ell\)), and otherwise the diagonal torus enlarged by
the exchange precisely for \(q^2=1\bmod\ell\). On the sphere all
residue conditions are vacuous.

**Restriction to the whole Gaussian-null product.** An isometry
onto another such product lifts to the covering strips and its germ
continues as in §2, necessarily mapping \(U\) onto \(U\).
It cannot interchange the null foliations. The two boundary lines
of \(U\) in \(B\) both have \(\tau+s\) constant, whereas an interchange
would send them to lines of constant \(\tau-s\). Thus \(\delta=1\).
In \((v,r)\) coordinates the base transformation has
\(\bar v=f(v),\ \bar r=r/f'(v)+j(v)\), from preservation of the
\(v\)-foliation and of the cross coefficient. The \(dv^2\) coefficient
gives
\[
 j=-f''/(f')^2,\qquad dj/d\bar v=j^2/2.
\]
Since \(\bar v\) ranges over \(\mathbb R\), a nonzero solution of
the latter equation would have a pole. Therefore
\(\bar v=a v+b,\ \bar r=r/a\) with \(a\ne0\).
The form \(r\,dv\) is unchanged, so the angular shift in this gauge
is constant. In Gaussian-null coordinates the full product group is
\(\operatorname{Aff}(\mathbb R)\times\mathcal P(Y)\), in agreement
with [the Lean result](GLOBAL_VERIFICATION.md#isometry-and-kerr-recognition).
General base isometries in (3) can move the horizon.

## 4. When does a given germ descend?

Take two lens sections of orders \(\ell_1,\ell_2\) with labels
\(q_1,q_2\), and lift a local spacetime isometry germ to their
spherical covers. For its extension (3), the exact condition for
descent to a globally defined local isometry on the completed
products is
\[
                  D\Gamma_1D^{-1}\ \subseteq\ \Gamma_2 .       \tag{4}
\]
Indeed the translations \(T'_a\) commute with all angular deck
transformations. A descended map lifts back to the unique extension
on the simply connected products, proving necessity. Conversely
(4) gives a covering of degree \(\ell_2/\ell_1\). Global isometry
requires equality. This test is unchanged by the choice of lifts.
It also applies to the unextended products for a germ whose continued
base isometry maps the strip onto the strip.

Explicitly \(\ell_1\mid\ell_2\) is necessary. The unique subgroup
of order \(\ell_1\) of the target deck group is generated by raising
its generator to \(\ell_2/\ell_1\), reducing \(q_2\) modulo \(\ell_1\).
Simultaneous inversion normalizes that group. Thus in the varying
case (4) requires and suffices that
\[
 \begin{array}{ll}
 q_1=q_2\pmod{\ell_1} & \text{for the ordered comparison},\\
 q_1 q_2=1\pmod{\ell_1} & \text{for the reversed comparison}.
 \end{array}
\]
This follows by applying the actual angular map to the generator,
using \((-q_1,-1)\) in the reversed case. The conditions are
vacuous for \(\ell_1=1\).

In the homogeneous case remove \(I\) as necessary and use the
unitary matrix of the given germ. The source generator has eigenvalues
\((\zeta,\zeta^{-q_1})\) for \(\zeta=\exp(2\pi i/\ell_1)\).
If scalar, the target subgroup must be scalar too, and any such
unitary matrix works. Otherwise both generators must have distinct
eigenvalues, and the matrix must preserve or interchange the two
coordinate lines. The corresponding congruence is exactly the
ordered or reversed one above.

For example, at a non-affine profile with even oscillation order,
reflection is impossible. It would make \(G'''\) odd, forcing a
zero at zero and all other interior zeros in pairs. There are
only finitely many such zeros by the [mode equation](ORDER_ZERO.md)
and regularity at the axes. Hence every local self-isometry germ
descends on the completed product. For a reflection-symmetric
varying profile on \(L(7,2)\), a germ exchanging axes cannot descend
since \(2^2\ne1\bmod 7\). At a homogeneous profile every germ descends
if and only if the generator is scalar. Otherwise a unitary matrix
mixing the two eigenlines supplies a counterexample.

## 5. What if the global extension is left unspecified?

Let \(M\) be any **connected geodesically complete real analytic**
spacetime containing the full product as an isometric open subdomain.
Its universal cover is isometric to \(X=B\times S^3\) with the
same profile. Here is a direct continuation argument. Between connected
simply connected complete analytic metrics, an isometry germ at a
point extends over any normal ball at that point by
\[
     \exp_{f(p)}\circ df_p\circ\exp_p^{-1}.
\]
Completeness of the target defines the expression on the whole ball.
The analytic metric identity holds on the ball since it holds on a
neighborhood of the center, so the differential remains invertible.
Along a compact path one may use a uniform positive size of source
normal neighborhoods in an auxiliary Riemannian distance. This follows
from the inverse function theorem near the zero section and a finite
cover of the path. Thus the germ continues along every path. Uniqueness
on overlaps near each step and subdivision of a homotopy give path
independence on a simply connected source. Apply this to the inverse
germ as well. The two global maps compose to the identity, since they
do so on a neighborhood. This argument applies to the universal cover
of \(M\), which is complete by path lifting, and \(X\) from §1.

Consequently the marked extensions have the following presentation.
Choose the universal-cover identification to match the given product
embedding on a germ. Write \(\widehat U=U\times S^3\) in \(X\). The
deck group \(\Delta\) is a free properly discontinuous group of
isometries of \(X\) satisfying
\[
 \Gamma\subseteq\Delta,\qquad
 d\widehat U\cap\widehat U=\varnothing
                \quad(d\in\Delta\setminus\Gamma),              \tag{5}
\]
where \(\Gamma\) is the original lens group. In fact the product
embedding precomposed with the strip covering coincides on the
whole strip with the universal covering map by uniqueness from
the germ. Its fibers on the strip are exactly \(\Gamma\)-orbits.
Each \(\gamma\in\Gamma\) thus agrees there with a deck transformation,
by uniqueness of lifts. If a translate intersects the strip, freeness
forces the translating element to be that element of \(\Gamma\).
Conversely (5) gives the embedded product in a complete quotient.

Unmarked isometries of these quotients correspond to isometries of
the models (3) conjugating their deck groups, by lift and descent.
The kernel of \(\Delta\)'s action on \(B\) is precisely \(\Gamma\)
by (5). It follows that even such an unmarked isometry must conjugate
the original lens groups, giving the same profile and label restrictions
as §4. When no further base identifications are made, these restrictions
suffice.

### The possible projected deck groups

Put \(H=\Delta/\Gamma\), acting faithfully on \(B\). Up to isomorphism
the only possibilities are
\[
        1,\qquad C_2,\qquad \mathbb Z,\qquad
        \text{or}\quad D_\infty=\mathbb Z\rtimes_{-1} C_2 .
\]
This lists abstract groups on the base. The conjugacy test above
still applies to the actual lifts. If a time orientation is required,
only the trivial and infinite cyclic groups occur. All four possibilities
are realized for every profile and every lens group if one admits
Lorentzian manifolds without a time orientation.

Indeed the translates of \(U\) by different elements of \(H\) are
disjoint by (5), since the lifted translates contain whole fibers.
Every translate has the form
\[
          |\tau+\sigma s-a|<\pi,\qquad \sigma=\pm1 .
\]
To see this, a base isometry preserves or exchanges the two null
foliations. The coordinate \(\tau+s\) composed with its inverse is
therefore a function of one null coordinate \(u=\tau+\sigma s\),
with nonvanishing derivative. The levels of \(u\) are connected
and the function is onto, so it is a diffeomorphism of the line.
By §2 the base isometry lifts a hyperboloid isometry. It conjugates
\(\tau\mapsto\tau+2\pi\) to that translation or its inverse.
Consequently the function takes \(u+2\pi\) to its value at \(u\)
plus or minus \(2\pi\), proving the asserted strip width.

The intersections with \(s=0\) are disjoint intervals of length
\(2\pi\), giving a locally finite linear order on the orbit of
strips. This order is preserved by time-preserving maps and reversed
by time-reversing ones. Indeed the strips are in the same vertical
order at each \(s\) by disjointness and continuity. From an earlier
strip there is a future timelike path to a later one along \(s=0\).
No such path goes back, since the null coordinate defining the
earlier strip is already above its upper boundary in the later
strip and both null coordinates increase on future timelike curves.

The action on this ordered orbit is free and transitive. On a finite
chain only the identity and reversal are possible, so its size is
at most two. A nonidentity element in the two-strip case reverses
time. An infinite chain with these spacings has finitely many
elements between any two given ones. Transitivity excludes endpoints
since maps preserving or reversing the order send endpoints to
endpoints. The chain thus has order type \(\mathbb Z\). Its permutations
preserving or reversing order are translations or reflections.
An infinite subgroup contains a nontrivial translation. Its translation
subgroup is infinite cyclic, and adjoining any reflection gives the
infinite dihedral case. Finally a timelike vector in (1) projects to
a timelike vector on \(B\), and the horizontal lift of a timelike base
vector is timelike. The two time orientations on the cover are exactly
those induced by the two on \(B\). Thus a time orientation descends
exactly when every element preserves base time orientation. For the
one-strip case \(H\) is trivial.

**Free examples with time reversal.** Write \(\ell=|\Gamma|\) and
choose an odd representative \(q'\equiv q\bmod\ell\) prime to
\(2\ell\), taking \(q'=1\) on the sphere. Such a representative
exists by adjusting parity when \(\ell\) is odd. In the ordered
angles let \(D\) translate by \(2\pi(1,q')/(2\ell)\).
Then \(D^2\) generates \(\Gamma\) and every nonidentity power of
\(D\) acts freely on the sphere. Put
\[
 S(\tau,s,y)=(2\pi-\tau,-s,Dy),\qquad
 T(\tau,s,y)=(\tau+4\pi,s,y).
\]
Both preserve \(g_B,A\) in their base parts, and their angular parts
preserve the section fields. The group generated by \(S\) satisfies
(5) and projects to \(C_2\). The group generated by \(S,T\) projects
to \(D_\infty\), since \(STS^{-1}=T^{-1}\) and \(S^2\) generates
the lens subgroup. Its strips have centers \(4\pi j\) and
\(4\pi j+2\pi\), \(j\in\mathbb Z\). The action is properly
discontinuous by the translation spacing and finiteness of the angular
group. Elements with reflecting base have an odd power of \(D\)
as angular part, hence are free even over a fixed point of the base.
Nonzero translations are free on the base and the remaining nonidentity
elements are free deck transformations on the section. These examples
are not time orientable.

### Uniqueness with time orientation and chronology

Every **infinite** \(H\) forces a closed timelike curve in the
extension. Choose a lift \(d\in\Delta\) acting by a positive shift
of the ordered orbit, and a point \(p=(0,0,y)\) over \(U\).
Writing \(d^j p=(\tau_j,s_j,y_j)\), one has \(\tau_j\to+\infty\)
since the strip centers tend to infinity and
\(|\tau_j-a_j|<3\pi/2\) in the strip centered at \(a_j\).
For \(j\) large join \((\tau_j-2,0)\) to \((\tau_j,s_j)\)
by a straight timelike base segment, using \(|s_j|<\pi/2<2\).
Lift it horizontally backwards from \(d^j p\). Its initial fiber
point can be reached from \(y\) during \(0\le\tau\le\tau_j-2\)
at \(s=0\) by a constant-speed minimizing section geodesic. Its speed is at
most \(\operatorname{diam}(S^3,\gamma)/(\tau_j-2)<\sqrt{\min G}\)
for large \(j\), so (1) makes this first part timelike as \(A=0\)
there. Both segments are future directed. Their projection is a
closed piecewise timelike curve, with corners smoothable inside
the future cones since \(d\) preserves time orientation.

It follows that a **time-orientable chronological** extension in
the class of §5 must have \(\Delta=\Gamma\). Conversely the product
\(X/\Gamma\) admits \(\tau\) as a time function and is complete
by §1. It is therefore the unique extension in this restricted
class up to isometry. No assumption of spacetime chronology or geodesic
completeness is needed for the original compact-section classification.

If extra identifications are allowed, equal section data alone need
not give isometric analytic completions. For instance, add the generator
\((\tau,s,y)\mapsto(\tau+2\pi j,s,y)\), for a positive integer \(j\).
This satisfies (5). Distinct \(j\)'s are inequivalent, since every
base isometry lifts a hyperboloid isometry and therefore conjugates
the fundamental \(2\pi\) deck translation to itself or its inverse.
These examples have closed timelike curves at \(s=0\). They illustrate
the extra global choice and impose no condition on the [original
compact-section problem](sources/PC-003461.json). No continuation to
a black-hole exterior is asserted.

## Verification

Run `python3 -B spacetime_audit.py` with SymPy. The [checks](spacetime_audit.py)
verify the strip, frame and transport identities and exercise the
residue tests through order 128. See [the replay](spacetime_audit_replay.txt).
The continuation, completeness, splitting and general descent arguments
above are written proofs outside Lean. The earlier [formal verification](GLOBAL_VERIFICATION.md)
concerns the original Gaussian-null product.
