# Lens-space quotients and isometries for PC-3461

The [original problem](sources/PC-003461.json) asks which smooth quotients occur and when the **near-horizon fields** on two quotients are isometric. We allow angular basis changes, orientation reversal and spacetime isometries moving the horizon. We use the standard near-horizon construction over the compact section, with no further quotient of the two base coordinates.

## Result

Fix the physical \(\Lambda\ne0\). Normalize the volume interval to \([-1,1]\) for comparisons, label the collapsing generators in order by \(v_-,v_+\), and use the signs below. The cover is \(S^3\). For every order \(\ell>1\) the possible quotients have a unit label \(q\bmod\ell\) and action
\[
  (z_1,z_2)\longmapsto(\zeta z_1,\zeta^q z_2),
  \qquad \zeta=\exp(2\pi i/\ell).
\]
Here \(z_1\) vanishes at the first axis. The cover has \(\ell=1\) and no label. Global isometry requires equal orders and matching continuous profiles. For the allowed profile comparison the complete label tests are

| Geometry and comparison | Allowed target label \(q'\) |
|---|---|
| Nonzero twist, ordered profile preserved | \(q\) |
| Nonzero twist, profile reversed | \(q^{-1}\) |
| Single rotation, increasing warp convention | \(q\) or \(-q\) |
| Homogeneous, either sign of \(\Lambda\) | \(q\) or \(q^{-1}\) |

Apply all rows whose profile conditions hold. For [positive \(\Lambda\)](POSITIVE_ISOMETRIES.md) the increasing nonconstant normalization rules out reversal between two ordered representatives. For [negative \(\Lambda\)](NEGATIVE.md) every solution has nonzero twist. Reversal takes the initial data \((g,p,K)\) to \((G_+,P_+,K)\) after resetting the first slope. Only profiles equivalent to their own reversal allow inversion at fixed ordered data. Coincident residues count once.

For example, with \(\ell=7,\ q=2\), the same ordered asymmetric profile with two rotations gives only \(2\). Its reversed profile gives \(4\). A homogeneous profile allows \(2,4\), and a single-rotation profile allows \(2,5\). This distinguishes isometry of the fields from classification of the underlying manifolds. A local isometry on small patches detects no quotient labels.

## 1. Why every compatible quotient occurs in the list

The [orbit-space argument](GEOMETRY.md#orbit-space-and-reduction) gives a principal two-torus over an interval with a rotation disk at each end. The action is effective. The two vanishing lines differ because equal lines leave infinite fundamental group. Write \(A=\det H=|dx|^2\) for the determinant of the angular Gram matrix, \(P=H_{11}\), and \(\omega=H_{12}/P\) in the interior. The first adapted generator is \(e_1=G(h+d\log G)^\sharp\). For nonzero twist take \(\omega'>0\). For single rotation take \(\omega=0\) and order the vanishing of \(P\) last.

At \(I=\pm1\), hold a generator fixed when differentiating its squared length. Smoothness requires that the generator vanish there and that \(A'(I)(|v_I|^2)'(I)=4\). The signed choices are
\[
 v_I=\frac{2\sqrt{P_I}}{|A'_I|}(-\omega_I e_1+e_2)
 \quad(P_I>0),\qquad
 v_I=\frac{2}{\sqrt{A'_I P'_I}}e_1 \quad(P_I=0).
\]
The second formula only occurs at the right single-rotation axis. There both derivatives are negative. [LensAxes](lean/LensAxes.lean) proves from the registered regularity conditions that every other regular generator is its negative or itself. Both derivatives change sign upon reversing the interval.

In proper distance \(\rho\), \(x-I=A'_I\rho^2/4+O(\rho^4)\) smoothly in \(\rho^2\). Thus \(|v_I|^2=\rho^2+O(\rho^4)\), its mixed terms and \(h(v_I)\) vanish to order \(\rho^2\), and the radial part of \(h\) is a smooth multiple of \(\rho\,d\rho\). These extend in Cartesian disk coordinates. The principal part has no further gluing parameter because the interval admits an orthogonal section and angular translations at either end extend over the disk. With angles \(\theta_-,\theta_+\) of period \(2\pi\), the covering filling is given by
\[
 z_1=\sqrt{(1+x)/2}\,e^{i\theta_-},\qquad
 z_2=\sqrt{(1-x)/2}\,e^{i\theta_+}.
\]

In turns and in this basis, every allowed period lattice \(\Gamma\) contains \(\mathbb Z^2\). It has finite index over \(\mathbb Z^2\) because a closed discrete subgroup has finitely many points in the compact unit square. Van Kampen kills the two collapsing loops, leaving \(\pi_1=\Gamma/\mathbb Z^2\). Keeping both coordinate generators primitive means exactly that each projection of this finite group to a circle is injective. This is also exactly freeness on the sphere. Necessity follows by testing the two coordinate circles, and sufficiency by using a nonzero coordinate of any point. Each projected group of order \(\ell\) is the full group of \(\ell\)-th roots of unity. There is therefore a unique generator with first phase \(\zeta\), and its second phase has order \(\ell\). Equivalently
\[
                  \Gamma=\mathbb Z^2+\mathbb Z(1/\ell,q/\ell).
\]
Conversely every such lattice is discrete and primitive for a unit \(q\). The residual torus acts effectively, as one sees on the principal orbits. [LensTorus](lean/LensTorus.lean) proves the phase-action classification on the actual sphere in \(\mathbb C^2\). [LensLattice](lean/LensLattice.lean) proves the discrete-lattice equivalence including finiteness and the converse.

**A possible different torus gives no extra quotients.** Lift the quotient torus to the universal cover. The group of all lifts is a finite extension of that torus by the deck group. Its identity component covers the torus, since the projection is a local isomorphism and the target is connected. This component is a two-torus and centralizes the deck group by connectedness. A commuting isometry preserves each stabilizer and hence each of the two distinct end orbits. The orbit interval with its distance coordinate then has trivial induced isometry. On each principal orbit the commuting map is a translation, independent of the interval coordinate by orthogonality. Thus the centralizer consists of torus translations. The lifted torus is maximal in the compact isometry group preserving the pair \((\gamma,h)\), and maximal tori are conjugate in its identity component. After conjugation all deck transformations therefore lie in the displayed torus. The same argument lets us align the tori when comparing two isometric pairs. This reasoning also applies to homogeneous covers.

For comparison, [Hollands and Yazadjiev, Proposition 2](https://arxiv.org/pdf/0707.2775#page=9) discuss the topological classification from the two collapsing circles. The additional restrictions on labels here use the actual metric and one-form.

## 2. Isometries on the cover and descent

A global isometry of pairs lifts to an isometry of the simply connected covers conjugating the deck groups. Conversely a conjugating isometry descends. An angular translation has no effect on this conjugacy inside the phase torus.

**Local profile comparison.** For nonzero twist the scalar \(|\star(h\wedge dh)|=\sqrt K/G^3\) recovers \(G\) up to a positive constant. At zero twist use the [positive-sign invariant](POSITIVE_ISOMETRIES.md#the-two-local-invariants) \((\Lambda+|h|^2)^{-1/2}\), again proportional to \(G\). Constant and nonconstant warps are distinguished even on patches, by interior analyticity. On a regular patch of a nonconstant level the isometry carries one flat angular patch to another and is affine in their angular coordinates, since it preserves the flat connection. Orthogonality makes the angular map independent of \(x\), and volume density one then makes the interval map affine, \(y=ux+v\) with \(u\ne0\).

Taking the squared norm of \(dy\) gives \(A_2(ux+v)=u^2A_1(x)\). The identity extends over the common interval by the identity theorem for analytic functions. The profiles are analytic in the interior by the explicit formulas or the nonsingular analytic ODE. If one domain ended strictly inside the other, a zero of \(A\) would correspond to a positive value. Hence the normalized intervals coincide, \(v=0,\ u=\pm1\). [LensInterval](lean/LensInterval.lean) proves this implication and the extension of proportional warp functions up to the axes. Use mean-one warps on the symmetric interval to fix the remaining multiplier. The two differential equations for \(Q=GA\) and \(P\) then fix \(c,P\), and the twist fixes \(K\). For constant warp the mean-one value \(|h|^2=2(c+\Lambda)\) determines \(c\) and the solution. These comparisons concern the continuous profiles. Local patches on different free quotients remain isometric.

**The angular signs.** Once the tori have been aligned, the normalized angular map \(F\) is linear up to translation. It preserves the adapted first generator \(G(h+d\log G)^\sharp\) and carries the Gram matrix and determinant to their corresponding values. [LensAxes.Match](lean/LensAxes.lean) records precisely these three angular conditions. Its transport theorem and uniqueness force each signed generator to map to its counterpart up to sign.

For nonzero twist write \(u=v_-,v=v_+\) in the adapted angular basis. Their second components are positive, with \(\Delta=\det(u,v)>0\) because \(\omega\) increases. Thus
\[
                   e_1=(v_2 u-u_2 v)/\Delta .
\]
The first coefficient is positive and the second negative. Preserving \(e_1\) therefore preserves both signs when the axes stay in order, and negates both when the axes interchange. In the latter case the generator \((1,q)\) goes to \((-q,-1)\), giving label \(q^{-1}\). Conversely a reflection of the profile has \(\omega_2(-x)=-\omega_1(x)\) in the gauge \(\omega_i(0)=0\). Reversing \(x\) and the second adapted angle implements the isometry.

For single rotation the last generator is a positive multiple of \(e_1\). Its sign is fixed, while the first generator can change sign. In the diagonal basis the latter change is realized by negating the second adapted angle. It takes \((1,q)\) to \((-1,q)\), equivalent to \((1,-q)\). It preserves the fields because the cross term vanishes and the angular one-form points along the first adapted direction. On the covering sphere the map is conjugation of the first complex coordinate. The signed interchange in the two-rotation case is \((z_1,z_2)\mapsto(\overline z_2,\overline z_1)\). Both maps are smooth across the axes.

[LensRods](lean/LensRods.lean) proves the signs for an arbitrary real angular map satisfying the comparison. [LensMaps](lean/LensMaps.lean) gives the explicit realizations. [LensClassification](lean/LensClassification.lean) proves the necessary and sufficient label tests on the **actual angular period groups**. [LensLabels](lean/LensLabels.lean) and [LensSingle](lean/LensSingle.lean) independently track the signed permutations on finite torsion and the single-rotation action on the sphere.

**Homogeneous check without assuming that an isometry preserves the chosen torus.** For \(G=1\) the [round metric and contact form calculation](POSITIVE_ISOMETRIES.md#global-identifications) applies to either sign. In the notation there \(t=c\). The nonstatic positive case gives \(t>-\Lambda\), and the negative case gives \(t>-3\Lambda\). Thus \(t+\Lambda,t+2\Lambda,t+3\Lambda>0\) in both cases. The one-form determines the signed contact form \(\alpha\) and the metric then determines the round metric. The full pair-isometry group on the cover is \(U(2)\) in coordinates \((z_1,\overline z_2)\), since a round isometry is orthogonal and preserving \(\alpha\) is equivalent to commuting with the associated complex structure.

A unitary conjugacy must match the unordered eigenvalue pair \((\zeta,\zeta^{-q})\) to \((\zeta^j,\zeta^{-jq'})\) for a unit \(j\). In order this gives \(j=1,\ q'=q\), and in reverse \(j=-q,\ qq'=1\) modulo \(\ell\). The identity and coordinate swap realize these alternatives. [LensHomogeneous.conjugate_iff](lean/LensHomogeneous.lean) checks the equivalence with complex matrices and the actual exponential character, including repeated eigenvalues.

## 3. Why moving the horizon gives no further identifications

Write \(V\) for the tangent space to a constant-\((v,r)\) leaf and \(B=V^\perp\). The local constant-curvature base boosts lift to pure boosts fixing the leaf, because the change in \(r\,dv\) is locally exact and canceled by an angular translation. The leaves are totally geodesic. For a normalized horizontal null pair \(l,n\) the normal connection gives \(R(l,n,X,Y)=dh(X,Y)/2\) up to sign for \(X,Y\in V\). See the [geometric derivation](NON_KERR.md#3-why-moving-the-horizon-cannot-evade-the-test).

There is a nonzero such curvature component everywhere for nonzero twist. In the single-rotation case \((P/G)'\ne0\) on the interior, which suffices by density. At those points [LensBoost.vertical_iff](lean/LensBoost.lean) proves that **any linear isometry preserving the curvature tensor** between the two tangent frames sends \(V\) onto the target vertical space. The proof excludes null rotations from the curvature stabilizer using the curvature symmetries and infinitesimal invariance. A nonzero skew normalized boost \(D\) with \(D^3=D\) then has kernel exactly \(V\). The differential of a spacetime isometry pulls back the target boost to such a map. Preservation of the distribution extends to the remaining points by continuity.

The isometry induces a base map locally. The horizontal metric recovers the leaf differential \(d\log G\), and the vertical bracket of horizontal lifts divided by horizontal area recovers \(e_1/G\) up to one common sign. For \(\partial_v-r e_1,\partial_r\) the bracket is \(e_1\) and the oriented area is \(G\). Thus the leaf map preserves the pair after, if needed, simultaneous inversion of the two target angles. This inversion sends each deck generator to its inverse **within the same group**. It gives no extra \(q\mapsto -q\) rule. A pair isometry extends conversely in Gaussian null coordinates.

An isometry defined injectively on a neighborhood of an entire compact leaf maps that leaf diffeomorphically to a whole connected target leaf. Its image is open by local invertibility and closed by compactness. Consequently the global quotient test applies even when the horizon moves. A many-to-one local isometry, for example a covering projection, cannot establish such a global equivalence.

## 4. Verification scope

The [Lean transcript](lean/results/lens.txt) records the module digests, theorem statements, axiom checks and independent replays. The [independent calculations](lean/results/lens-symbolic.txt) also exercise every unit label through order 128, all eight signed actions, disallowed non-units and all unitary generator comparisons in that range. The proofs for general orders use no finite cutoff.

For negative Λ the [global verification](GLOBAL_VERIFICATION.md) includes the original action, axes, spherical covering, pullback, descent and both local and global isometry tests. Its proof treats the homogeneous case separately. It also [counts the quotient classes](lean/CatalogLabels.lean) for a fixed local geometry and fundamental-group order \(\ell\). For an asymmetric profile the count is \(\varphi(\ell)\). For a symmetric profile it is \((\varphi(\ell)+\#\{q\in(\mathbb Z/\ell)^\times:q^2=1\})/2\). These counts include \(\ell=1\). The positive-sign proof also uses the written geometric reduction. See [reproduction instructions](lean/README.md#lens-space-quotients-and-isometries).
