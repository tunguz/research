# Classification for a negative cosmological constant

Fix \(\Lambda<0\) and the hypotheses of [PC-3461](sources/PC-003461.json). We consider the usual near-horizon geometry over a compact section, allowing all compatible lens-space quotients of the section. There are no further identifications in the two base coordinates.

**Result.** Choose which axis comes first. In the normalization below the oriented solutions on the spherical cover correspond bijectively to the triples
\[
   0<g<1,\qquad p>0,\qquad 0<K<32/729
\]
for which **at least one** of the [analytic matching tests](MATCHING.md#3-one-scalar-test-for-the-other-end) is defined and has value zero. The inequalities alone are only necessary. The test uses an initial-value problem and a short inverse map at the second axis. It has no free functions or unknown endpoint parameters.

* For an accepted triple the solution on the cover belongs to the Kerr–AdS family exactly when
  \[
       \boxed{K=4gp(1-g)(p-g).}
  \]
  Thus one can distinguish the non-Kerr part directly from the parameters.
* Forgetting the choice of first axis identifies \((g,p,K)\) with \((G_+,P_+,K)\), where the plus sign denotes the other end of the reconstructed solution.
* For a quotient of order \(\ell>1\) append \(q\in(\mathbb Z/\ell)^\times\). Reversing the profile simultaneously replaces \(q\) by \(q^{-1}\). This is the only further identification. The cover has \(\ell=1\) and no label. Local isometries discard the quotient labels.

This is an **implicit classification**. It includes solutions in components disjoint from Kerr if such components exist. The [fixed-\(K\) graph theorem](BRANCH_TOPOLOGY.md#all-orders-together-at-fixed-k) determines the noncompact component and its ends and cycles. [When \(K\) varies](BRANCH_TOPOLOGY.md#components-when-k-varies), each order and sign has one ordered component whose closure meets Kerr. The [global endpoints](FINITE_PROGRESS.md) determine the orders and signs present at each \(K\). Additional components and changes of fiber topology below the certified intervals remain open at lower orders. It makes no claim about exteriors of asymptotically AdS black holes.

## 1. From the original data to the parameter set

In the volume coordinate let \(H\) be the angular Gram matrix, \(G\) the warp, \(P=H_{11}\) in the basis with first generator \(e_1=G(h+d\log G)^\sharp\), and \(Q=G\det H\). The reduction from the smooth torus action, including the justification of this basis in the nonstatic case, is in [Geometry](GEOMETRY.md#orbit-space-and-reduction). This agrees with [Lucietti, equations (3)–(9)](https://arxiv.org/pdf/1808.02727#page=3). The proof here starts with the original component equations for the orbit data and derives the sign restrictions.

On a closed interval \([a,b]\) the scalar problem requires smooth \(G,P,Q\), strictly positive \(G,P\), and positive interior \(Q\) with \(Q(a)=Q(b)=0\), \(Q'(a)>0>Q'(b)\). Put \(u=G'/G,\ v=P'/P\). The interior equations are
\[
 \begin{aligned}
 Q''&=-2c-6\Lambda G,\\
 (Qu)'&=H_1=P/G-2c-2\Lambda G,\\
 (Qv)'&=H_2=K/(GP^2)-P/G-2\Lambda G .
 \end{aligned} \tag{1}
\]
Here \(c>0\) and \(K=k^2>0\), with \(k=GP^2(H_{12}/P)'\). Derivatives at the ends throughout this note are one-sided.

**Necessity.** The angular and radial equations give the first equation and \(P\), hence the first flux, and the angular equations give the constant \(k\) and the second flux. See [the direct reduction](lean/NegativeReduction.lean) and [the common identities](lean/PositiveReduction.lean). The endpoint slopes force \(c>0\) by the mean value theorem on \(Q'\). To see why division by \(P\) is safe at both axes, write \(Y=H_{12}, Z=H_{22}\). The current \(G(PZ'-YY')\) has derivative \(-2\Lambda G>0\). If \(k=0\), at each end the current equals zero or \(Q'\). Indeed \(k=G(PY'-YP')\) extends smoothly, and at a rank-one end \(PZ=Y^2\). For \(P>0\) substitution gives the current \(Q'\), and for \(P=0\) it vanishes. The left value would be nonnegative and the right nonpositive. Thus \(k\ne0\). Vanishing of \(P\) would force \(Y=k=0\) there. [Lean checks this argument](lean/NegativeTwist.lean) without assuming a rotation case.

**Sufficiency.** Choose \(k=\sqrt K\), integrate \(\omega'=k/(GP^2)\), and set
\[
 H=\begin{pmatrix}P&P\omega\\P\omega&P\omega^2+Q/(GP)\end{pmatrix}.
\]
The first-order flow has energy
\[
 E=Q'(2u+v)-Q(u^2+uv+v^2)-2H_1-H_2.
\]
Equation (1) gives \((QE)'=0\). At the first axis the within-derivatives are bounded and \(Q=0\), so \(E=0\) throughout the interior. This removes the radial residual. The angular residuals vanish by (1) and the twist equation. The nonzero twist makes the collapsing lines distinct. [Reconstruction in Lean](lean/NegativeSystem.lean) supplies both regular axes and all original vacuum equations. In particular [Negative.classification](lean/NegativeClassification.lean) is an equivalence for prescribed \(G,P,Q,K\), using equality only on the closed interval.

### Normalization at fixed physical \(\Lambda\)

Let \(\lambda=-\Lambda\). In (1) replace
\[
  (G,P,Q,K)\ \longmapsto\
  (\lambda G/c,\ \lambda P/c^2,\ Q/c,\ \lambda^3 K/c^6).
\]
This sets \((\Lambda,c)=(-1,1)\). The corresponding metric is multiplied by \(\lambda\), a fixed change of length unit for all solutions being compared. To check the gauge change in [the full metric](SOLUTION.md), take new generators \(e_1/c,\ c e_2/\lambda^{3/2}\), new radius \(cr\), and new \(\omega=c^2\omega_{\rm old}/\lambda^{3/2}\). Returning to physical units divides the metric by \(\lambda\). Thus the normalization does not identify different physical scales at fixed cosmological constant.

Next set \(y=\alpha(x-a)\) and \(Q_{\rm new}(y)=\alpha^2 Q(x)\) with \(\alpha=1/Q'(a)>0\) computed **after** the previous change. This replaces the second generator by \(\alpha e_2\), leaves \(G,P,K\) unchanged at corresponding points, and sets the initial slope to one. See [the two reversible changes](lean/NegativeNormalization.lean) and the [metric calculation](check_negative_matching.py).

Write the new interval as \([0,R]\) and put \(g=G(0),\ p=P(0)\). At a maximum of \(G\), including an endpoint, \((Qu)'\le0\), so \(G<1\). For the uniform mean \(m\) of \(G\), integration of (1) gives \(0<m<1/3\). The [mean bound and equality case](lean/NegativeMean.lean) are
\[
  K\ \le\ 8m^3(1-m)^2(1-2m)\ <\ 32/729 .
\]
Equality in the first inequality holds exactly when \(G,P\) are constant. The [derivation by weighted Hölder](MATCHING.md#1-logarithmic-variables-and-necessary-bounds) and the formal proof by a pointwise polynomial inequality give independent routes to the same bound.

## 2. Why three parameters suffice

[Negative.Admissible](lean/NegativeClassification.lean) means \(K>0\) and existence of a smooth solution of (1) with the normalized two-axis boundary conditions and the specified \(g,p\). In Lean, [parameters and normalized_iff](lean/NegativeClassification.lean) show that every original solution produces an admissible triple and that every admissible triple has an original normalized representative. The remaining analytic step is to test membership without solving an unknown two-ended boundary problem. That step is given below.

### Smooth uniqueness at the singular endpoint

There is an independent uniqueness proof with no analyticity assumption. Compare two solutions sharing the initial values and slope on any common initial segment ending strictly before either right axis. On that segment \(Q\ge\delta x\) for some \(\delta>0\), since \(Q/x\) extends positively across zero. Write tildes for the second solution. If
\[
 |G-\widetilde G|+|P-\widetilde P|\le M\quad\text{on }[0,x],
\]
then the difference of the two accelerations is bounded by \(6M\), so \(|Q-\widetilde Q|\le 3Mx^2\). Both sources in (1) are uniformly Lipschitz on the compact range of the positive profiles. For either \(U=G\) or \(U=P\), let \(X=QU'/U\). Integrating from zero gives \(|X-\widetilde X|\le L M x\), \(|\widetilde X|\le Bx\). Use
\[
 Q(U'-\widetilde U')=U(X-\widetilde X)
       +(U-\widetilde U)\widetilde X-(Q-\widetilde Q)\widetilde U'.
\]
Every term on the right is bounded by a constant times \(Mx\). Cancellation gives a bound \(CM\) for the sum of the two derivative differences, uniform down to the axis. On a first subinterval of length less than \(1/C\) take \(M\) to be the maximum discrepancy. Then \(M\le C\,\mathrm{length}\,M\), hence \(M=0\). Repeat on successive short subintervals since the earlier discrepancy is zero. Thus the two solutions coincide up to the earlier right endpoint. Unequal lengths would put a zero of one \(Q\) in the positive interior of the other.

[Negative.unique](lean/NegativeUniqueness.lean) proves this for arbitrary common constants, with [flux estimates](lean/NegativeFlux.lean), [mean value bounds](lean/NegativeEstimates.lean), [source bounds](lean/NegativeLipschitz.lean) and [the short-interval argument](lean/NegativeGronwall.lean). The theorem [unique_gram](lean/NegativeClassification.lean) also fixes \(H\) up to \(e_2\mapsto \sigma e_2+\tau e_1\) with \(\sigma^2=1\). The freedom is precisely the sign of the twist and the additive constant of its primitive.

### Replacing admissibility by one scalar equation on each chart

The [Lean construction](ADS_VERIFICATION.md#general-analytic-endpoints) proves local existence and one-sided uniqueness in the volume coordinate. The [shooting theorem](lean/AdSResolution.lean) proves joint analytic dependence and a local inverse for the measured data and reciprocal time. It recovers the two velocities in (2). The following independent argument explains how the charts cover the matching problem.

The [full analytic proof](MATCHING.md) uses \(ds=dx/\sqrt Q\), \(r=Q'/\sqrt Q\), \(Z=(\log G,\log P)\) and \(z=Z_s=(f,b)\). Inward coordinates at either axis have \(r\to+\infty\). A regular chart \(t=1/r\) gives integral equations for \(Z\) and \(tz\). The [contraction estimates](MATCHING.md#the-regular-axis-germ) give a unique analytic inward solution with all smooth germs accounted for. They also give analytic dependence on the axis data. At small \(t\) the map from axis position to \(Z(t)\) differs from the identity by \(O(t^2)\) in \(C^1\), uniformly on each compact parameter box. Its inverse on the open image recovers the inward velocity from the measured position.

Choose an integer \(N\ge3\). From the first end stop at \(r=-N\) while \(G<1\). Recover the other inward chart at \(r=N\) by that inverse at \(t=1/N\). Denote the velocities by \((f,b)\), \((\widehat f,\widehat b)\) and require all four magnitudes below one. Test
\[
             (b-f)+(\widehat b-\widehat f)=0. \tag{2}
\]
Here \(b\) denotes a velocity component. The section and box indices are auxiliary choices.

* **No solution is lost.** [NegativeSection.near_axis](lean/NegativeSection.lean) gives a crossing near the second axis for every sufficiently large \(N\), with arbitrarily small scaled velocities. [NegativeMatching.crossing](lean/NegativeMatching.lean) proves uniqueness and transversality of the crossing. The actual second axis lies in the interior of some parameter box. For large \(N\) the inverse in that box recovers its germ and the two inward velocities are opposite.
* **No spurious match is accepted.** Both inward germs have zero energy by the first-axis argument. They have the same \(Z\) at the comparison point. Under (2) subtraction of their energy equations gives
  \[
    (f+\widehat f)(2N+f+b-\widehat f-\widehat b)=0 .
  \]
  The second factor is strictly positive. Thus both velocity components are opposite. The arbitrary positive scale of \(\sqrt Q\) in the second chart fixes its value to equal the first at the section. [NegativeJunction.glue](lean/NegativeJunction.lean) then gives equality of \(G,P,Q\) on an **open overlap** after reflection, by uniqueness for a smooth interior vector field. Both ends are at finite volume distance by the chart expansion \(x_{\rm in}=\kappa t^2+O(t^4)\). The joined solution satisfies (1) and both regularity conditions.
* Multiple successful charts yield the same solution by smooth uniqueness. The countable union of these analytic zero sets gives a necessary and sufficient description. The proof gives no finite search bound for rejecting a triple.

## 3. Which accepted triples are Kerr?

There is a direct test at the initial axis. Evaluating the two flux equations with \(Q'=1\) and differentiating the first once more gives \(u=H_1,\ v=H_2,\ 2u'+Q''u=H_1'\) there. Substitution gives
\[
  G'(0)=p-2g(1-g),\qquad
  G''(0)=\frac{K}{2gp}-2(1-g)(p-g).
\]
The derivative here is the derivative from inside the closed interval. [NegativeJet](lean/NegativeJet.lean) derives these identities from the smooth scalar problem.

To see why \(G''(0)=0\) is sufficient, use the [flux equation derived from the original data](lean/PositiveReduction.lean),
\[
        (Q^3 G'''/G)'=-10 Q^2 G'' .
\]
For any compact initial segment ending before the other axis choose \(0<\delta\le B\) with \(\delta x\le Q(x)\le Bx\) and \(G\le B\). The flux vanishes at zero. If \(|G''|\le M\) on \([0,x]\), its magnitude at \(x\) is at most \(10 B^2 M x^3\). Hence \(|G'''(x)|\le (10 B^3/\delta^3)M\). Apply the same short-interval argument as above to \(|G''|\). It vanishes everywhere, and the converse follows immediately for an affine warp. This proves the boxed criterion for affinity. See [the endpoint rigidity theorem](lean/NegativeAffine.lean) and [Negative.affine_iff and Negative.off_locus](lean/NegativeClassification.lean). The latter also proves that the admissible set contains points violating the equality.

For interpretation, use the volume interval \([-1,1]\) temporarily. The affine data have \(G=m+ax,\ m>|a|,\ 3m+|a|<1\) and
\[
  g=m-a,\qquad p=2m(1-m-a),\qquad
  K=8m(m^2-a^2)(1-2m)((1-m)^2-a^2).
\]
Since \(1+g-4m=1-3m-a>0\), the inverse uses the smaller root.
\[
 m=\frac{1+g-\sqrt{(1+g)^2-4p}}4,\qquad a=m-g.
\]
[The explicit Kerr parameter map](GEOMETRY.md#every-admissible-affine-solution-comes-from-kerrads) uses the [Kerr–Schild metric of Gibbons, Lü, Page and Pope](https://arxiv.org/pdf/hep-th/0404008#page=7) to show that precisely these affine solutions occur on the Kerr–AdS side. The local isometry argument below rules out a hidden angular or horizon change turning a non-affine profile into a Kerr solution. [Negative.non_affine](lean/NegativeClassification.lean) reconstructs a non-affine solution for **every** \(\Lambda<0\) by scaling the [verified fixed point](EXISTENCE.md).

## 4. Isometries and quotients

[The joint quotient verification](LENS_SPACES.md) proves the discrete-lattice and phase-action equivalences, checks the homogeneous case separately and gives the [formal curvature calculation](lean/LensBoost.lean).

We give the geometric steps explicitly since an isometry need not respect a chosen torus or a chosen horizon.

**Smooth filling and nonstaticity.** With \(\eta=d\phi^1+\omega d\phi^2\) and \(A=Q/G\), the fields are
\[
 \gamma=A^{-1}dx^2+P\eta^2+(A/P)(d\phi^2)^2,\qquad
 h=-d\log G+(P/G)\eta .
\]
Choose \(k>0\). At an end \(I\) the generator of period \(2\pi\) is
\[
 v_I=\frac{2G_I\sqrt{P_I}}{|Q'_I|}(-\omega_I e_1+e_2).
\]
Indeed in proper distance \(\rho\), \(x-I=Q'_I\rho^2/(4G_I)+O(\rho^4)\), smoothly in \(\rho^2\). Hence \(|v_I|^2=\rho^2+O(\rho^4)\) while the mixed angular terms and \(h(v_I)\) are \(O(\rho^2)\). The smooth disk extension follows in Cartesian coordinates as in [the axis calculation](GEOMETRY.md#axes-signs-and-periods). Since \(\omega'>0\) the two generators are independent. The lattice they span with periods \(2\pi\) gives the standard two solid tori of \(S^3\). The twist scalar is
\[
             |\star_\gamma(h\wedge dh)|=k/G^3>0 .
\]
By continuity this holds even at the axes. In particular \(dh\) is nowhere zero, excluding staticity.

**Spacetime isometries.** On connected regular coordinate patches [AdSLocal.pair](lean/AdSLocal.lean) proves the conclusion from the metric isometry, constructing curvature and deriving its invariance. See the [hypotheses and formulas](ADS_VERIFICATION.md#regular-spacetime-isometries). The [curvature argument](NON_KERR.md#3-why-moving-the-horizon-cannot-evade-the-test) applies to every solution here. Its only needed twist condition is \(dh\ne0\). In detail, local base boosts lift to pure boosts on the horizontal two-plane fixing the three-dimensional leaf pointwise. For a normalized null pair \(\ell_0,n_0\) in that plane the skew part \(T\) of \(R(\ell_0,X,n_0,Y)\) on leaf vectors is \(dh/4\) up to sign. Infinitesimal curvature invariance for a nonzero weight-one null rotation with leaf vector \(X\) forces first \(-6|X|^2 T(X,U)=0\) for every \(U\), then \(T=0\). Exchanging the null directions excludes weight minus one. The stabilizer algebra therefore preserves both summands. A pure boost has no rotation on the positive definite summand and its kernel is exactly the leaf tangent space. Isometries preserve this kernel, hence the leaves.

On a leaf the horizontal metric recovers \(d\log G\) by differentiating its logarithmic scale along that leaf. The vertical bracket of horizontal lifts divided by horizontal area recovers \(e_1/G\) up to sign. This determines the angular part of \(h\) up to sign. Simultaneous inversion of both target angles corrects that sign and preserves every period lattice. Thus any spacetime isometry gives a pair isometry. Conversely a pair isometry extends by the Gaussian null reconstruction. The proof applies to local maps as well, and a global isometry maps whole connected leaves onto whole leaves by applying the same argument to its inverse.

**Local pairs.** The twist scalar determines \(G\) up to a positive factor. When \(G\) varies, its regular levels are flat angular patches. On such a patch an isometry is affine in the angular variables, and orthogonality to the levels makes that affine map independent of \(x\). The volume density is one, so the interval map \(y=\beta x+d\) is also affine. We have \(G_2(y)=C G_1(x)\) and \(A_2(y)=\beta^2 A_1(x)\). Interior analyticity extends both identities through the whole interval of overlap. If one interval ended strictly inside the other, a zero of \(A\) would face a positive value. Thus the ends agree. Upon using \([-1,1]\) for both volume intervals, \(y=\pm x\). Substitution of \(Q_2(y)=C\beta^2 Q_1(x)\) into the first equation of (1) with \(c=1\) gives \(C=1\). Then \(P\) follows from (1) and \(K\) from the twist. Interior analyticity also ensures that the regular-level comparison is available on some open subset of every local patch. For constant \(G\), (1) forces \(P=2G(1-G)\) and \(|h|^2=2(1/G-1)\) determines \(G\) uniquely. This handles enhanced symmetry without selecting angular coordinates intrinsically in that case.

**Global pairs.** The torus is maximal in the compact isometry group preserving \((\gamma,h)\). A larger effective torus would act freely on principal orbits by commutativity and effectiveness, forcing a three-dimensional orbit and hence a torus section, impossible here. Conjugacy of maximal tori in the identity component allows composition with a target symmetry to make any pair isometry equivariant up to a torus isomorphism. In the symmetric volume interval the only interval choices are again \(y=\pm x\). The first generator is intrinsic, and orthogonality to it at the midpoint together with \(\det H=A\) fixes the second up to sign. Choosing \(\omega'>0\) fixes this sign to agree with the sign of the interval map. Consequently the ordered generators \(v_-,v_+\) are either preserved or interchanged and both negated. [Negative.opposite_iff](lean/NegativeClassification.lean) and [reflection](lean/NegativeReversal.lean) show that exchanging the axes, then fixing the unit first slope again, defines an involution on the admissible parameter pairs at fixed \(K\).

By van Kampen the fundamental group is the angular lattice modulo the sublattice generated by \(2\pi v_-,2\pi v_+\). A finite enlargement of order \(\ell\) keeps both circles primitive exactly when its projections to both circles are injective. The group is killed by \(\ell\), so in units of \(2\pi/\ell\) it is a subgroup of \((\mathbb Z/\ell)^2\). Such a group has the unique form \(\{(t,tq)\}\) with \(q\) a unit. Its action on the two complex coordinates is free. Signed interchange takes the generator \((1,q)\) to \((-q,-1)\), giving the label \(q^{-1}\). [NegativeLens](lean/NegativeLens.lean) proves this finite subgroup classification and both label rules. Conversely the corresponding angular maps and interval choices carry the whole metric, one-form and lattice to the target. Inversion of the label by itself is allowed when the profile equals its reversal. There is no independent change of just one angular sign.

The [formal proof](GLOBAL_VERIFICATION.md) gives a direct second route to the global classification. It treats varying and homogeneous profiles separately. On the entire Gaussian-null product it also [determines each isometry](lean/SourcePairIndividual.lean) in terms of a constant time shift, a nonzero time scale, the reciprocal radial scale and an isometry of the horizon pair.

## 5. Verification boundary

| Part of the proof | Evidence |
|---|---|
| Original orbit equations in both directions, admissible triples defined by the boundary problem, bounds, smooth uniqueness, reversal, affinity test and existence off the affine locus | [Lean statements and replay](lean/results/negative.txt) |
| Change to scaled variables, reciprocal equation, crossing near the end, scalar velocity test and equality on an open overlap | [Matching](lean/NegativeMatching.lean), [section](lean/NegativeSection.lean) and [junction](lean/NegativeJunction.lean) in Lean |
| General analytic germ, one-sided uniqueness, joint analytic dependence on a common interval, reciprocal chart and local velocity recovery | [Lean theorems](lean/AdSResolution.lean) and [replay](lean/results/ads.txt) |
| Spacetime isometry to leaf and horizon-pair isometry on regular charts | [Lean proof from the metric](lean/AdSLocal.lean) and [independent curvature check](lean/results/ads-symbolic.txt) |
| Covering by charts and global assembly | [Countable analytic cover and local equivalence in Lean](lean/MatchResult.lean), [geometric realization](lean/NegativeGeometry.lean) and [written argument](MATCHING.md) |
| Manifold reduction, smooth filling, global isometries, identification with Kerr–AdS and lens counts | [Geometric proof in Lean](GLOBAL_VERIFICATION.md), [bijections on isometry classes](lean/CatalogResolution.lean) and [exact quotient counts](lean/CatalogLabels.lean) |
| Branches | [Written topology results](BRANCH_TOPOLOGY.md) give finiteness on positive strips at fixed order, a sharp large-order threshold and the graph structure across orders. A complete list of compact components and their incidence is open. |

The formal definition of admissibility quantifies over smooth profiles. [Match.classification](lean/MatchResult.lean) proves its equivalence with the analytic test. See the [branch results and remaining gaps](NEGATIVE_PROGRESS.md) for the distinct question of enumerating the roots. The global Lean proof uses explicit charts for the spatial and Lorentzian metrics. No benchmark submission has been made. For reproduction see [the runner instructions](lean/README.md#negative-cosmological-constant).
