# Negative Λ verification in Lean

The two endpoint theorems are [AdSResolution.axis and AdSResolution.shooting](lean/AdSResolution.lean). The geometric theorem is [AdSLocal.pair](lean/AdSLocal.lean). It starts with a metric isometry on connected regular coordinate patches. It constructs the curvature tensor and proves the required invariance, without assuming that the isometry respects the orbits, horizon or null planes.

These theorems supplement the [negative-sign boundary problem](NEGATIVE.md), [matching test](MATCHING.md) and [quotient classification](LENS_SPACES.md). The [branch topology results](BRANCH_TOPOLOGY.md) use mathematical arguments and separate checks of the algebra.

## General analytic endpoints

Use inward volume coordinate \(x\), \(\Lambda=-1\) and \(c=1\). Write \(R=Q'\), \(H_1=P/G-2+2G\) and \(H_2=K/(GP^2)-P/G+2G\). The inputs are
\[
 G(0)=g>0,\quad P(0)=p>0,\quad Q(0)=0,\quad R(0)=\kappa>0,\quad K\in\mathbb R.
\]
For physical AdS data \(K=k^2>0\). The local proof works on the larger range. [Germ](lean/AdSOrbit.lean) requires the analytic profiles to satisfy
\[
 Q''=-2+6G,\qquad (QG'/G)'=H_1,\qquad (QP'/P)'=H_2
\]
on a neighborhood across zero, with \(G,P>0\) there and \(Q>0\) to the right.

**Existence.** The direct system for \(G',P'\) would divide by \(Q(0)\). Instead take
\[
 U=(G,P,R,K),\quad S(U)=(R,H_1,H_2,0),\qquad
 V(x)=\int_0^1 S(U(sx))\,ds.
\]
Then \((xV)'=S(U)\) and the derivative of \(U\) is
\[
 D(U,V)=(G V_2/V_1,\ P V_3/V_1,\ -2+6G,\ 0).
\]
In particular \(V_1(0)=\kappa\). The proof gets local bounds on both maps near the initial values. It integrates \(D\) on a complex disk, using a contraction factor at most \(1/2\). A common radius and state bound \(b\) work for all sufficiently close data, with uniform error at most \(2b\,2^{-j}\) after \(j\) iterations. Reality on the real line and the derivative identities give the stated orbit equations, including the values at zero.

The formal construction goes through [radial averaging](lean/AdSAverage.lean), [uniform iteration](lean/AdSPicard.lean), [the disk theorem](lean/AdSDisk.lean), [general nonlinear estimates](lean/AdSVolterra.lean) and [the actual sources and solution](lean/AdSEndpoint.lean).

**Uniqueness.** [RightGerm](lean/AdSUnique.lean) allows one-sided \(C^1\) profiles up to the axis, with the displayed differential equations on the open interval. In the comparison of two solutions, if the maximum state difference on \([0,t]\) is \(M\), the difference of their integrated fluxes at \(x\le t\) is at most \(CMx\). Thus division by \(x\) leaves a bounded difference. The [short-interval estimate](lean/AdSUniqueField.lean) gives \(M\le LtM\) with \(Lt<1\). The solutions agree near the axis. Analytic continuation gives two-sided uniqueness for analytic germs.

## The common interval and inverse matching chart

The analytic map in [shooting](lean/AdSResolution.lean) takes \((x,g,p,\kappa,K)\) to \((G,P,R,Q)\). Its equations hold throughout one product of an initial-data ball and a time interval.

1. Rescale the paths to \(s\in[0,1]\). On four copies of the real Banach algebra of continuous functions the path equation is \(f=\mathrm{const}(y)+xB(f)\), where \(y=(g,p,\kappa,K)\). Here \(B\) comprises the two averages, pointwise operations and multiplication by \(s\). At a constant positive initial profile the three denominators are units. See [bounded averaging](lean/AdSPaths.lean) and [the analytic path map](lean/AdSResponse.lean).
2. At \(x=0\) the derivative in the path variable is identity. [The analytic inverse argument](lean/AdSImplicit.lean) produces a single response for nearby inputs. [Flux integration](lean/AdSFlux.lean) and [identification of the response](lean/AdSFamily.lean) show that its value at \(s=1\) agrees with each solution germ. [Analytic continuation on each slice](lean/AdSUniform.lean) proves positivity and all four differential equations on a common interval.
3. Invert the map
   \[
    (x,g,p,\kappa,K)\longmapsto
    (Q/R^2,G,P,\kappa,K).
   \]
   It is identity on the initial slice and the first output has \(x\)-derivative \(1/\kappa\) there. The [triangular derivative argument](lean/AdSInverse.lean) and [two-sided inverse](lean/AdSSection.lean) recover both inward displacement and axis values locally.
4. In the notation of [the test](MATCHING.md#3-one-scalar-test-for-the-other-end), substitute \(t^2\) for the first observed coordinate. The [reciprocal chart](lean/AdSChart.lean) gives even position, odd signed square root \(q=tR\), \(q^2=Q\), and odd velocities obeying the regularized equations. [Velocity recovery](lean/AdSVelocity.lean) proves that the inverse reads the actual pair \(q(G'/G,P'/P)\) analytically from \((t,G,P,\kappa,K)\). Using logs instead of positive \(G,P\) is a local analytic reparametrization.

This is local inversion. The subsequent [Lean classification](lean/MatchResult.lean) proves the countable analytic chart cover and its equivalence with the smooth boundary problem. See the [written proof](MATCHING.md) and [global realization](lean/NegativeGeometry.lean). Lean separately checks the [crossing](lean/NegativeMatching.lean), [endpoint section](lean/NegativeSection.lean) and [overlap](lean/NegativeJunction.lean).

## Regular spacetime isometries

[AdSLocal.pair](lean/AdSLocal.lean) uses normalized \(c=1\) and a \(C^3\) isometry on a connected open subset of \(\mathbb R^5\) with bijective differential. The two metrics are \(C^2\) symmetric on regular patches with positive vertical restriction, the horizontal metric entries of [Regular](lean/AdSGeometryFrame.lean), and the explicit [vertical profile](lean/AdSGeometryLeaves.lean). The source has differentiable \(P\) and \(\omega'=k/(GP^2)\), \(k\ne0\). No behavior of the differential on the vertical space is prescribed.

* [Metric derivatives](lean/AdSJet.lean) give the Christoffel symbols and [Riemann tensor](lean/AdSRiemann.lean). The [second pullback derivative](lean/AdSPull.lean), [third derivative symmetry](lean/AdSThird.lean) and [coordinate change calculation](lean/AdSChange.lean) prove curvature preservation for the given map.
* At a point with base coordinates \((v_0,r_0)\), take \(a>0\), \(b=(a-1)r_0/2\) and \(d=1+b(v-v_0)\). The [explicit local isometry](lean/AdSBoost.lean) fixes the point and sends
  \[
   v\mapsto v_0+a(v-v_0)/d,\quad
   r\mapsto(d^2r+2bd)/a,\quad
   \phi^1\mapsto\phi^1-2\log d .
  \]
  On the normalized null pair its eigenvalues are \(a,a^{-1}\). It fixes every vertical tangent vector. [The weight argument](lean/AdSWeight.lean) uses \(a=2\) to deduce infinitesimal curvature invariance.
* The [normal curvature formula](lean/AdSNormal.lean) follows from the differentiated metric. On \(\partial_x,\partial_{\phi^2}-\omega\partial_{\phi^1}\), the [mixed block](lean/AdSTwist.lean) is \(k/(2G^2P)\ne0\). [Null rotation exclusion](lean/LensBoost.lean) then forces the differential to preserve the vertical tangent spaces.
* [Differentiating the horizontal lifts](lean/AdSGeometryBracket.lean) recovers the angular generator with the signed base Jacobian. The [area and one-form identities](lean/AdSGeometryPair.lean) and [connected leaf argument](lean/AdSGeometryLeaves.lean) give one common sign on the patch. Applying that sign to both target angles yields a map preserving the induced metric \(\gamma\) and the one-form \(h\) on every connected leaf piece.

The result in this module concerns regular coordinates. The [global verification](GLOBAL_VERIFICATION.md) includes the smooth manifold reduction, extension at singular orbits, global lifting and descent and passage from arbitrary pair isometries to the full profile classification. It treats homogeneous profiles separately. See also [period, label and interval theorems](LENS_SPACES.md).

## Reproduction

With the [pinned environment](lean/README.md#environment) and authorized original challenge, run from PC-3461

```sh
python3 -B lean/verify_ads.py
python3 -B verify_ads_symbolic.py
```

The [Lean runner](lean/verify_ads.py) rebuilds the original comparison, compiles the 33 AdS modules and two dependencies with warnings as errors, checks 97 axiom reports, and exports all audited declarations for [Lean and Nanoda replay](lean/results/ads.txt). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [independent checks](verify_ads_symbolic.py) use arbitrary metric jets through second order in the adapted null frame at arbitrary base radius. They also check endpoint formulas, earlier orbit identities and the [branch calculations](verify_ads_branches.py). The [symbolic transcript](lean/results/ads-symbolic.txt) records these algebra checks. Compactness, asymptotic limits and topology have written proofs. There has been no official benchmark submission.
