# A neutral growing mode of extremal equal-spin Kerr–AdS₅ in the literature

**Local priority check · 15 December 2026 · No external review**

**General instability of this background was already known.** With AdS radius one the horizon generator is $K=\partial_T+\Omega_H\partial_\Psi$ in a nonrotating frame. The unit Hopf direction has norm one on the round boundary, so $\bar g(K,K)=-1+19/14=5/14>0$. By continuity $K$ is spacelike at points of the physical exterior. [Green, Hollands, Ishibashi & Wald, Theorem 1](https://arxiv.org/pdf/1512.02644#page=4) give compact initial data with negative canonical energy that cannot settle to a stationary perturbation under their assumptions. Their [discussion of degenerate horizons](https://arxiv.org/pdf/1512.02644#page=8) explains the role of compact support. This result neither selects the two zero azimuthal weights nor supplies a separated exponential rate. Averaging their data would require a new argument to preserve the negative sign.

I found no matching report of the specific neutral gravitational mode below. The literature already anticipates the possibility of this type of instability. An unqualified claim of priority would exceed this search.

## What would count as a match?

A result on a parameter range containing this example would count even without the same decimal rate. I screened for the following distinctions.

* **Exterior.** Exactly extremal, five-dimensional, asymptotically global AdS vacuum with both angular momenta equal, $X=R_+^2/\ell^2=7/5$ in the base-radius convention of [Cardoso et al., (7.1)–(7.3)](https://arxiv.org/pdf/1312.5323#page=35). With $\ell=1$ their $r_M^2=2X(1+X)^2$ and $a=X\Omega_H/(1+X)$. Using a Boyer–Lindquist radius without conversion would change the comparison.
* **Field.** A metric perturbation in the scalar-derived gravitational sector, Hopf charge $m=0$, also independent of the base azimuth. The base polynomial $P_2(\cos\theta)$ has $\kappa=j=2$ and $S=4j(j+1)=24$ on the Fubini–Study base. This is scalar harmonic degree four on the round unit three-sphere since $4(4+2)=24$. Biaxial invariance allows latitude dependence. A probe scalar or an exactly homogeneous ansatz addresses a different problem.
* **Conclusion.** A non-gauge mode with $\omega=i\sigma$, $\sigma>0$, convention $e^{-i\omega T}$ in the nonrotating clock. The [local theorem](../../../lean/EvansKerrInstability.lean) bounds $\sigma$ between $0.00282020163615369383$ and $0.00282020163615369385$. It requires future ingoing smoothness from the exterior, smooth axes and a fixed round conformal boundary. It makes no compact-support assertion. A numerical detection in this sector would matter for priority independently of rigorous verification.

## Closest primary results

| Source and place checked | Overlap and distinction |
|---|---|
| [Durkee & Reall, §3.4 and Fig. 2](https://arxiv.org/pdf/1012.4805#page=18) | The same neutral gravitational harmonic on the near-horizon limit. They report a small effective BF violation near $0.43<X<0.56$ for $\kappa=2$. They explicitly suggest that the complete extremal hole could be unstable to $m=0$ perturbations over a broader range above some minimum size. They leave the global extremal calculation open there. |
| [Cardoso, Dias, Hartnett, Lehner & Santos, §7.3–7.4, Figs. 15–16](https://arxiv.org/pdf/1312.5323#page=39) | The closest full five-dimensional gravitational QNM analysis. The displayed scalar-gravitational onset families have $\kappa=0,1$. Equation (7.33) uses an inverse first derivative of the radial function at the horizon. This exponent becomes singular at the double root. Their superradiance survey supplies no exclusion of a neutral $\kappa=2$ growing mode at exact extremality. Here $\Re\omega=m\Omega_H=0$, outside their strict superradiance inequality. |
| [Hollands & Ishibashi, Theorem 4](https://arxiv.org/pdf/1408.0801#page=40) | Part (i) gives a sufficient non-settling criterion via a lowest eigenvalue below $-1/4$ in the invariant sector. The particular block tested below supplies no such violation. The strict inequality in part (ii) requires a nonzero angular weight. Neither conclusion identifies this exponential rate. |
| [Green et al., Theorem 1](https://arxiv.org/pdf/1512.02644#page=4) | Their broader instability applies here, as explained above. A claim that this example first establishes instability of the spacetime should be avoided. |
| [Murata, §§6–7](https://arxiv.org/pdf/1211.6903#page=12) | A horizon conservation argument for gravitational perturbations gives transverse derivative blow-up under spectral and decay assumptions. That mechanism is distinct from a mode with exponentially growing amplitude at a fixed exterior point. |
| [Emparan, Suzuki & Tanabe, rotating AdS extension](https://arxiv.org/pdf/1402.6215) | Includes equal-spin rotational instabilities in a large-dimension expansion. The asymptotic expansion does not certify this fixed five-dimensional extremal spectrum. |
| [Garbiso & Kaminski, background and parameter range](https://arxiv.org/pdf/2007.04345#page=8) and [Amano et al., rotating hydrodynamics](https://arxiv.org/abs/2308.11686) | Equal-spin holographic perturbations in the rotating-fluid regime. Here $\Omega_H\ell=\sqrt{19/14}>1$, outside the subluminal rotation range of that interpretation. |
| [Ishii, Murata, Santos & Way, especially Appendix A](https://arxiv.org/pdf/2005.01201) | Black resonators and geons with a helical symmetry. Check the background and field when comparing the MP–AdS examples in the appendix. Scalar examples do not identify a vacuum gravitational eigenmode. |

## Exact numerical comparison with the throat

The symbols $\lambda$ and $\mu=(4+12X)\lambda$ in this paragraph denote the effective angular eigenvalue and its positive rescaling. The radial ODE in the [original notes](README.md) instead uses the symbol $\lambda$ for $w=\sigma/\Omega_H$. Conflating these quantities gives an invalid stability test.

Use [Durkee & Reall, (B.58) and the remarks after (B.60)](https://arxiv.org/pdf/1012.4805#page=38) with $N=1,m=0$, deleting the absent mixed tensor harmonic. For the curvature normalization use (B.8). Put $D=S-8$, $F=D+32(1+X)$, $G=D+24(1+X)$ and $d=4+6X$. The determinant is $QP$, where

$$
Q=(G-\mu)(D-\mu)-4Dd,\qquad
P=(F-\mu)Q-12Sd(D-\mu).
$$

For $S=24$, $Q(0)=384$ and $Q>0$ on the negative half-line. There $(P/Q)'=-1-12Sd((D-\mu)^2+4Dd)/Q^2<0$. Since $P(0)<0$ for $X>0$, the unique negative eigenvalue violates the effective Breitenlohner–Freedman bound precisely when $P(-1-3X)<0$. Substitution gives

$$
P(-1-3X)=(9-21X)\,[576-24(10X+14)-15(3X+1)^2].
$$

Thus the violation window is $3/7<X<5/9$. At $X=7/5$ the cubic factor is proportional to $2197\lambda^3-19266\lambda^2+26039\lambda+5250$. Its negative root is about $-0.17776567757221252$, strictly **above** $-1/4$. This compares the same harmonic in two spectral problems. A BF test on the throat is a sufficient diagnostic in the cited setting. Passing it cannot establish stability of either the complete exterior or all throat perturbations.

The [symbolic derivation](../../durkee_reall.py) includes the flat limit and the whole window. The [separate Lean calculation](../../../lean/KerrThroatBF.lean) concerns the typed five-equation system at $X=7/5$. The transcription of the paper, sector identification and physical interpretation require human checking. Neither calculation enters the [main mode proof](../../../lean/EVANS.md).

## Additional screening and recent work

* [Murata & Soda](https://arxiv.org/abs/0803.1371) study a subset of perturbations of the asymptotically flat hole. [Murata](https://arxiv.org/abs/0812.0718) investigates superradiance and internal-sphere localization on Kerr–AdS₅ × S⁵. The latter has extra Kaluza–Klein sectors.
* [Noda & Motohashi](https://arxiv.org/abs/2206.07721) and [Monteverdi & Winstanley](https://arxiv.org/abs/2412.02814) concern test or quantum scalar fields, including equal rotations in the latter.
* [Colling & Liu, June 2026](https://arxiv.org/abs/2606.26263) construct charged rotating near-horizon geometries. [Santos, October 2026](https://arxiv.org/abs/2610.18956) separates gravitational perturbations for singly spinning Myers–Perry holes. [Liu, Miao & Tang, October 2026](https://arxiv.org/abs/2610.37908) study the charged $t^+$ scalar Kaluza–Klein tower and a near-horizon BF criterion. These papers address adjacent questions.

## Search record and limitations

I searched arXiv full text and the open web, including queries restricted to INSPIRE-indexed pages, through 15 December 2026. Search families paired “Kerr-AdS5”, “MP-AdS”, “Myers-Perry-AdS”, “equal angular momenta” or “equal rotations” with “extremal”, “cohomogeneity-1”, “axisymmetric”, “biaxial”, “m=0”, “scalar gravitational”, “purely imaginary”, “Durkee Reall”, “canonical energy”, “quasinormal”, “superradiant” and “instability”. I repeated searches for recent papers from 2024 onward and checked the distinctive rate prefix 0.002820201636. The theorem and equation references above point to the primary texts. I used titles and abstracts to screen studies of other fields and backgrounds.

This is a targeted search. It does not cover every citation, thesis, conference talk, unpublished computation or alternative harmonic convention. The narrowest defensible statement is that the search found no earlier explicit neutral $j=2$ exponential exterior mode at this example. A claim about the first proof of instability in any sector would be contradicted by prior work.
