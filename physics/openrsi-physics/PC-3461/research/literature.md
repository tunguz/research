# Biaxial vacuum horizons in five dimensions

**Literature and priority review, 14 December 2026**

I found no earlier paper resolving the locally spherical, rotating, biaxial vacuum problem at either sign of nonzero \(\Lambda\). This is a bounded finding about the sources searched. Priority remains unconfirmed. A particularly close antecedent is the perturbation spectrum of Durkee and Reall. Its angular determinant contains the exact factor governing all the homogeneous bifurcations in this project. The two perturbation variables have different meanings.

## What the paper can claim

The defensible headline is a sign-dependent answer to the linear-warp conjecture, under the stated smoothness, symmetry and topology hypotheses. The [proposed solution](../SOLUTION.md) constructs regular non-affine examples for every \(\Lambda<0\) and gives an integral argument forcing affinity for \(\Lambda>0\). The negative-sign description up to isometry is implicit. Claims about asymptotically AdS black holes, dynamical end states, or priority for every intermediate lemma would go beyond this evidence.

| Prior work | Overlap and boundary |
|---|---|
| Kunduri and Lucietti, [A classification of near-horizon geometries of extremal vacuum black holes](https://arxiv.org/pdf/0806.2051#page=31), equations (37), (86), §5.4 and the lemma after (177) | The reduction and affine Kerr–AdS solutions were known. The lemma rules out every non-affine **polynomial** warp for nonzero \(\Lambda\). Consequently the new AdS profiles must be non-polynomial, even when the first variation is polynomial. Their small-ring perturbation addresses a different topology. |
| Kunduri and Lucietti, [2013 review](https://arxiv.org/pdf/1306.2517#page=29), immediately after Theorem 4.5 | The theorem covering spherical sections and lens quotients there concerns zero cosmological constant. The subsequent paragraph explicitly leaves the nonzero case open. |
| Lucietti, [On the nonexistence of extreme anti-de Sitter black rings](https://arxiv.org/pdf/1808.02727#page=5), final paragraph and [equations (4)–(9)](https://arxiv.org/pdf/1808.02727#page=3) | The theorem excludes ring topology. The separate conjecture on locally spherical sections proposes linear \(\Gamma\) for both signs. The counterexample addresses precisely its negative-sign part. When proving positive rigidity, justify a signed base constant \(c\) separately from the displayed \(C^2\) convention. |
| Dunajski and Lucietti, [Intrinsic rigidity of extremal horizons](https://arxiv.org/abs/2306.17512), and Alex Colling, [Symmetries of extremal horizons](https://arxiv.org/pdf/2512.10200#page=27), concluding discussion | Intrinsic Killing symmetry is a major prior result. The sphere uniqueness result in the former concerns two-dimensional sections. A second commuting circle on general three-dimensional sections remains a separate assumption here. |
| Bahuaud, Gunasekaran, Kunduri and Woolgar, [Theorem 1.1 and Appendix A](https://arxiv.org/pdf/2409.00910#page=13) | The homogeneous \(SU(2)\) result assumes a left-invariant metric. It governs the equal-spin seeds. Biaxial symmetry permits inhomogeneous profiles. |
| Horowitz, Kolanowski and Santos, [A deformed IR](https://arxiv.org/pdf/2211.01385#page=32), equation (2.23) and §5 | There is a close precedent for less symmetric branches at discrete critical sizes in AdS\(_5\). Their backgrounds are static and electrically charged. The rotating vacuum construction needs its own nonlinear argument. |
| Colling and Liu, [Charged and rotating near-horizon geometries in five dimensions](https://arxiv.org/pdf/2606.26263#page=31), §§4–5 and Appendix | The recent charged examples deserve comparison when discussing entropy. Their extension allowing a cosmological constant in §5.2 uses constant \(\Gamma\) and Sasakian data. Their vacuum limits at zero cosmological constant do not supply the proposed non-affine AdS solutions. |

Two other nearby results have dimension restrictions. The vacuum constructions in [An infinite class of extremal horizons](https://arxiv.org/abs/1002.4656) and [Degenerate horizons, Einstein metrics, and Lens space bundles](https://arxiv.org/abs/1210.1268) concern even spacetime dimensions above four and odd dimensions above five respectively. The latter [also notes an equivalent ODE](https://arxiv.org/pdf/1210.1268#page=17). The rotating Nariai application in [Smooth Rigidity Near Extremal Horizons, §6](https://arxiv.org/pdf/2611.11495#page=38) concerns four-dimensional Kerr–de Sitter.

## An exact comparison with the gravitational perturbation spectrum

This calculation uses the published matrix in Durkee and Reall, [Appendix B, equation (B.58)](https://arxiv.org/pdf/1012.4805#page=38), after eliminating the final row and column as directed after (B.60). I did not find the following factorization and identification with the horizon Jacobi equation stated in the sources examined.

Let \(\ell\) be the AdS\(_5\) radius, \(\Lambda=-4/\ell^2\), \(L_2\) the AdS\(_2\) radius and \(r_+\) the base radius **in their coordinates**. Take \(N=1\), fibre Fourier number zero and scalar harmonic degree \(\kappa\ge2\). Use [equations (3.9), (3.10) and (3.22)](https://arxiv.org/pdf/1012.4805#page=11), [equation (B.8) for \(r_+^2/E^2\)](https://arxiv.org/pdf/1012.4805#page=30) and (B.39). Write
\[
 x=r_+^2/\ell^2,\qquad S=4\kappa(\kappa+1),\qquad D=S-8,
 \qquad M=\frac{r_+^2}{L_2^2}\mathcal O^{(2)}.
\]
Then \(r_+^2/L_2^2=4+12x,\ B^2/r_+^2=2(1+x),\ r_+^2/E^2=2+4x\). Thus \(z=\xi r_+^2/L_2^2\) obeys \(d=|z|^2=4+6x\).
The diagonal entries of \(M\) are \(F,G,G,D,D\), with
\(F=S+24+32x\), \(G=S+16+24x\).
Direct expansion gives
\[
\begin{aligned}
 Q(\mu)&=(G-\mu)(D-\mu)-4Dd,\\
 P(\mu)&=(F-\mu)Q(\mu)-12Sd(D-\mu),\\
 \det(M-\mu I)&=Q(\mu)P(\mu),\\
 \det M&=[S(S-8)]^2(S-24-40x).
\end{aligned}
\]
At \(x_*=(S-24)/40,\ \mu=0\), one has \(Q=SD>0\),
\(P_\mu=-SD-12d(S+8+24x_*)<0\), \(P_x=-40SD<0\).
Therefore a simple eigenvalue of this five-dimensional matrix crosses zero downwards as \(x\) increases. The crossing is interior for \(\kappa\ge3\). The \(\kappa=2\) zero lies in the flat limit. Simplicity here refers to the matrix for one harmonic, before counting angular degeneracies.

To compare with the horizon equations, normalize \(\Lambda=-1,c=1,\Gamma=m\). The [homogeneous metric](../POSITIVE_ISOMETRIES.md#global-identifications), with \(t=1/m\), has horizontal and fibre coefficients \(4/(t-3)\) and \(8(t-2)/(t-3)^2\) on the unit three-sphere. Hence \(x=m/(1-3m)\). The fibre coefficient in units of \(\ell^2\) is \(2x(1+x)\), in agreement with the equal-spin formula. For orbit coordinate \(u\), the [linearized equation](../BIFURCATION.md#2-exact-integral-formulation) on \(w=\delta(\Gamma'''/\Gamma)\) reads
\[
 -(1-u^2)w''+8u w'+(6-10x)w=0 .
\]
Its degree-\(n\) Jacobi eigenvalue is \(n(n+7)+6-10x\). With \(\kappa=n+3\), **the last determinant factor is exactly four times this eigenvalue**. The radii agree for every order,
\[
 x_*=\frac{(n+1)(n+6)}{10},\qquad n=0,1,\ldots .
\]
The first is \(3/5\). In particular the radius derived from the full area of the first homogeneous spherical cover obeys
\[
 \frac{1}{\ell}\left(\frac{A_H}{2\pi^2}\right)^{1/3}
 =\left(x\sqrt{2x(1+x)}\right)^{1/3}
 =\left(\frac{12\sqrt3}{25}\right)^{1/3}\simeq 0.940302 .
\]
The shift by three is consistent with the third derivative of a Legendre polynomial of degree \(n+3\) being proportional to the Jacobi polynomial of parameters \((3,3)\) and degree \(n\).

**What the crossing means.** For the separated Weyl perturbation the eigenvalue is \(\lambda=\mu/(4+12x)\). By [equations (2.24), (2.31) and (2.32)](https://arxiv.org/pdf/1012.4805#page=8), the weights \(\Delta_\pm=1/2\pm\sqrt{1/4+\lambda}\) reach \(1,0\) respectively. The effective Breitenlohner–Freedman threshold is \(\lambda=-1/4\). Crucially, immediately after (2.24) Durkee and Reall explain that their Weyl variable vanishes for deformations between near-horizon geometries. The spectral agreement therefore **does not identify that perturbation with the tangent to our branch**. It supplies no instability test at the bifurcation, no scaling dimension of the new geometric family, and no evidence by itself for a smooth exterior.

**Independent check against [Durkee and Reall, Figure 2](https://arxiv.org/pdf/1012.4805#page=19).** For \(\mu\le0\), \(Q=SD-(G+D)\mu+\mu^2>0\), and
\[
 \partial_\mu(P/Q)=-1-12Sd[(D-\mu)^2+4Dd]/Q^2<0 .
\]
Since \(P/Q\) tends to positive infinity as \(\mu\to-\infty\), an eigenvalue below the effective BF bound exists precisely when
\[
 P(-1-3x)=(S-21x-15)\,[S^2-(10x+14)S-15(3x+1)^2]<0 .
\]
The second factor decreases on \(x>0\) and equals \(32(S-15)(S+6)/147>0\) at the first factor's root. Thus for each \(\kappa\ge2\) the violation interval is
\[
 \frac{S-15}{21}<x<\frac{\sqrt{640S(S-9)}-10S-90}{270}.
\]
For \(\kappa=2\) this gives \(3/7<x<5/9\), recovering their rounded \(0.43\) and \(0.56\). The first bifurcation at \(3/5\) lies outside this interval.

[The SymPy check](durkee_reall.py) verifies the full characteristic polynomial, all five eigenvalues in the flat limit against (3.30), the crossing derivatives, the BF interval formula, the Jacobi factor and the metric normalization including Bahuaud et al. (A.5). Run `python3 -B research/durkee_reall.py` from the project root with SymPy installed. Tested with SymPy 1.14.0. It checks algebra starting from the transcribed matrix.

## Limits and search record

I used general web and arXiv full-text searches, including searches restricted to arXiv and INSPIRE-indexed pages. Representative queries were `"near-horizon geometries" "nonzero cosmological constant" five dimensions biaxial`, `"three-dimensional" "quasi-Einstein" compact torus symmetry`, `"Kerr–de Sitter" "extremal" five-dimensional horizon equations`, `"Myers-Perry-AdS" axisymmetric near horizon eigenvalues CP1`, and the exact title and identifier of Lucietti's 2018 paper. I inspected the primary sources linked above and searched for competing results through the review date, including 2026 preprints. Indexing delays, terminology, incomplete citation coverage and unpublished work could change the priority assessment. There was no exhaustive forward-citation export or external expert consultation.

An exterior construction needs separate boundary data. [Li and Lucietti, §5](https://arxiv.org/pdf/1509.03469#page=19) give a useful transverse-deformation method, specializing their five-dimensional examples to \(\Lambda=0\). [Hollands and Ishibashi](https://arxiv.org/abs/1408.0801) study instability criteria involving an actual black-hole background. Neither supplies the exterior required here.
