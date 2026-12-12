# Geometry, axes and isometry classes for PC-3461

This note proves the geometric assertions in [the proposed solution](SOLUTION.md). The base constant \(c\) is signed. The [symbolic checks](check_geometry.py) verify the reduction identities and algebra of the affine comparison.

For negative Λ the [geometric verification in Lean](GLOBAL_VERIFICATION.md) includes the smooth torus action, the interval, both axes and the induced and ambient field equations.

## Orbit space and reduction

The section is orientable. A deck transformation of \(S^3\) without fixed points is homotopic to the antipodal map by normalizing \((1-t)f(y)-ty\), so it preserves orientation. Use the given effective two-torus action. A stabilizer fixes orbit tangents pointwise by commutativity and acts faithfully on the normal slice, since an isometry fixing a point and its tangent space pointwise is the identity. There are no fixed points of the torus since \(SO(3)\) has rank one. The stabilizer at a two-dimensional orbit is trivial, and that at a one-dimensional orbit acts as the full rotation circle of the normal disk. The orbit space is a closed interval. A circle would give a torus bundle over the circle, contradicting finiteness of the fundamental group.

On the open interval choose an orthogonal section and linear angular coordinates \(\phi^i\), temporarily allowing any constant real change of basis. In the volume coordinate \(x\) we have
\[
 \gamma=A^{-1}dx^2+H_{ij}\,d\phi^i d\phi^j,\qquad A=\det H=|dx|^2,\qquad
 h=-u\,dx+\beta_i\,d\phi^i .
\]
In proper distance \(\rho\) from an axis, the squared length of the primitive collapsing generator is \(\rho^2+O(\rho^4)\), its pairing with the other generator is \(O(\rho^2)\), and the other length has positive limit. These pairings are smooth functions of \(\rho^2\) by rotation invariance, and the radial coefficient of \(h\) is \(\rho\) times such a function. Since \(|dx/d\rho|=\sqrt A\), \(x-x_I\) is a smooth function of \(\rho^2\) with nonzero first derivative in \(\rho^2\). Thus \(u,H,\beta\) are smooth in \(x\) up to the ends and \(A\) has simple zeros. Take \(G>0\) with \(G'/G=u\) and put \(Q=GA\). The freedom left in \(G\) is a positive constant factor.

Here is a direct derivation of the reduction in [Lucietti, equations (4)–(9)](https://arxiv.org/html/1808.02727), retaining both signs of \(c\). Set \(B=H^{-1}H'\). The nonzero Christoffel blocks, up to symmetry, are
\[
 \Gamma^x_{xx}=-A'/(2A),\qquad
 \Gamma^x_{ij}=-A H'_{ij}/2,\qquad
 \Gamma^i_{xj}=B^i{}_j/2 .
\]
Consequently \(\mathrm{Ric}_{xi}=0\), \(H^{-1}\mathrm{Ric}_{\rm ang}=-(AB)'/2\), and
\(\mathrm{Ric}_{xx}=-A''/(2A)+\det B/2\). The mixed horizon equation is \(\beta'=B^T\beta-u\beta\), so \(e=GH^{-1}\beta\) is constant. Write \(P=e^T H e\). The angular equation, its trace, and the radial equation using that trace give
\[
 (QB)'=-2\Lambda G\,\mathbf 1-ee^TH/G,\quad
 (GA')'=-4\Lambda G-P/G,\quad
 \det B=2u'+u^2-\frac{P/G^2+2\Lambda}{A}. \tag{1}
\]
Differentiate \(\det(QB)\) by the two-dimensional adjugate formula. Since \(\mathrm{tr}\,B=A'/A\) and \(e^THBe=P'\), this gives
\[
 0=(Q^2\det B)' + Q\left[2\Lambda G A'/A+(P A'/A-P')/G\right]
   =2Q(Q'''+6\Lambda G').
\]
The last equality uses the last two formulas in (1). Hence for some real \(c\),
\[
 Q''=-2c-6\Lambda G,\qquad P=G(QG'/G)'+2G(c+\Lambda G).
\]
The Gaussian null coefficient is
\[
 F=\tfrac12(|h|^2-\operatorname{div}h)+\Lambda
   =\frac{(A G')'}{2G}+\frac{P}{2G^2}+\Lambda
   =P/G^2-c/G .
\]
If \(e=0\), then \(h=-d\log G\) and \(F=-c/G\). In the radius \(\tilde r=Gr\) the metric takes the warped product form \(G(2\,dv\,dr-cr^2dv^2)+\gamma\), with hypersurface-orthogonal horizon generator. This case is static.

For \(e\ne0\) choose the first angular generator to be \(e\), choosing the second so that \(\det H=A\) still holds. This is always possible, including after normalizing \(x\) to \([-1,1]\). Then \(P>0\) in the interior, and the angular metric is \(P(d\phi^1+\omega\,d\phi^2)^2+(A/P)(d\phi^2)^2\). The 21 and 11 entries of (1) give
\[
 GP^2\omega'=k,\qquad
 (QP'/P)'=GP^2(\omega')^2-2\Lambda G-P/G .
\]
Thus \(K=k^2\) is the angular constant of [the solution](SOLUTION.md). Substitute these equations into
\(\det B=(P'/P)(A'/A-P'/P)-P^2(\omega')^2/A\) and use (1). The result is
\[
 0=(G P')'+(2G''-G'^2/G)P
 =\frac{G^2}{Q^2}\left[(Q^3G'''/G)'-10\Lambda Q^2G''\right].
\]
This proves necessity without assuming the sign of the base curvature.

Conversely the two scalar ODEs imply \(K'=0\). Reconstruct \(\omega\) by the preceding first-order equation, with \(k=\sqrt K\) and \(\omega(0)=0\) by a sign choice and shear. The trace, 21 and 11 entries recover the angular equation, since its residual after multiplication by \(H\) is symmetric. The preceding determinant substitution then recovers the radial equation. [The horizon calculation](check_horizon.py) checks the conservation law and all components independently. In Gaussian null coordinates use \(\tilde r=Gr\) and the displayed \(F\) to obtain (2) of [the solution](SOLUTION.md). [The spacetime calculation](audit_five.py) checks its Einstein equation directly for symbolic \(c,\Lambda\). The surface \(r=0\) is a degenerate Killing horizon of \(\partial_v\).

## Axes, signs and periods

If \(P\) vanishes at an end, then \(e\) collapses there, \(P\) has a simple zero in \(x\), and \(P>0\) at the other end. Indeed equal collapsing directions would leave infinite fundamental group. Expansion of
\(K=G(PQ'P'+PQP''-Q(P')^2)+2\Lambda G^2P^2+P^3\)
at the zero yields \(K=0\). In this case \(\omega=0\). Set \(D_2=Q/(GP)\), which stays positive at the \(P=0\) end and has a simple zero at the other. Equations (1) give
\[
 (Q D_2'/D_2)'=-2\Lambda G .
\]
The integrated left side is strictly negative by the endpoint signs of \(Q'\). Thus this case requires \(\Lambda>0\). When \(P\) is positive at both ends, \(K=0\) would force both collapsing directions to agree. In particular **every negative-\(\Lambda\) solution here has \(P>0,\ K>0\)**.

For the affine list \(G=m+ax\), \(Q=(1-x^2)(c+3\Lambda m+\Lambda ax)\), \(m>|a|\), set \(\delta=m^2-a^2\). Direct substitution gives
\[
 GP=cG^2+(c+2\Lambda m)\delta,\qquad P(\pm1)=2m(c+\Lambda m\mp\Lambda a),
\]
\[
 K=8m\delta(c+2\Lambda m)\big[(c+\Lambda m)^2-\Lambda^2a^2\big].
\]
For \(\Lambda<0\) the simple-zero and positivity conditions on \(Q\) are exactly \(c>|\Lambda|(3m+|a|)\), which gives \(P,K>0\). For \(\Lambda>0\) the endpoint conditions on \(P\) require \(c+\Lambda m\ge\Lambda|a|\). This suffices since \(GP\) is monotone or constant and the linear factor in \(Q\) is strictly positive. Exclude \(a=0,\ c=-\Lambda m\), which gives \(P=0\) identically. Equality with \(a\ne0\) gives precisely the single-rotation case, with a simple zero of \(P\) at \(I=\operatorname{sign}a\).

Write \(e_i=\partial_{\phi^i}\). For \(I=\pm1\) the normalized collapsing generator on the cover is
\[
 v_I=
 \begin{cases}
 \displaystyle\frac{2G_I\sqrt{P_I}}{|Q'_I|}(-\omega_I e_1+e_2),& P_I>0,\\[6pt]
 \displaystyle 2\sqrt{\frac{G_I}{Q'_I P'_I}}\,e_1,& P_I=0.
 \end{cases}
\]
They are independent, since \(\omega'>0\) for \(K>0\) and the two axes collapse different coordinate circles for \(K=0\). Use the single lattice generated by \(2\pi v_-,2\pi v_+\). There is no requirement that \(e_1\) itself have closed orbits.

In proper distance, \(x-I=Q'_I\rho^2/(4G_I)+O(\rho^4)\), smooth in \(\rho^2\) by integrating the radial metric in \(\sqrt{|x-I|}\) and inverting. Thus \(\gamma(v_I,v_I)=\rho^2+O(\rho^4)\), the mixed angular coefficient and \(h(v_I)\) are \(O(\rho^2)\), and the other length has positive limit. For \(P_I=0\), use the smooth positive ratio \(Q/(GP)\) there. All these coefficients are smooth in \(\rho^2\), and \(h_\rho\) is \(\rho\) times a smooth function of \(\rho^2\). With \(\theta\) the collapsing angle, the leading disk metric is Euclidean, and \(\rho^2d\theta,\rho\,d\rho\) are smooth Cartesian one-forms. This also proves smoothness of the extra spacetime terms since \(P(d\phi^1+\omega\,d\phi^2)=\gamma(e_1,\cdot)\).

The filling is \(S^3\) by the standard action on the two complex coordinates, with the first circle collapsing at \(-1\). Van Kampen gives the fundamental group as the torus lattice modulo the span of the two primitive collapsing generators. Any enlargement keeping both primitive therefore corresponds to a finite subgroup of the covering torus whose projections to both circles are injective. These are precisely the cyclic groups generated by
\[
 (z_1,z_2)\longmapsto(e^{2\pi i/p}z_1,e^{2\pi i q/p}z_2),
 \qquad \gcd(p,q)=1 .
\]
Take \(p=1\) for the cover. A primitive angular basis changes the volume coordinate only by a constant nonzero scale and translation.

Finally \( |\star_\gamma(h\wedge dh)|=|k|/G^3\) when \(K>0\). When \(K=0\), the angular term of \(h\) is \((P/G)d\phi^1\), with a nonzero multiple of \(\rho^2 d\theta\) to leading order at the \(P=0\) axis. In either case \(dh\ne0\) at some axis, which precludes staticity by the Frobenius condition on the horizon generator.

## Every admissible affine solution comes from Kerr–(A)dS

Use the [Kerr–Schild form of Gibbons, Lü, Page and Pope, equations (2.3)–(2.7)](https://arxiv.org/pdf/hep-th/0404008#page=7) with \(\lambda=\Lambda/4\). This avoids dividing by \(c\) when the base is flat. Reverse the interval if necessary so \(a\ge0\). Define
\[
 s=a/m,\quad t=c/m,\quad R=\frac{2(1-s^2)}{t+2\Lambda},\quad
 M=\frac{1}{2(1-\lambda R)},\quad u_1=M(1-s),\quad u_2=M(1+s).
\]
Here \(M\) is the mean warp in the Kerr normalization. Choose the squared horizon radius \(r_+^2=R\) and rotation parameters \(a_i^2=R(1/u_i-1)\). The inequalities above give \(R>0,\ 1-\lambda R>0\) and \(0<u_1\le u_2\le1\), since
\[
 1-u_2=\frac{(1-s)[t+\Lambda(1-s)]}{2t+3\Lambda+\Lambda s^2},\qquad
 \Xi_{1,2}=1+\lambda a_{1,2}^2=\frac{t+3\Lambda\pm\Lambda s}{2M(t+2\Lambda)}>0 .
\]
The excluded static case is the only case with both rotations zero. Let
\[
 V(y)=(1-\lambda y)(y+a_1^2)(y+a_2^2)/y .
\]
Choose the Kerr mass by \(2M_{\rm BH}=V(R)\). Degeneracy \(V'(R)=0\) is equivalent to
\(a_1^2 a_2^2=R^2[1-\lambda(2R+a_1^2+a_2^2)]\), or \((1-\lambda R)(u_1+u_2)=1\).

For clarity, in the Kerr–Schild coordinates take \((\mu_1,\mu_2)=(\sin\theta,\cos\theta)\) and
\[
 \chi(r)=\partial_\tau+\sum_i\Omega_i(r)\partial_{\varphi_i},\qquad
 \Omega_i(r)=a_i(1-\lambda r^2)/(r^2+a_i^2).
\]
Here \(\tau\) denotes Kerr time. With the paper's Kerr–Schild one-form \(k_{\rm KS}\) and functions \(U,F_{\rm KS}\), one has
\(k_{\rm KS}(\chi)=(1-\lambda r^2)F_{\rm KS}\), \(U/F_{\rm KS}=V(r^2)\).
For any time or angular coordinate vector \(Y\),
\[
 g(\chi(r),Y)=\frac{2M_{\rm BH}-V(r^2)}{U}\, k_{\rm KS}(\chi(r))k_{\rm KS}(Y).
\]
The polar cross term is zero. Thus \(\chi(r_+)\) generates a degenerate horizon. Hold \(\varphi_i-\Omega_i(r_+)\tau\) fixed and scale \(r=r_++\varepsilon r_{\rm NH}\), \(\tau=v/\varepsilon\). The limiting metric component \(g_{v r_{\rm NH}}\) is
\[
 G_{\rm K}=g(\chi(r_+),\partial_r)|_+
 =u_1\sin^2\theta+u_2\cos^2\theta .
\]
The rotation vector has components \(-\Omega_i'(r_+)\) by differentiating the preceding identity at the multiple root. Since \(g(\chi(r),\partial_\theta)=0\), changing radius to \(G_{\rm K}r_{\rm NH}\) gives the exact term \(-d\log G_{\rm K}\) in the one-form.

Set \(U_+=R+a_1^2\cos^2\theta+a_2^2\sin^2\theta\), \(\Delta_\theta=1-\lambda R+\lambda U_+\). The induced metric satisfies
\[
 \gamma_{\theta\theta}=U_+/\Delta_\theta,\qquad
 \sqrt{\det\gamma}=\frac{(R+a_1^2)(R+a_2^2)}{\sqrt R\,\Xi_1\Xi_2}\sin\theta\cos\theta .
\]
Thus \(x=\cos 2\theta\) is a normalized volume coordinate, and
\[
 G_{\rm K}=M(1+sx),\qquad
 Q_{\rm K}=\frac{4G_{\rm K}\Delta_\theta(1-x^2)}{U_+}
          =M(1-x^2)(t+3\Lambda+\Lambda s x).
\]
These are exactly the desired \(G,Q\) up to common scale. The reconstruction and primitive periods fix the pair on the cover up to isometry. Conversely the Kerr calculation gives affine \(G\) for every regular member, including equal spins. The AdS formulas agree with [Kunduri and Lucietti, Appendix C](https://arxiv.org/html/0806.2051#A3).

## Isometries of horizon data

[The quotient verification](LENS_SPACES.md) gives the full label table and explains why a different choice of torus introduces no further compatible deck groups. [Lean checks the lattice comparison](lean/LensClassification.lean) using the original regular-axis conditions.

For global isometry classes normalize \(G\) by its mean or, when \(\Lambda<0\), by \(c=1\). The exact part \(-d\log G\) is intrinsic since the angular part is co-closed. Any effective two-torus in the compact isometry group of \((\gamma,h)\) is maximal. A larger torus would act freely on the principal stratum by commutativity and effectiveness, so would have a three-dimensional orbit, making the section a torus. By conjugacy of maximal tori in the identity component, one may compose a pair isometry with a target symmetry to make it torus-equivariant. It sends the normalized volume coordinate to \(\sigma x,\ \sigma=\pm1\). The functions \(G,Q=G|dx|^2\) then agree, as does \(c\).

The vector \(e_1=G(h+d\log G)^\sharp\) is intrinsic. Orthogonality at \(x=0\) and \(\det H=A\) fix \(e_2\) up to sign. When \(K>0\), choosing \(\omega'>0\) forces this sign under the isometry to be \(\sigma\). The ordered rods are therefore preserved for \(\sigma=1\), or swapped and both negated for \(\sigma=-1\). In particular \(p\) is fixed, and the lens label obeys
\[
 q\longmapsto q\quad(\sigma=1),\qquad
 q\longmapsto q^{-1}\pmod p\quad(\sigma=-1).
\]
The inversion is tied to reflecting the profile. For \(K=0\) the sign of \(e_2\) is free, permitting also \(q\mapsto-q\). These operations suffice, since the indicated interval and angular maps preserve the reconstructed data and carry the lattices to one another.

Locally one discards the lens labels. For \(K>0\), the twist scalar above determines \(G\) up to scale. For \(K=0\), the affine formulas give
\[
 |h|^2+\Lambda=\frac{\Lambda a^2+2cm+3\Lambda m^2}{G^2}
              =\frac{\Lambda(m+|a|)^2}{G^2}.
\]
When \(G\) varies, on a regular open set a local isometry must take its level surfaces to one another. On each surface it is an affine map between flat angular patches, independent of \(x\) by orthogonality. The unit volume determinant forces the interval map to be affine too, say \(y=b x+d\). The identities \(G_2(y)=\text{const}\cdot G_1(x)\) and \(A_2(y)=b^2 A_1(x)\) extend throughout the overlap by interior analyticity of the ODEs. The endpoints must coincide under the map since \(A\) is positive inside and zero at the ends. Thus \(y=\pm x\) in normalized coordinates. For constant \(G=m\), \(|h|^2=2(c/m+\Lambda)\) already determines the solution on the cover.

## Why moving the horizon cannot identify different throats

The argument below uses an axis and analytic continuation. A [second pointwise proof](LENS_SPACES.md#3-why-moving-the-horizon-gives-no-further-identifications) applies wherever \(dh\ne0\), with the [linear algebra of the differential verified in Lean](lean/LensBoost.lean).

Consider the five-metric in (2) of [the solution](SOLUTION.md). Write \(V\) for the tangent distribution of the three-dimensional leaves at fixed \((v,r)\) and \(B=V^\perp\). The base metric \(2\,dv\,dr-cr^2dv^2\) has constant curvature. Local orientation-preserving base isometries lift because they change \(r\,dv\) by a locally exact form, canceled by translation along \(e_1\). A base isotropy therefore lifts to a pure boost on \(B\) fixing the chosen leaf pointwise, by choosing the translation constant there. The second fundamental form of the leaf takes values in the boost-fixed subspace of \(B\), hence vanishes.

Use \(R_{abcd}=g(e_a,R(e_c,e_d)e_b)\) with \(R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}\). Take null \(\ell,n\in B\) with \(\ell\cdot n=1\). Define
\[
 D=R(\ell,n,n,\ell),\qquad S(X,Y)=R(\ell,X,n,Y),\qquad T=S_{\rm skew}
 \quad (X,Y\in V).
\]
Bianchi gives \(R(\ell,n,X,Y)=2T(X,Y)\). On \(r=0\) choose \(\ell=\partial_v,\ n=\partial_{\tilde r}\) in Gaussian null coordinates. The normal connection is \(g(n,\nabla_X\ell)=-h(X)/2\), by differentiating \(g_{vX}=\tilde r h(X)\). Total geodesicity then gives \(R(n,\ell,X,Y)=-dh(X,Y)/2\), hence \(T=dh/4\). The lifted base action transports the calculation to other leaves.

At a point the Lie algebra preserving the curvature tensor is invariant under the adjoint boost and so splits into the boost weights \(0,1,-1\) in the Lorentz algebra. Every weight-one generator acts by
\[
 N\ell=0,\qquad Nn=-X,\qquad NY=\gamma(X,Y)\ell\quad (Y\in V).
\]
Infinitesimal invariance of \(R(\ell,n,n,Y)\) and of \(R(n,X,Z,U)\) for \(Z,U\perp X\) in \(V\) gives respectively
\[
 (D\gamma-S_{\rm sym})(X,Y)-3T(X,Y)=0,\qquad
 |X|^2 R(n,\ell,Z,U)=0 .
\]
At the axis with \(dh\ne0\), write \(V=E\oplus L\) for the rotating disk plane and fixed line. By circle invariance \(S_{\rm sym}\) is scalar on \(E\) with no mixed block, and \(T\) is a nonzero multiple of the area form of \(E\). If \(X\ne0\), the second identity forces \(X\in E\). Taking \(Y\) a quarter-turn of \(X\) contradicts the first. Exchanging \(\ell,n\) rules out weight minus one as well.

Injectivity of \(X\mapsto N_X\cdot R\) for each weight is open, hence holds near that axis. In an interior analytic frame its maximal minors are real analytic in \(x\), since the ODEs are nonsingular there. Thus both maps are injective on a dense open set. At those points the stabilizer algebra preserves \(V\oplus B\). Any pure boost in it must have zero rotation on the positive definite \(V\), since a nonzero skew rotation would have imaginary eigenvalues. Its kernel is therefore exactly \(V\). Every local spacetime isometry carries the lifted boosts to pure boosts, so preserves the leaf distribution by density and continuity.

Such an isometry induces a map on the base. The horizontal metrics are \(G\) times base metrics, so \(d_{\rm leaf}\log G\) is preserved. Moreover the vertical projection of the bracket of horizontal lifts, divided by the oriented horizontal area form, recovers \(e_1/G\) up to sign. Indeed the lifts are \(\partial_v-r e_1,\partial_r\), their bracket is \(e_1\), and the area form is \(G\,dv\wedge dr\). This recovers the angular part of \(h\) up to sign. If needed, simultaneously negating both angles on the target leaf corrects that sign and preserves every lattice. Thus a spacetime isometry yields an isometry of the horizon data, locally or on whole leaves as appropriate. The converse follows from the Gaussian null reconstruction, since \(F\) is determined by \((\gamma,h)\).
