# What a global exterior must do at the horizon and at infinity

Every non-affine throat in the spherical family admits a test of the *normalizable* boundary data. Under the stationary biaxial and regularity assumptions below, **the connected spatial rotation group preserving the boundary stress tensor must be exactly the axial torus**. In particular a round source metric with the homogeneous equal-spin Kerr response would be impossible. A round source metric with an inhomogeneous response remains a possibility. The argument is nonlinear and makes no proximity assumption to Kerr. We also give numerical bounds for two reflection-symmetric examples.

## Intrinsic data and the horizon generator

Take the spherical cover and the units of the [reconstruction](../../GEOMETRY.md), with \(\operatorname{Ric}=-g,\ L=2,\ c=1\). For any smooth degenerate Killing horizon with these near-horizon data, use Gaussian null coordinates with affine transverse coordinate \(\rho=G r\) in the near-horizon limit, and generator \(\chi=\partial_v\). Write
\[
 g=2dv\,d\rho+\rho^2 F(\rho,x)dv^2
       +2\rho h_i(\rho,x)dv\,dx^i+\gamma_{ij}(\rho,x)dx^idx^j .
\]
Suppress the radial argument for fields at zero. With \(k=\partial_{\phi^1}\) in the reconstruction basis, \(P=|k|^2_\gamma,\ A=Q/G\),
\[
 h=(k^\flat-dG)/G,\quad F=(P-G)/G^2,\qquad
 \Delta_\gamma G=(A G')'=P/G-2+2G .
\]
Taking the trace of the horizon Einstein equation gives
\[
 R_\gamma=\tfrac12 |h|^2-\operatorname{div}_\gamma h-3
          =\frac{3P-A(G')^2}{2G^2}-\frac2G-1 .
\]
The last derivative term in the numerator vanishes at the reflection plane by symmetry and at an axis by regularity.

Run `python3 research/exterior/global_checks.py` with Python and python-flint, assertions enabled. It first runs the [contraction check](../spectrum/audit_existence.py) for each exact horizon. On each of 256 intervals it bounds the constant term of the rescaled polynomial below, then subtracts the sum of the absolute nonconstant coefficients and the uniform enclosure error. It does this for \(P-G-F_{\min}G^2\) and \(F_{\max}G^2-P+G\). The [charge formulas](../physics.md#1-charges-from-axis-data) use the endpoint enclosures. All displayed values other than strict inequalities are rounded, with error below \(10^{-6}\).

| \(\tau\) | Uniform bound | \(R_\gamma(0)\) | \(R_\gamma(1)\) | \(a_H\) | \(j_-=j_+=j\) |
|---:|:---|---:|---:|---:|---:|
| −6 | \(1.27<F<3.03\) | 0.311754 | 1.542307 | 3.482279 | 10.357711 |
| 4 | \(1.10<F<2.01\) | −0.631965 | −1.128508 | 3.660236 | 11.088411 |

Thus \(\chi\) is spacelike throughout a sufficiently small exterior collar, by compactness. Even without symmetry of the profile, integrating \(Q''=-2+6G\) with the regular endpoint slopes gives \(\int_{-1}^1G\,dx<2/3\). Hence
\[
 \int_{-1}^1 GF\,dx=2-2\int_{-1}^1G\,dx>2/3 .
\]
In general there is at least one open patch with spacelike generator just outside. Any independent combination of time translation and the two rotations has a nonzero spatial projection on principal horizon orbits, so it too is spacelike somewhere. This precludes a globally causal Killing field in that span. It leaves the boundary angular velocities undetermined. In particular, if \(L\max_i|\Omega_i|<1\) in a nonrotating frame at round infinity, \(\chi\) must change causal type along the way. No instability conclusion follows from the failure of the [Hawking–Reall causal criterion](https://arxiv.org/abs/hep-th/9908109). Equal-spin extremal Kerr–AdS itself has \(G=m<1/3,\ P=2m(1-m)\) and \(F=1/m-2>1\).

## A necessary condition on the boundary stress

The following observation extends the scalar-curvature test to every nonconstant \(G\). Eliminating \(P\) from the identities above gives
\[
 3\Delta_\gamma G=2(R_\gamma+4)G-2+|dG|_\gamma^2/G .
\]
If \(R_\gamma\) were constant, evaluation at a minimum and a maximum on the smooth compact section would give \((R_\gamma+4)G_{\min}\ge 1\ge (R_\gamma+4)G_{\max}\). Thus \(G\) would be constant. On the principal interval the ordinary differential equations for \(Q,G,P\) displayed in the [reduction](../../GEOMETRY.md#orbit-space-and-reduction) solve for their second derivatives with analytic right hand sides since \(G,Q,P>0\). Hence \(R_\gamma\) and \(F\) are analytic there. Since \(R_\gamma\) varies and \(F\) is positive somewhere, any principal patch contains a smaller patch with \(dR_\gamma\ne0\) and \(F\ne0\).

Assume all of the following.

1. The smooth stationary vacuum exterior has commuting time and axial fields \(T,m_1,m_2\), preserving the horizon. At round conformal infinity \(T\) induces a nonrotating time translation and \(m_1,m_2\) generate a maximal rotation torus. The latter induce independent rotations on the principal part of the horizon section. The horizon generator is \(\chi=T+\Omega_i m_i\), up to constant scaling.
2. In units of \(L\), the boundary metric is the Einstein cylinder \(-dt^2+d\Omega_3^2\). Assume the Fefferman–Graham regularity and collar hypotheses of [Holzegel and Shao, Theorem 6.11](https://arxiv.org/pdf/2207.14217#page=42) on a time slab longer than \(\pi\), so the generalized null convexity condition holds [as in Proposition 1.16](https://arxiv.org/pdf/2207.14217#page=7).
3. A connected open region of the exterior approaches a point of the conformal boundary in the interior of that slab and contains a one-sided collar over a principal horizon patch. On this region the span of the three Killing fields contains a timelike vector at each point. The timelike combination may vary. Alternatively assume directly that this region is real analytic. Connection of the two collars through such a region is an exterior hypothesis.

The timelike-span condition suffices for interior analyticity. Around each point choose a constant timelike combination as local time translation. Harmonic coordinates adapted to it exist locally. On time-independent functions the wave operator has positive definite spatial principal part since covectors annihilating a timelike vector are spacelike. Solve the resulting elliptic Dirichlet problems on small spatial balls to correct the spatial coordinates and to add a spatial function to time, making all coordinates harmonic. Local invertibility follows by rescaling the balls to unit size, where the corrections to the original coordinate gradients tend to zero. The stationary harmonic-coordinate Einstein equations have analytic nonlinearities and scalar elliptic principal part on each metric component. [Interior analytic regularity](https://doi.org/10.2307/2372830) applies. The analytic charts are compatible by the exponential map characterization of local isometries.

**Proof of the stress restriction.** In four boundary dimensions the stress tensor is a nonzero constant times the fourth-order Fefferman–Graham coefficient plus local source terms [de Haro, Skenderis and Solodukhin, (3.15)](https://arxiv.org/pdf/hep-th/0002230#page=11). A rotation preserving the stress therefore preserves the full holographic data. The quoted Killing extension theorem gives the same rotations as Killing fields in a collar, preserving their brackets and commutation with time translation.

Any larger connected subgroup of \(SO(4)\) containing the maximal torus contains a \(\mathfrak u(2)\) algebra including both torus generators. Indeed, the two Cartan elements in \(\mathfrak{su}(2)_+\oplus\mathfrak{su}(2)_-\) isolate a nonzero root plane by commutation with any generator outside the torus. Continue this local algebra into the exterior collar of the horizon by [Nomizu's theorem, as stated in Chruściel, Theorem 2.1](https://arxiv.org/pdf/gr-qc/9610011#page=6). One can work on the universal cover of the analytic region and restrict to a small patch with \(dR_\gamma\ne0\) and \(F\ne0\). Brackets persist by uniqueness. Each field extends smoothly up to the horizon on that patch by linear Killing transport of the field and its covariant derivative along transverse coordinate curves. This step uses smooth curvature up to the horizon.

These additional fields are tangent to the horizon. For \(Y\) commuting with \(\chi\), the identity \(Y(\chi^2)=0\) gives \(2\rho F Y^\rho+O(\rho^2)=0\), hence \(Y^\rho=0\) at the horizon. On the extra root plane the action of \(\chi\) is either zero or an invertible rotation generator. In the latter case each field is \(X=[Y,\chi]\), so \(g(X,\chi)=Y(\chi^2)/2=0\) at the degenerate horizon. This proves tangency in both cases.

Each field preserves the induced degenerate metric and its kernel, hence projects along the generators to a local Killing field of \(\gamma\). The projection of \(\mathfrak u(2)\) is faithful because every nonzero ideal meets its Cartan algebra, which already acts faithfully on the section. But at a point with \(dR_\gamma\ne0\), evaluations of local Killing fields lie in the two-dimensional tangent plane to the scalar level set. Isotropy can have dimension at most one, since its derivative is skew and fixes the nonzero gradient. A Killing field is determined by its value and derivative there. The resulting dimension bound of three contradicts the four-dimensional algebra. This excludes enhancement of either chirality.

**Why equal spins leave room.** On the unit round cylinder use \(d\Omega_3^2=d\theta^2+\sin^2\theta\,d\phi_1^2+\cos^2\theta\,d\phi_2^2\), \(x=\cos 2\theta\) and \(H=\partial_{\phi_1}+\partial_{\phi_2}\). A smooth perturbation of the stress satisfying the homogeneous Ward identities is
\[
 \delta T=\tfrac12(3x^2-1)\,dt\odot H^\flat .
\]
It is traceless and conserved by stationarity, the Killing equation and \(H(x)=0\). The total energy variation vanishes, and each angular charge variation is proportional to \(\int_{-1}^1(3x^2-1)(1\pm x)\,dx=0\). The momentum density has nonconstant norm, inconsistent with a transitive spatial symmetry. This illustrates the freedom in boundary constraints alone. Realization by a regular bulk solution is a separate problem.

## Further exclusions and checks

**Supersymmetry.** A smooth causal Killing field \(V\) preserving the horizon and satisfying \(d(V^2)=0\) there must vanish identically in a connected completion. Indeed on the horizon \(V=f(v,x)\chi\). The \(\rho\rho,\rho v,\rho i\) Killing equations give
\(\partial_\rho V^v=0,\ \partial_\rho V^\rho=-\partial_v f,\ \partial_\rho V^i=-D^i f\) there. Then \(\partial_\rho V^2=-2f\partial_v f=0\) makes \(f\) independent of \(v\). At first order in \(\rho\) the spatial Killing equation is \(D_iD_j f=h_{(i}D_{j)}f\). Its trace and the maximum principle on the compact section make \(f\) constant. The Killing field \(V-f\chi\) now vanishes on the horizon. Its derivative annihilates all tangents and has rank at most one, hence vanishes by skew symmetry. Killing transport yields \(V=f\chi\), impossible for nonzero \(f\) by the spacelike patch. In particular this excludes a smooth supersymmetric extension in minimal gauged supergravity with vanishing Maxwell field and horizon-preserving spinor current. The [spinor bilinear identities of Gauntlett and Gutowski, §2](https://arxiv.org/pdf/hep-th/0304064#page=5) give a nonzero causal Killing vector with norm squared equal up to sign to a smooth scalar square.

**Mass.** For one horizon with no other inner ends contributing, Komar angular charges agree with the asymptotic charges on an invariant spacelike slice, since \(\operatorname{Ric}(m_i,n)=0\) for its normal \(n\). Under the spin, completeness, falloff, energy and inner boundary hypotheses of [Chruściel, Maerten and Tod, Theorem 2.1 and (3.8)](https://arxiv.org/pdf/gr-qc/0606064#page=10), the vacuum-subtracted Hamiltonian mass satisfies \(LM\ge |J_1|+|J_2|\). Those hypotheses require separate verification for any proposed initial slice. If the primitive horizon rotations agree up to signs and exchange with the boundary plane rotations, the table gives
\[
 \frac{4G_5M}{\pi L^2}\ \ge 2j\
 >\begin{cases}20.7154&(\tau=-6),\\22.1768&(\tau=4).\end{cases}
\]
For a general integral unimodular basis change replace \(2j\) by \(j(|a|+|b|)\), where \((a,b)\) is the transformed primitive charge pair from \((1,1)\). The [extended Smarr formula (1.5)](https://arxiv.org/pdf/1012.2888#page=3), when applicable at extremality, reads \(2M=3\Omega_iJ_i-2pV\), \(p=3/(4\pi G_5 L^2)\). Both the asymptotic normalization of the angular velocities and thermodynamic volume require exterior information.

**Angular velocities.** In the usual circular stationary ansatz there is a further necessary sign. On an invariant time slice let the lapse be \(N>0\), the axial shift be \(\beta=\beta^i m_i\) with invariant coefficients and the extrinsic curvature be \(K_{ab}=(\mathcal L_\beta g_{\mathrm{slice}})_{ab}/(2N)\). This convention gives \(8\pi G_5J_i=\int K(m_i,\nu)\,dA\) with normal \(\nu\) toward infinity. The trace of \(K\) vanishes by axial invariance, so the vacuum momentum constraint gives \(D_a K^{ab}=0\). Integrate \(D_a(K^{ab}\beta_b)=N|K|^2\) between truncated ends. Assume the shift tends uniformly to zero at infinity and to \(-\Omega_i m_i\) at the horizon, with the absolute integrals of the axial flux densities bounded at both ends. For a single horizon this yields
\[
 8\pi G_5\sum_i\Omega_iJ_i=\int N|K|^2\,dV>0 ,
\]
where strict positivity follows from nonzero spins. In the positive horizon basis of the examples this forces \(\Omega_-+\Omega_+>0\). This condition allows unequal angular velocities.

**Scope of existing inequalities and uniqueness.** The [five-dimensional area inequality of Alaee, Khuri and Kunduri, §2](https://arxiv.org/pdf/1712.01764#page=3) assumes nonnegative cosmological constant. The [extremal uniqueness theorem of Figueras and Lucietti, Theorem 2](https://arxiv.org/pdf/0906.5565#page=4) assumes asymptotic flatness and Ricci flatness. In a block orthogonal stationary biaxial metric, let \(B\) denote the three-dimensional Killing Gram matrix and \(w=\sqrt{-\det B}\). The Killing block of the Einstein equations gives \(D_a(wB^{-1}D^a B)=-2\Lambda w I_3\) with \(D\) the quotient derivative. Its trace gives \(\Delta w=-3\Lambda w\), so the harmonic coordinate used in the flat reduction is unavailable. These results supply no exclusion of the remaining inhomogeneous response.
