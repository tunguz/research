# PC-3461 · Classification for positive cosmological constant

**Theorem.** Fix $\operatorname{Ric}(g_5)=\Lambda g_5$ with $\Lambda>0$ and the assumptions of [PC-3461](sources/PC-003461.json). Every nonstatic near-horizon geometry in this class is locally the near-horizon limit of a degenerate five-dimensional Kerr–de Sitter horizon. On the spherical cover there is exactly one isometry class for each pair

$$
\boxed{0\le s<1,\qquad t+\Lambda\ge\Lambda s,\qquad t+\Lambda>0.}
$$

Here $s$ is the absolute slope of the affine warp divided by its mean in a volume coordinate on $[-1,1]$, and $t$ is the signed base constant divided by the same mean. The full list includes the rotating Nariai and triple-root cases. The [isometry and quotient proof](POSITIVE_ISOMETRIES.md) gives the discrete identifications for lens spaces, including equal spins and single rotation. These statements concern the near-horizon limit and require no assumption about a global black-hole exterior.

**Verification scope.** Lean proves the classification of the orbit data in the challenge, including necessity, existence for every allowed pair, and uniqueness of the angular matrix up to the remaining choice of basis. Lean also proves the match to the Kerr parameters and the radial factorization. The [intrinsic reduction](lean/POSITIVE_GLOBAL.md) derives the two alternatives from the horizon equation, gives the lens model including both axes and verifies the five-dimensional pullback on regular orbits. The [local isometry theorem](lean/PositiveGlobalMaps.lean) classifies interior germs of the pair by $(s,t)$. Smooth extension of the comparison in disk charts, the derivation from the ambient Kerr metric and the full classification of global spacetime isometries still rely on the written arguments here and in the linked note. This is a positive-sign result. The [counterexample at negative sign](NON_KERR.md) still rules out the universal challenge proposition.

## 1. From a smooth horizon to the registered equations

By the [orbit and filling argument](POSITIVE_ISOMETRIES.md#normalization-and-smooth-filling), the orbit space of the compact section is an interval with two distinct primitive collapsing circles. On the interior take orthogonal orbit coordinates with constant volume density one. Write

$$
\gamma=\frac{dx^2}{D}+H_{ij}\,d\phi^i d\phi^j,\qquad
D=\det H,\qquad h=-u\,dx+\beta_i\,d\phi^i.
$$

At each axis, proper radial distance $\rho$ gives a disk with smooth rotational symmetry. The collapsing length squared is $\rho^2+O(\rho^4)$ and the mixed pairing is $O(\rho^2)$. The angular coefficients are smooth in $\rho^2$, and the radial coefficient of $h$ is $\rho$ times such a function. Since $|dx/d\rho|=\sqrt D$, the variable $x-x_I$ is a smooth function of $\rho^2$ with nonzero first derivative at zero. Thus $u,H$ are smooth in $x$ through the ends and $D$ has simple zeros there. For a period-$2\pi$ collapsing generator $v_I$ this gives $D'(I)(v_I^THv_I)'(I)=4$ with one-sided derivatives. Positivity of the noncollapsing length gives positive trace. If the two collapsing directions were parallel the fundamental group would be infinite.

Choose $G>0$ solving $G'=uG$. The mixed equation gives $(GH^{-1}\beta)'=0$, so $e=GH^{-1}\beta$ is constant. To see why $e$ cannot vanish, the calculation of the signed constant in [the general reduction](GEOMETRY.md#orbit-space-and-reduction) applies before choosing an angular basis. It gives the Gaussian null coefficient $F_{\mathrm{GN}}=e^THe/G^2-c/G$. For $e=0$ the resulting metric is a warped product $G(2\,dv\,dr-cr^2dv^2)+\gamma$ with hypersurface-orthogonal generator, excluded by nonstaticity.

Set $e_1=e$ and choose $e_2$ so the angular determinant equals $D$. A change $x\mapsto \alpha x+\delta$ scales $|dx|^2$ by $\alpha^2$, so one can normalize the interval and compensate by a constant rescaling of $e_2$. These are real angular vectors. The period lattice is recovered afterwards. Now $H=\left(\begin{smallmatrix}P&Y\\Y&Z\end{smallmatrix}\right)$ with $P>0$ inside and $\beta=He_1/G$ in this basis. These are precisely the coordinate conventions of the registered hypotheses. [The generic tensor calculation](check_positive_reduction.py) starts with three independent angular entries and an arbitrary invariant one-form. It checks the mixed, angular and radial equations from the Levi-Civita connection.

## 2. Necessity without a sign assumption on the base

[PositiveReduction.lean](lean/PositiveReduction.lean) begins with the original `RegularSphericalData` and `VacuumEquations` on an arbitrary closed interval. Put $E=\det H'$, $F=2GG''-(G')^2$ and $Q=GD$. The two-by-two adjugate formula gives $H'\operatorname{adj}(H)H'=D'H'-EH$. The angular equations then read

$$
D H''=-\frac{G'}G D H'-(E+2\Lambda)H-\frac{(He_1)(He_1)^T}{G^2}.
$$

Taking the determinant derivative and using the radial equation yields

$$
D''=-\frac{G'}G D'-\frac{P}{G^2}-4\Lambda,\qquad
G^2(E+2\Lambda)+P=D F.
$$

In particular $P''=-(G'/G)P'-(F/G^2)P$, $Y$ satisfies the same linear equation, and $Z$ has the additional source $1/G^2$. These give

$$
E'=-2(G'/G)E-\frac{F}{G^2}D'+\frac{P'}{G^2},\qquad
P'-D'F+2\Lambda GG'=DG G''' .
$$

The second identity follows by differentiating $G^2(E+2\Lambda)+P=DF$. Substitution into the derivative of $GD^2(P'-D'F+2\Lambda GG')$ and into the derivative of $P/G-2\Lambda G-D'G'-DG''$ gives

$$
\left(Q^3 G'''/G\right)'=10\Lambda Q^2G'',\qquad
P/G-2\Lambda G-D'G'-DG''=2c,\qquad
Q''=-2c-6\Lambda G .
$$

The last equality follows by differentiating $Q=GD$ twice. This derives the scalar reduction directly, allowing all real $c$. Compare [Lucietti, equations (4)–(9)](https://arxiv.org/pdf/1808.02727#page=3), where the base parameter is written as a positive square.

The derivative of $Q^3G'''G''/G$ is

$$
\frac{Q^3}{G}(G''')^2+10\Lambda Q^2(G'')^2.
$$

The original smoothness assumptions give continuous one-sided derivatives through order three, so this nondecreasing function is zero at both ends. It vanishes identically. Since $G,Q,\Lambda$ are positive in the interior, $G''=0$. The [monotonicity proof](lean/Positive.lean.inc) together with `positive_affine` establishes the positive restriction of the registered statement without any extra equation as a hypothesis.

## 3. Exactly which profiles occur

On the normalized interval solve the two Dirichlet conditions for $Q$ and substitute into the formula for $P$. Write $G=m+ax$, with $m>|a|$. [PositiveProfiles.lean](lean/PositiveProfiles.lean) gives

$$
Q=(1-x^2)(c+3\Lambda m+\Lambda ax),\qquad
GP=cG^2+(c+2\Lambda m)(m^2-a^2).
$$

In particular $P(\pm1)=2m(c+\Lambda m\mp\Lambda a)$. These must be nonnegative by continuity. If $c+\Lambda m=0$ this forces $a=0$ and then $P\equiv0$, contradicting interior positivity. Thus $c+\Lambda m>0$ and $c+\Lambda m\ge\Lambda|a|$.

Since $P,Y$ satisfy the same linear equation, $k=G(PY'-YP')$ is constant. With $\omega=Y/P$ on the interior, [the conserved quantity](lean/PositiveTwist.lean) and [its evaluation at zero](lean/PositiveSpin.lean) give

$$
\omega'=\frac{k}{GP^2},\qquad
k^2=8m(m^2-a^2)(c+2\Lambda m)\big[(c+\Lambda m)^2-\Lambda^2 a^2\big].
$$

After a reflection of $x$ if needed and rescaling the warp by $1/m$, take $s=|a|/m$, $t=c/m$. These transformations and the change of angular basis preserve the geometric pair as detailed in [the isometry proof](POSITIVE_ISOMETRIES.md). The strict interior and endpoint inequalities in the theorem follow. [The necessity theorem](lean/PositiveNecessity.lean) records all the formulas and the matching Kerr parameters.

Conversely, take any pair in the boxed range and put $m=1$, $a=s$, $c=t$. The linear factor of $Q$ is at least $2\Lambda$. For $P$ use

$$
GP=(t+\Lambda-\Lambda s)(G^2+1-s^2)
  +\Lambda(1-s)\big[(1+s)^2-G^2\big].
$$

This is positive inside, and on the strict branch it is positive up to both ends. The two branches require different endpoint constructions.

* **Two nonzero spins.** When $t+\Lambda>\Lambda s$, choose $k>0$. Integrating $\omega'$ with $\omega(0)=0$ gives a smooth function through both axes. Use $Y=P\omega$, $Z=P\omega^2+Q/(GP)$. [The regular-axis construction](lean/PositiveReconstruction.lean) supplies the two independent generators and both derivative normalizations.
* **Single rotation.** Equality forces $s>0$ and $k=0$. Choose $Y=0$. At $x=1$ both $P$ and $Q$ vanish. Cancel the common factor on the interior and set $Z=(1+x)/(s(1-s))$ on the entire closed interval. [The single-spin proof](lean/PositiveSingle.lean) verifies both axes directly, including the positive noncollapsing entry at $x=1$.

In both cases [PositiveFlow.lean](lean/PositiveFlow.lean) checks the first-order equations with $u=s/G$ and $v=P'/P=2ts/P-u$ on the interior. Its energy is identically zero there. The flux $Q$ times the energy extends as zero at both ends, also when $v$ is singular. [The matrix reconstruction](lean/Interior.lean.inc) proves every registered vacuum equation. The [classification theorem](lean/PositiveClassification.lean) checks the resulting equivalence with the parameter range. The [independent spacetime check](check_spacetime_flow.py) reduces all 15 Einstein components to the same zero energy.

For two solutions with the same ordered $G,Q,P$, the twist squares agree. Thus $\omega_2=\sigma\omega_1+\tau$ with $\sigma=\pm1$ and constant $\tau$. The determinant fixes $Z$ where $P>0$, and continuity extends the resulting matrix identity to the ends. [Lean verifies this uniqueness statement](lean/PositiveUnique.lean) even when one circle collapses in the distinguished direction.

## 4. Identification with degenerate Kerr–de Sitter horizons

Write $\lambda=\Lambda/4$, so the five-dimensional Einstein constant in the [Kerr–Schild metric of Gibbons, Lü, Page and Pope, equations (2.2)–(2.7)](https://arxiv.org/pdf/hep-th/0404008#page=7) is $\Lambda$. Let $R$ be the squared horizon radius and $A,B$ the two squared rotation parameters. Put

$$
\begin{aligned}
D_0&=t+2\Lambda,\qquad N=2t+3\Lambda+\Lambda s^2,\qquad M=D_0/N,\\
R&=2(1-s^2)/D_0,\\
A&=2(1+s)^2[t+\Lambda(1+s)]/D_0^2,\\
B&=2(1-s)^2[t+\Lambda(1-s)]/D_0^2 .
\end{aligned}
$$

[PositiveKerr.lean](lean/PositiveKerr.lean) proves $R,M>0$, $A>0$, $0\le B\le A$, $1-\lambda R>0$, and the profile, curvature and radial polynomial identities below. The spins have equal magnitude exactly at $s=0$ and the second spin vanishes exactly at $t+\Lambda=\Lambda s$. The mass parameter and radial polynomial are

$$
\begin{aligned}
\mu&=2M_{\rm BH}=(1-\lambda R)(R+A)(R+B)/R>0,\\
(1-\lambda y)(y+A)(y+B)-\mu y&=-\lambda(y-R)^2(y-Y_0),\qquad
Y_0=\frac{AB}{\lambda R^2}.
\end{aligned}
$$

The base constant in Kerr normalization is $c_{\rm K}=Mt=4R\lambda(Y_0-R)/[(R+A)(R+B)]$. This distinguishes the three possible degeneracies.

| Parameter | Roots in $y=r^2$ | Horizon limit |
|---|---|---|
| $t>0$ | $R<Y_0$ | Inner and outer black-hole horizons coincide |
| $t=0$ | $R=Y_0$ | Triple root, flat two-dimensional base |
| $t<0$ | $Y_0<R$ | Outer and cosmological horizons coincide, rotating Nariai |

When $B=0$ the zero $Y_0=0$ comes from clearing a denominator in the radial equation. It is not an extra regular horizon. In all three rows $R>0$ is a genuine multiple root.

### Direct metric comparison

In the two Kerr angles let $z=\sin^2\theta$, $x=1-2z$, $a_1^2=A$, $a_2^2=B$, $\Xi_i=1+\lambda a_i^2$, and $U=R+A(1-z)+Bz$. Put $\Delta=1-\lambda R+\lambda U$. The angular block at the horizon is

$$
H_{\rm K}=
\operatorname{diag}\left(\frac{(R+A)z}{\Xi_1},\frac{(R+B)(1-z)}{\Xi_2}\right)
+\frac{\mu}{U}ww^T,\qquad
w=\left(\frac{a_1z}{\Xi_1},\frac{a_2(1-z)}{\Xi_2}\right)^T .
$$

The polar metric coefficient is $U/\Delta$. The density in $z$ is $(R+A)(R+B)/(2\sqrt R\,\Xi_1\Xi_2)$, so $x$ is a volume coordinate up to constant scale. Hold the co-rotating angles fixed with angular velocities $\Omega_i=a_i(1-\lambda R)/(R+a_i^2)$. Scale the ambient radius as $\sqrt R+\epsilon r$ and the Kerr time as $v/\epsilon$. The limiting metric is

$$
G_{\rm K}(2\,dv\,dr-c_{\rm K}r^2dv^2)+
\frac{U}{\Delta}d\theta^2+
(d\varphi+e\,r\,dv)^T H_{\rm K}(d\varphi+e\,r\,dv),\qquad
e_i=\frac{2\sqrt R\,a_i\Xi_i}{(R+a_i^2)^2}.
$$

Here $e_i$ denotes a component of the angular vector. [The direct Taylor calculation](check_positive_kerr.py) verifies the generator norm and its first derivative vanish, the mixed radial coefficient equals $G_{\rm K}$, the angular derivative equals $H_{\rm K}e$, and the quadratic time coefficient is $e^TH_{\rm K}e-c_{\rm K}G_{\rm K}$. It checks the two primitive periods, the twist square, and the inverse map back to $R,A,B$. This calculation holds at a triple root and divides by neither spin nor their difference.

The reduced functions are

$$
G_{\rm K}=\frac{R U}{(R+A)(R+B)}=M(1+sx),\qquad
Q_{\rm K}=\frac{4G_{\rm K}\Delta(1-x^2)}{U}
=M(1-x^2)(t+3\Lambda+\Lambda sx).
$$

Thus Kerr gives the same $G,Q$ after a constant warp rescaling. Choosing a real angular basis with first generator $e$ and determinant condition $D=|dx|^2$ puts the metric in the form of Section 1. The forced formula for $P$ and uniqueness up to a shear and reflection identify the angular matrices. The one-form agrees because its angular part is the first Gram column divided by $G$ and its radial part is $-d\log G$. The near-horizon metrics agree by Gaussian null reconstruction. The primitive collapsing circles match under this change of basis and generate the lattice on the sphere. Consequently this local identification extends to the cover.

## 5. Isometry classes and quotients

The [separate isometry proof](POSITIVE_ISOMETRIES.md) gives the details. For $s>0$ the intrinsic scalar
$\Lambda+|h|^2=(\Lambda s^2+2t+3\Lambda)/(1+sx)^2$ forces a local isometry to act affinely on $x$. Positivity between the two simple zeros of $|dx|^2$ then fixes both endpoints and the parameters. For $s=0$ a constant norm fixes $t$ and the lifted pair determines an auxiliary round metric and a contact form. The same classification applies to local spacetime isometries by the curvature argument there.

For a lens space take the ordered primitive axis angles in that note and quotient by $(z_1,z_2)\mapsto(\zeta z_1,\zeta^q z_2)$ with $\zeta=e^{2\pi i/p}$ and $q$ a unit modulo $p$. The order $p$ is fixed by the fundamental group. For $p>1$ only the following additional equivalences occur.

| Case | Equivalent weights modulo $p$ |
|---|---|
| $s>0$, $t+\Lambda>\Lambda s$ | $q$ |
| $s>0$, $t+\Lambda=\Lambda s$ | $q,-q$ |
| $s=0$ | $q,q^{-1}$ |

These labels classify quotients of the fields with the specified angular convention. The diffeomorphism type of the underlying lens space alone can identify more labels.

## Reproduction and evidence

Follow the [pinned environment instructions](lean/README.md#reproduce-the-audit). From PC-3461 run

~~~sh
python3 -B lean/verify_positive.py
python3 -B check_positive_reduction.py
python3 -B check_positive_kerr.py
python3 -B check_positive_isometries.py
python3 -B check_geometry.py
python3 -B check_spacetime_flow.py
~~~

The [Lean transcript](lean/results/positive.txt) records the module digests, theorem statements, axiom audits and independent export checks. The [symbolic transcript](lean/results/positive-symbolic.txt) records the exact tensor calculations. The symbolic scripts use SymPy 1.14.0 and run without the gated input. The [Lean runner](lean/verify_positive.py) requires the authorized challenge because it imports the original definitions. The argument makes no claim of an official benchmark verdict or peer review.
