# Positive cosmological constant · Isometry classes and quotients

Fix $\Lambda>0$. Here a section includes its one-form $h$. A near-horizon spacetime has the usual Gaussian null construction over the section. The identifications classified here act on the compact section, with no extra identifications in the two base coordinates. We allow isometries which change the angular generators, reverse orientations or move the horizon.

The [joint quotient verification](LENS_SPACES.md) extends the formal checks to primitive periods, freeness, angular maps, unitary conjugacy and the curvature argument. See [the replay transcript](lean/results/lens.txt).

## Parameter list

Normalize $x\in[-1,1]$ by the orbit volume, divide the warp by its mean and order the ends so that $G$ is nondecreasing. In the notation of [the affine reconstruction](GEOMETRY.md#axes-signs-and-periods), set

$$
s=|a|/m,\qquad t=c/m,\qquad
0\le s<1,\qquad t\ge \Lambda(s-1),\qquad (s,t)\ne(0,-\Lambda).
$$

The continuous parameters $(s,t)$ classify the local geometries and the geometries on the spherical cover. For a section of fundamental group order $p>1$, append a unit $q$ modulo $p$, using the **ordered collapsing circles** specified below. The complete identifications at fixed $(s,t,p)$ are

| Case | Allowed $q'$ |
|---|---|
| $s>0$ and $t>\Lambda(s-1)$ | $q$ |
| $s>0$ and $t=\Lambda(s-1)$, single rotation | $q$ or $-q$ |
| $s=0$, homogeneous | $q$ or $q^{-1}$ |

For $p=1$ there is no label. The table classifies the actual fields up to isometry. Their underlying manifolds can have further diffeomorphisms. In particular, the partner $q^{-1}$ in the nonconstant cases would normally come with a reversal of the ordered *profile*. Our normalization has already chosen its direction.

## Normalization and smooth filling

For clarity the normalized functions are

$$
\begin{aligned}
G&=1+sx,\quad A=|dx|_\gamma^2=(1-x^2)(t+3\Lambda+\Lambda s x)/G,\\
P&=tG+(t+2\Lambda)(1-s^2)/G,\\
K&=8(1-s^2)(t+2\Lambda)\big[(t+\Lambda)^2-\Lambda^2s^2\big],\\
\omega(0)&=0,\qquad \omega'=\sqrt K/(GP^2)\quad(-1<x<1).
\end{aligned}
$$

Write $e_1,e_2$ for the angular coordinate vectors and $\eta=d\phi^1+\omega\,d\phi^2$. The fields are

$$
\gamma=A^{-1}dx^2+P\eta^2+(A/P)(d\phi^2)^2,\qquad
h=-d\log G+(P/G)\eta .
$$

[Conservation of the angular twist](lean/PositiveTwist.lean) and [its square at the center](lean/PositiveSpin.lean) determine the displayed $K$. To see precisely what is fixed by this information, write the Gram entries as $P,Y,Z$. Two reconstructions with the same $G,A,P,K$ have shear ratios $Y/P$ whose derivatives agree up to one constant sign $\sigma$, since the two conserved twists have the same square. Their ratios differ, after this sign, by a single constant $\tau$. Equality of $PZ-Y^2$ gives the corresponding formula for the last entry. The [Gram uniqueness theorem](lean/PositiveUnique.lean) proves on the **closed** interval

$$
\widetilde Y=\sigma Y+\tau P,\qquad
\widetilde Z=Z+2\sigma\tau Y+\tau^2 P,
\qquad\sigma^2=1 .
$$

Only the interior calculation divides by $P$. These are precisely the changes induced by $e_2\mapsto\tau e_1+\sigma e_2$.

The rescaling of $G$ is a gauge choice. Multiplying $G$ by a positive constant $b$ multiplies $Q=GA$ and $c$ by $b$ and changes the adapted angular vectors to $b e_1,b^{-1} e_2$. Consequently $P$ scales by $b^2$, $\omega$ by $b^{-2}$ and $K$ by $b^6$, with $\gamma,h$ unchanged. The shear fixing $\omega(0)=0$ and the sign fixing $\omega'\ge0$ choose a real basis. Its vectors need not individually generate closed circles.

For completeness, no torus orbit types are lost in this construction. The section is orientable, since every fixed-point-free deck transformation of $S^3$ is homotopic to the antipodal map via the normalized straight line joining its value at $z$ to $-z$. It therefore preserves orientation. Isotropy fixes orbit tangents pointwise and acts faithfully on the orthogonal normal space, since a Riemannian isometry with a fixed point and identity differential is the identity. The connected torus preserves orientation. Hence a two-dimensional orbit has trivial stabilizer, a one-dimensional orbit has the ordinary rotation circle as stabilizer, and there are no fixed points since $SO(3)$ has no rank-two torus. The orbit space is a compact interval or circle. A circle would give a torus bundle with infinite fundamental group. The principal part is the product over the open interval. A unit geodesic initially orthogonal to an orbit remains orthogonal by conservation of its inner products with the Killing fields. Normal disks at the exceptional ends fill this product by collapsing primitive circles. Angular translations in choosing the section introduce no further gluing invariant, since they extend over each equivariant disk filling.

In the strict parameter inequality one has $K>0$ and $P>0$ up to both ends. At equality $s>0$, $K=0$, $\omega=0$, and only $P(1)$ vanishes, simply. Indeed $GP=tG^2+(t+2\Lambda)(1-s^2)$ is monotone or constant, with $P(\pm1)=2(t+\Lambda\mp\Lambda s)$. Also $A$ has simple endpoint zeros since $t+3\Lambda-\Lambda s\ge2\Lambda$. For $I=\pm1$ take the following signs for the period-$2\pi$ generators

$$
v_I=
\begin{cases}
\displaystyle\frac{2\sqrt{P(I)}}{|A'(I)|}(-\omega(I)e_1+e_2),&P(I)>0,\\[5pt]
\displaystyle\frac{2}{\sqrt{A'(I)P'(I)}}e_1,&P(I)=0 .
\end{cases}
$$

The second expression is used only at the single-rotation right end, where $A/P$ extends smoothly and positively. At either end proper distance $\rho$ satisfies $x-I=A'(I)\rho^2/4+O(\rho^4)$ smoothly in $\rho^2$. This follows by integrating $|dx|/\sqrt A$ in $\sqrt{|x-I|}$, an odd change of the latter coordinate with nonzero derivative. The displayed normalization makes the squared length of $v_I$ equal to $\rho^2+O(\rho^4)$. Pairings with any other angular generator and $h(v_I)$ are $O(\rho^2)$, with coefficients smooth in $\rho^2$. The radial one-form is $\rho$ times a smooth function of $\rho^2$ times $d\rho$. Thus the fields are smooth by using Cartesian disk coordinates. The same holds for the spacetime since $P\eta=\gamma(e_1,\cdot)$. The two generators are independent by strict increase of $\omega$ for $K>0$, and by their distinct coordinate directions for $K=0$.

Use angles $\theta_-,\theta_+$ for $v_-,v_+$, each of period $2\pi$ on the cover. The filling is the unit sphere in $\mathbb C^2$ via

$$
z_1=\sqrt{(1+x)/2}\,e^{i\theta_-},\qquad
z_2=\sqrt{(1-x)/2}\,e^{i\theta_+}.
$$

The moduli of the vanishing coordinates are positive smooth multiples of the respective disk radii. Every other allowed lattice contains the lattice generated by $2\pi v_-,2\pi v_+$ with finite index. Its quotient group is a finite subgroup of the phase torus, and primitivity of each collapsing circle says that projection of this subgroup to either phase circle is injective. It is therefore cyclic, generated by $(\zeta,\zeta^q)$, where $\zeta=e^{2\pi i/p}$ and $\gcd(q,p)=1$. Conversely these actions are free even at the axes. The quotient has the stated fundamental group and the residual torus acts effectively.

## The two local invariants

For any affine profile, substitution gives

$$
\Lambda+|h|_\gamma^2=\Lambda+\frac{A s^2+P}{G^2}
 =\frac{\Lambda s^2+2t+3\Lambda}{(1+sx)^2}.
$$

The numerator is at least $\Lambda(1+s)^2>0$. Thus the intrinsic scalar $(\Lambda+|h|^2)^{-1/2}$ recovers $G$ up to a positive constant. If $s=0$, it is constant and $|h|^2=2(t+\Lambda)$ recovers $t$. It cannot be constant on an open patch for $s>0$.

For two nonconstant profiles, any local isometry of pairs on interior patches has to satisfy $x_2=u x_1+v$ with $u>0$, by comparing the scalar. Taking squared norms of differentials gives $A_2(u x+v)=u^2A_1(x)$. Both functions are rational and regular on the overlap of their closed intervals. The equality is a polynomial identity after clearing denominators, so holds throughout that overlap. The intervals $[-1,1]$ and $\{x:-1\le u x+v\le1\}$ must coincide. Otherwise at one boundary of their overlap one function is zero while the other is strictly positive. Thus $u=1,v=0$. Comparing the scalar again fixes $s$, and $A(0)=t+3\Lambda$ fixes $t$. Open sets meeting an axis also contain interior patches. Conversely the same continuous parameters give identical local models on the cover.

## Global identifications

An isometry of pairs lifts to their simply connected spherical covers and conjugates the deck groups. The converse follows by descent. In particular the orders $p$ must coincide.

**Nonconstant warp.** The lifted isometry preserves $x$ by the preceding calculation. It acts on each orbit by an affine map between flat tori. Indeed its angular lift preserves the flat connection in linear coordinates. Orthogonality of the orbit normal forces this angular map to be independent of $x$. The vector $e_1=G(h+d\log G)^\sharp$ is fixed in the adapted bases. At $x=0$ the second vector is orthogonal to $e_1$ and has prescribed length $\sqrt{A(0)/P(0)}$, so it maps to $\pm e_2$. For $K>0$ the nonzero mixed term at $x\ne0$ forces the plus sign. Thus the action on the ordered generators is the identity and $q$ is fixed. For $K=0$ both signs occur. The sign change negates only $v_-$, taking the cyclic subgroup to the one labeled by $-q$. These maps extend over the disks and give all cases in the first two rows.

**Homogeneous warp.** An isometry here might mix the two circle coordinates with other directions. One can test all such isometries directly. Put $d_0=t+3\Lambda$, let $\gamma_0$ be the unit round metric on the displayed sphere, and put

$$
\alpha=\tfrac12(1+x)d\theta_- -\tfrac12(1-x)d\theta_+ .
$$

Substitution of $P=2(t+\Lambda)$ and $\omega=x\sqrt{2(t+2\Lambda)}/P$ using the two period generators gives

$$
\gamma=\frac4{d_0}(\gamma_0-\alpha^2)+
 \frac{8(t+2\Lambda)}{d_0^2}\alpha^2,\qquad
h=\frac{4\sqrt{(t+\Lambda)(t+2\Lambda)}}{d_0}\alpha .
$$

The coefficient of $\alpha$ is nonzero, so preserving the pair is equivalent to preserving $\gamma_0,\alpha$. A round isometry is orthogonal since spherical distances determine Euclidean inner products. The one-form is $\alpha_z(w)=\langle Jz,w\rangle$ with $J(z_1,z_2)=(iz_1,-iz_2)$, so this orthogonal map commutes with $J$. The full lifted pair-isometry group is exactly $U(2)$ in coordinates $(z_1,\overline{z_2})$. The deck generator has eigenvalues $(\zeta,\zeta^{-q})$ in these coordinates. Conjugacy of cyclic subgroups requires the unordered eigenvalue pair to agree with $(\zeta^j,\zeta^{-jq'})$ for a unit $j$ modulo $p$. Matching in order gives $q'=q$ and matching in reverse gives $q q'=1$ modulo $p$. Both possibilities are realized by the identity or a unitary swap, including repeated eigenvalues. This proves the last row without assuming the chosen torus is preserved.

## Unmarked five-dimensional local isometries

Write $V$ for the three-dimensional tangent space of a constant-$(v,r)$ leaf and $B=V^\perp$. The [pointwise boost argument](NON_KERR.md#3-why-moving-the-horizon-cannot-evade-the-test) uses only the constant-curvature base, the constant angular rotation vector and $dh\ne0$ at the point under consideration. Its curvature calculation and [null-rotation lemma](lean/NonKerr.lean) apply for all real $c$, including zero. In detail, the lifted base boosts fix the leaf pointwise. The antisymmetric curvature block $T=dh/4$ excludes both nonzero boost weights in the curvature stabilizer. Hence a pure infinitesimal boost preserving curvature has kernel precisely $V$. Pulling back a target boost proves that a spacetime isometry preserves $V$ wherever $dh\ne0$.

For $K>0$ we have $|\star(h\wedge dh)|=\sqrt K/G^3>0$. For $K=0$ in this nonstatic list,

$$
dh=(P/G)'dx\wedge d\phi^1,\qquad
(P/G)'=-2s(t+2\Lambda)(1-s^2)/G^3\ne0
$$

on the entire interior. This also establishes nonstaticity by the Frobenius equation of the horizon generator. The splitting is therefore preserved on a dense open set, and everywhere by continuity.

Locally the isometry induces a map on the two-dimensional base. Equality of the horizontal metrics $G(2\,dv\,dr-t r^2dv^2)$ on corresponding leaves identifies their warps up to a positive constant on each leaf. In particular $d_{\rm leaf}\log G$ is preserved. The vertical projection of the bracket of horizontal lifts, divided by oriented horizontal area, is intrinsic up to sign. This quotient is tensorial because derivatives of coefficients in the bracket multiply horizontal vectors. For the lifts $\partial_v-r e_1,\partial_r$ the bracket is $e_1$ and their oriented area is $G$, giving $e_1/G$. Hence the angular part of $h$ is preserved up to one common sign on a connected patch. Simultaneously negating both angular coordinates on the target corrects that sign, fixes the radial part, preserves the metric and descends through every allowed cyclic subgroup. A local spacetime isometry thus gives a local isometry of pairs.

For an injective isometry of neighborhoods containing a whole compact section leaf, its image lies in a single target leaf by the splitting. The image is open in that leaf by local invertibility and closed by compactness, hence equals the whole connected leaf. The restriction is therefore a diffeomorphism of leaves and the global quotient rules apply. A covering projection between leaves only establishes local isometry. Conversely an isometry of pairs extends in Gaussian null coordinates by leaving the base coordinates fixed, since the remaining Gaussian null coefficient is determined by $\gamma,h,\Lambda$. This establishes the same classification for the near-horizon spacetimes in the stated sense.
