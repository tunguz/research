# Direct second-moment certificates on a band of independent tilts

Let the repeated rays be perpendicular unit vectors $u,v$, with $w$ their common perpendicular. In each of the four companion qubit bases, let $z$ be the axial component of either outcome's Bloch vector in its coordinate plane $(v,w)$ or $(u,w)$. Its mate has component $-z$. For each of the two planes let $t=100\tan(\alpha/4)$, where $\alpha$ is the acute angle between the **projected** Bloch axes of the two settings, treating their projections as unoriented lines. Center these projected angles at $-\alpha/2,+\alpha/2$ by common diagonal rephasing and ordering the settings. The two centering phases are independent. All certified latitude bounds keep the projections nonzero.

Each certificate prescribes a closed rectangle in the two $t$ coordinates and a ratio interval $[(n-1)/n,n/(n-1)]$. In each of the four bases the axial component may independently have either sign and must satisfy
$$
 |z|\le \frac{n^2-(n-1)^2}{n^2+(n-1)^2}.
$$
Across that region no shared state and no finite fifth Alice POVM admit a finite collection of Bob POVMs excluding all words. In particular this excludes $5\times8$. The two angle coordinates may be interchanged. Their physical domain is $[0,100(\sqrt2-1)]^2$.

**Every orientation of the projected axes is excluded when all four axial magnitudes are at most $19/181$.** Greater tilts are admitted on the indicated subregions. Each cell below is a closed unit cell of the enclosing $[0,42]^2$ angle-parameter square, intersected with its physical domain. Counts include transposed rectangles. The band covers all marginal eigenbases simultaneously.

| Independent bound on each axial magnitude | Closed angular cells certified |
|---|---:|
| $5/13$ | 25 |
| $7/25$ | 400 |
| $13/85$ | 1,511 |
| $15/113$ | 1,667 |
| $19/181$ | 1,764 |

The 13 certificates use the same second moment for all words. The wider intervals come from imposing separability of the portion assigned to the fifth slot via partial-transpose inequalities.

## The common moment

Refine the fifth measurement into $\omega_b x_bx_b^*$ with unit $x_b$ and $\sum_b\omega_b x_bx_b^*=I$. If all words are excludable, for each word on the first four settings and each $x_b$, the common trace-one Alice marginal $G$ splits into positive terms on the five selected perpendicular planes. This necessity includes mixed states and arbitrary finite Bob POVMs. Define
$$
 T=\sum_b\omega_b P_{\bar x_b}\otimes P_{\bar x_b}\otimes G = EVE^*,\qquad
 \operatorname{tr}_1 T=I\otimes G.
$$
The map $E$ embeds the unnormalized symmetric pair coordinates of the two conjugate ray copies, with six coordinates in total, times the three output coordinates. A word decomposition thus expresses this *same* $V\succeq0$ as a sum of positive operators. The first four slots lie in $\mathbb C^6\otimes r^\perp$ for the selected rays $r$. The fifth term lies in the kernel of the contraction $CE$, where $C|a,b,j\rangle=\mathbf1_{a=j}|b\rangle$. [Derivation and coefficient conventions](../../round23/pauli/PROOF.md)

Each certificate stores Gaussian-integer forms $H_W$ for several four-setting words and a real moment matrix $M$. At a basis through anchor $e_k$, mode 0 selects the anchor twice. Mode 1 selects the positive projected direction in both centered settings. Mode 2 selects the positive projected direction at the negative angle and the negative projected direction at the positive angle. Words for different forms can use different Bob settings.

## Positivity on continuous old-slot supports

A companion ray is proportional to $e_{1-k}+s r e^{i\sigma\alpha/2}w$ for outcome sign $s=\pm1$, setting $\sigma=\pm1$ and positive amplitude ratio $r$. Its perpendicular plane has basis columns
$$
 e_k,\qquad r(1-i\sigma t/100)e_{1-k}-s(1+i\sigma t/100)w.
$$
The other outcome replaces $(s,r)$ by $(-s,1/r)$, and $|z|=|1-r^2|/(1+r^2)$. After tensoring these columns with $I_6$, the resulting $Q(t,r)$ is affine in each of the two variables individually. Label its four corner values $Q_{ij}$. Each of the nine Bernstein coefficients of $Q(t,r)^*H_WQ(t,r)$ is, up to a positive scalar,
$$
       \sum_{i+k=p,\ j+l=q}Q_{ij}^*H_WQ_{kl},\qquad 0\le p,q\le2.
$$
Positive definiteness of these nine integer matrices proves the old-slot support inequality throughout the closed rectangle. The checker uses the same positive scaling for every corner and clips the angular domain at the rational upper bound $41.422>100(\sqrt 2-1)$. It checks the two actual complex outcome supports individually, and checks the fifth kernel and all fixed anchor restrictions directly. Different old slots may realize any four ratios in the stated interval. The SDP discovery optimized $H_W$ and $M$ against the rectangular tilt and angular constraints simultaneously. [Bernstein derivation and basic integer tests](../../round23/arcs/latitude/PROOF.md)

## Using separability of the fifth slot

Some certificates include a separate positive matrix $J_W$ for each word. Let $\Gamma$ denote transpose on the three-dimensional output factor of the coefficient space $\mathbb C^6\otimes\mathbb C^3$. The fifth-slot component has the form
$$
 V_{W,5}=\sum_b\omega_b c_bc_b^*\otimes F_{W,b},\qquad
   (c_b)_{ij}=\overline{(x_b)_i(x_b)_j},\quad F_{W,b}\succeq0,\quad F_{W,b}x_b=0 .
$$
Consequently $V_{W,5}^\Gamma\succeq0$: each summand now has second factor $F_{W,b}^{\mathsf T}\succeq0$. If $N$ spans $\ker CE$, the two inequalities
$$
 J_W\succeq0,\qquad N^*(H_W-J_W^\Gamma)N\succeq0
$$
suffice. Indeed the fifth pairing equals the sum of $\operatorname{tr}(J_W V_{W,5}^\Gamma)$ and $\operatorname{tr}((H_W-J_W^\Gamma)V_{W,5})$, both nonnegative. The PPT property follows from the displayed decomposition for an arbitrary shared state. The verifier forms the partial transpose entrywise and checks the two matrices by integer principal minors. Certificates omitting $J_W$ use the original kernel test.

A further correction uses partial transpose on one of the conjugate copies. In the physical three-qutrit space, $EV_{W,5}E^*$ is separable across all three factors. For another positive coefficient matrix $K_W$ the expectation of
$$
  D_W = E^*\big((E K_W E^*)^{\Gamma_1}\big)E
$$
on $V_{W,5}$ is nonnegative: move the transpose to $EV_{W,5}E^*$ and pair two positive matrices. Such files check $N^*(H_W-J_W^\Gamma-D_W)N\succ0$. The verifier constructs $D_W$ by permutations of the ordinary qutrit indices before and after the first-factor transpose.

## Arbitrary marginals

The centered family is stable under coordinate sign flips and complex conjugation after relabelling old settings and outcomes. A sign flip can invert a ratio, and conjugation can exchange the two ratios in a plane. All possible ratios are included in both slots. Apply each transformation to the entire putative strategy. Every transformed $V$ then satisfies the same word inequalities, so the group-average $\bar V$ does as well.

For the group projection $\mathcal A$ the verifier checks
$$
  \mathcal A\!\left(E^*(I\otimes M)E-\sum_WH_W\right)\succ0,
  \qquad \sum_i M_{3i+j,3i+j}<0\quad(j=0,1,2).
$$
Pairing the residual with $\bar V$ bounds the sum of the nonnegative word pairings by $\operatorname{tr}(M(I\otimes\bar G))$. The three strict inequalities make this negative. The averaged marginal $\bar G$ is diagonal because the symmetries act on the full hypothetical strategy. Its original marginal can be any positive semidefinite matrix, with arbitrary eigenbasis. The argument also includes every finite fifth POVM.

## A geometry-independent restriction before averaging

A unit ray $e$ satisfies $e^*Ge\le q=(\sqrt{17}-3)/2$ if every prescribed basis offers a ray with squared $e$ overlap at least $1/2$. Indeed $H=I-2ee^*$ has positive compression on the four selected perpendiculars, and the [Round 23 cubic bound](../../round23/planar/PROOF.md) depends only on this property and the spectrum of $H$. Apply its block calculation in $e^\perp\oplus e$. For a finite fifth POVM the fifth-outcome inequalities are summed with weights $\omega_b$ and the same identity $\sum_b\omega_b P_{x_b}=I$.

Every realization meets this overlap hypothesis when, for each repeated ray $a=u,v$, either $|a^*e|^2\ge1/2$ or $a^*e=0$. In the first case select the anchor. In the second, the two complementary outcomes in $a^\perp$ have overlaps summing to one. In particular $g_i\le q$ for all three coordinates. Each balanced superposition $e=(e_i+e^{i\phi}e_j)/\sqrt2$ meets the same hypothesis. Maximizing over phase gives the following constraint on all three coherences, before any group averaging:
$$
 |G_{ij}|+\frac{g_i+g_j}{2}\le q.
$$
The cap is valid for all companion orientations. Files marked with the marginal cap use the weaker rational $9/16>q$. The trace-one positive diagonal vectors with every entry at most $9/16$ form the convex hull of the six permutations of $(9/16,7/16,0)$. Strict negativity at those six vertices suffices for the residual step.

Run `python3 -B verify.py` from this directory. The replay checks every witness, then covers the physical chart by closed unit cells and reports the number covered at each tilt threshold. It uses the standard library and the Round 23 integer support routines. [Verifier](verify.py) · [Certificates](certificates/)
