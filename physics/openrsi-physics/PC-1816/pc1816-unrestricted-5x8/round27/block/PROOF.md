# The common perpendicular cannot be a marginal eigenvector

Let the first two Alice qutrit bases contain $u$, and the next two contain $v$, with $u\perp v$. Let $w$ span their common perpendicular. **If $Gw$ is proportional to $w$, a perfect quantum strategy also admits a perfect classical strategy.** All four companion bases may have arbitrary complex orientations. The fifth Alice measurement and each member of any finite collection of Bob measurements may be arbitrary finite POVMs. In particular, this excludes $5\times8$ throughout the stated marginal family.

A perfect strategy with no perfect classical strategy would require every Alice word to be excludable. For each such word, group the positive conditional Bob operators according to an Alice outcome they annihilate. The result is a decomposition of Alice's marginal $G$ on the selected perpendiculars. The argument also applies after refining the fifth POVM into positive multiples of rank-one projectors. A surviving refined word gives a surviving coarse word. Rank-deficient $G$ already fails the necessary decompositions. [Conditional operators and rank argument](../../round16/planes/PROOF.md) · [Finite-POVM refinement](../../round26/eight/PROOF.md)

For the proof, divide by the positive $w$ population, relabel the anchors so $x\ge y$, and choose their phases. The entire remaining marginal family is
$$
 G=\begin{pmatrix}x&c&0\\c&y&0\\0&0&1\end{pmatrix},
 \qquad c=e\sqrt{xy},\quad x\ge y>0,\quad 0\le e<1 .
$$
Thus even the eigenvectors *inside* the anchor plane are free. The larger-anchor bound excludes $x\ge5/6$ since $G_{uw}=0$. The common-perpendicular trace test excludes $x+y\le3/4$ for this whole family. At $e=1$ the displayed matrix is singular. [Larger-anchor bound](../../round26/eight/PROOF.md) · [Two population tails](../large_coherence/PROOF.md)

## Testing the same fifth measurement in both planes

For a fifth ray $f$, set $(U,V,W)=(|f_u|^2,|f_v|^2,|f_w|^2)$, and put $p=(Gf)_u$, $q=(Gf)_v$, $a=y(1-e^2)$, $b=x(1-e^2)$. The planar word tests require
$$
 |p|^2(W+aV)\le L_u^2 a^2 V^2,\qquad
 |q|^2(W+bU)\le L_v^2 b^2 U^2 .
$$
For example, the set of complex couplings that violate the first planar condition is a disk with center of magnitude $|p|\sqrt W/(aV)$ and radius $|p|\sqrt{W+aV}/(aV)$. Every coupling in its interior must lie in one of the two open strips for the companion pairs in $(u,w)$. The origin belongs to its closure. For slopes $0<r\le s\le1$, either of the following supplies an upper bound $L_u$ on that radius:
$$
 \frac{r+1/r+s+1/s}{4},\qquad \frac1{2r}+\frac r4 .
$$
The latter bound is sharp over the orientations and the larger slope. In particular, for two equatorial pairs it gives $3/4$. The analogous bounds apply in $(v,w)$. Coordinate outcomes are covered separately, including $f=w$ at $x=y=1/2$. If $p$ or $q$ vanishes, the corresponding undivided inequality still holds and the other disk remains available. [Disk derivation and coordinate outcomes](../disks/PROOF.md) · [Sharp strip radius](../strip_radius/PROOF.md)

For $S=xU+yV$, give each fifth outcome mass proportional to its POVM weight times $S$. Three exact means follow from the same POVM's completeness:
$$
 \mathbb E\frac{xU}{S}=\frac{x}{x+y},\qquad
 \mathbb E\frac{\sqrt{xy}\Re(\bar f_u f_v)}{S}=0,\qquad
 \mathbb E\frac{W}{(1-e^2)S}=\frac1{(1-e^2)(x+y)} .
$$
The middle equality is essential when $c\ne0$. In these coordinates the two disks supply two upper bounds on the last variable. A rational pair of split points yields an affine upper bound whose expectation can be evaluated from the first two means. A strict contradiction with the third mean excludes the whole cell. A second test uses a weighted sum of the disks and Cauchy–Schwarz. Each application first proves the required denominator signs. The verifier chooses candidate split points by integer bisection and tests their inequalities as exact rational numbers. [Affine bounds and replay formulas](../disks/PROOF.md)

## The simultaneous cover

The other tests sum determinant inequalities over the refined fifth outcomes. In the $(u,w)$ plane the form with entries $H_{uu}=-1,H_{ww}=B,H_{uw}=\zeta$ must satisfy
$$
 (x-B)(x^2-B)+c^2(x+|\zeta|^2)\le xy(B+|\zeta|^2)
$$
whenever $B<x$ and the old slots admit the chosen word. At $B=0$ this makes $(x^2/y+e^2x)/(1-e^2)$ a lower bound on the squared modulus of an admissible coupling in any viable strategy. The angular and tilt tests use a radius strictly below that value. There is also a phase-independent choice $B=rs$, $|\zeta|=(s-r)/2$. Full three-dimensional forms with diagonal $(A,B,-1)$ and a coupling of magnitude $z$ in the first plane are tested on both planes. Compared with the diagonal marginal their summed determinant test gains
$$
 c^2\big(A^2x+B^2y+AB(x+y-1)+z^2\big).
$$
All constructions permit a different word for each test. [Old-slot support checks and slope bins](../diagonal/PROOF.md) · [Coherent trace identities](../large_coherence/PROOF.md)

The archive has **1,785 closed population and coherence cells** on $0\le y\le x\le 5/6$, $0\le e\le1$. Each row specifies a rational box and its slope resolution. Each plane's two slopes are sorted independently. Within a group of smaller slopes and a bin of larger slopes, the first surviving smaller bin gives the largest possible strip-radius bound. Both formulas for the radius decrease with their slope arguments on this chart. A bin starting at zero may use an unbounded radius, which disables the disk test for that pair. Each retained pair of bounds from opposite planes must then pass a trace or disk exclusion. The constructions hold for every relative azimuth in the box.

The verifier sweeps all coherence endpoints and reconstructs the entire ordered population triangle in every intervening slab. The volume check gives $25/72$, the volume of the triangular prism. The finest population side is $1/1536$. The test at an upper endpoint of one is supported by the trace or singular-state arguments. No division by $1-e^2$ at that endpoint is needed. [Population and coherence cells](cells.json) · [Exact verifier](verify.py)

## Consequences for surviving states and symmetric configurations

In the physical trace-one normalization there exists $\delta>0$, uniform over the four bases and all finite fifth POVMs, such that every viable marginal in this profile must satisfy
$$
 \|(I-P_w)Gw\| = \sqrt{|G_{uw}|^2+|G_{vw}|^2}\ \ge\ \delta .
$$
This round establishes existence of the gap. Its numerical size is open. Indeed the displayed norm equals the operator distance to the normalized positive marginals preserving $w$: deleting the two off-block entries and their conjugates attains it, and applying any candidate difference to $w$ gives the lower bound. For compactness, express the identity as a nonnegative combination of at most nine projectors from a viable refined fifth measurement. Dependencies among more than nine Hermitian projectors allow weights to be eliminated until this holds. Deleting and reweighting fifth outcomes preserves the necessary decompositions for every retained ray. If the distance approached zero, pass to a common finite outcome count and take convergent subsequences of bases, rays, weights, trace-one marginals and word summands. Positivity, supports and completeness persist. Dropping any zero-weight rays gives the decompositions at an excluded limiting marginal. [Finite-outcome compactness argument](../../round26/eight/PROOF.md)

There is an all-state application when the support rays of all five rank-one measurements are preserved by $D=I-2P_w$, up to setting and outcome permutations. For each word, conjugate the decomposition for the relabelled word by $D$. It returns to the original supports with marginal $DGD^*$. Averaging this decomposition with the original one gives a decomposition for the same word with marginal $(G+DGD^*)/2$. This holds for every word under the same fifth support and makes $w$ an eigenvector. The theorem excludes such a family for **every** shared state. The same argument applies if an arbitrary finite POVM admits a rank-one refinement with this symmetry.

For example, take a reflected tilt of slope $1/2$ through $u$ and two equatorial bases through $v$ at relative azimuth $90^\circ$. The fifth basis may be the three rays $3u+4v$, $4u-3v+5w$, $4u-3v-5w$, each normalized. Reflection exchanges the tilted settings and permutes the outcomes of the other three. The verifier checks the orthogonal triples and all five matches in Gaussian integers. [Exact example](symmetry.py)
