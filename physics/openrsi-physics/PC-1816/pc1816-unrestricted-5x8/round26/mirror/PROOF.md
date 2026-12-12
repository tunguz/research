# Opposed companion rays over the full range of tilts

Let the first two Alice bases share a ray $u$ and the next two share $v$, with $u\perp v$. Write $w$ for their common perpendicular. In a basis through either anchor, let $h$ be the other anchor and designate the companion nearer to $h$ by $h+r e^{i\phi}w$, before normalization. Its orthogonal mate is $rh-e^{i\phi}w$. Thus $0\le r\le1$. Either designation works at an equatorial tie, and a coordinate pair can use any phase.

**Theorem.** In each plane let $p$ be the mean of its two slopes, $d$ their absolute difference, and $\alpha\in[0,\pi]$ the smaller separation of their oriented azimuths. Both mean slopes range independently over $[0,1]$. If in each plane $d\le1/50$ and $\tan((\pi-\alpha)/4)\le1/20$, the five settings admit no perfect quantum strategy without a perfect classical strategy. The fifth Alice setting and every Bob setting can be arbitrary finite POVMs, and the shared state is unrestricted. An additional independent matched-projector error of $10^{-6}$ is allowed on the first four bases, including their anchor outcomes.

The family that prompted the test has nearer companions $h+p w$ and $h-p w$ in each plane. This covers both the coordinate and equatorial limits and the interior point $p=1/\sqrt3$ in both planes. At this point the two companions have squared overlap $1/4$, and each has squared overlap $3/4$ with $h$. The theorem also applies to four independently varying slopes and two independently varying azimuths in the intervals above.

## Using the old slots in the second moment

Given a putative strategy, refine the fifth POVM into $\omega_bP_{x_b}$ with unit $x_b$ and $\sum_b\omega_bP_{x_b}=I$. If every completed word is excludable, grouping the positive conditional Bob operators gives a decomposition of the same trace-one marginal $G$ on the perpendiculars of its five selected rays. Use the common moment
$$
 T=\sum_b\omega_b P_{\bar x_b}^{\otimes2}\otimes G=EVE^*,\qquad
 V\succeq0,\qquad \operatorname{Tr}_1T=I\otimes G .
$$
Here $E$ maps each sorted input pair to the sum of its distinct ordered copies, with identity on the output. For each old word $W$, inserting the conditional decompositions in this sum splits $V$ into positive terms $V_{W,k}$. For a prescribed slot selecting $y$, each summand is proportional to $c_bc_b^*\otimes F_{b,k}$, where $Ec_b=\bar x_b^{\otimes2}$ on the input coordinates, $F_{b,k}\succeq0$ and its range is in $y^\perp$. Hence $V_{W,k}^{\Gamma_o}\succeq0$ for transpose on the output. This holds separately for every selected old slot and for the fifth slot. [Construction of the lift](../../round23/pauli/PROOF.md)

For each word the archive supplies a real symmetric $18\times18$ form $H$. For each old slot with a supplied multiplier $L$, the checker proves $L\succ0$ and strict positivity of the compression of $H-L^{\Gamma_o}$ to $\mathbb C^6\otimes y^\perp$. An absent old-slot multiplier means $L=0$. Pairing $L^{\Gamma_o}$ with the separable slot is nonnegative. For the fifth slot the checker instead tests the compression of
$$
 H-J^{\Gamma_o}-E^*[(E K E^*)^{\Gamma_1}]E
$$
on the kernel of $CE$, where $C|i,j,k\rangle=\mathbf1_{i=k}|j\rangle$. Both $J$ and $K$ are positive definite. The physical fifth-slot term is a sum of products on all three factors and stays positive under first-input transpose $\Gamma_1$. Both corrections therefore have nonnegative pairing with the fifth slot. These tests imply $\operatorname{tr}(H V)\ge0$ for each word at the nominal bases. [Input-transpose identity](../../round24/band/PROOF.md)

For $b=\tan((\pi-\alpha)/4)$, center the phases at $-2\arctan b$ and $\pi+2\arctan b$, or at their negatives. Independent rephasings of $u,v$ permit this choice in both planes. The old-slot perpendiculars are spanned by the anchor and a vector whose components are bilinear in the slope and the signed $b$, up to common scale. The checker forms all nine Bernstein coefficient matrices of the compressed residual and proves each positive definite by integer elimination. Since the forms and multipliers are real, complex conjugation of any one compression proves its opposite orientation too. [Moving support columns](../../round25/moment/PROOF.md)

## Averaging the whole strategy

Let $D=\operatorname{diag}(\pm1,\pm1,1)$ in the $(u,v,w)$ frame. Flipping $h$ sends the two centered phases in its companion plane to $\pi-2\arctan b$ and $2\arctan b$. Exchange the two corresponding setting labels. The result has the opposite phase orientation and the original slopes exchanged. Every certified rectangle allows either ordering of the slopes in each plane. Each transformed strategy therefore satisfies the same word tests after relabelling, even if its fifth POVM and marginal have changed. The paired sign flips work independently in the two planes.

Average the transformed $V$ and $G$ to obtain $\bar V$ and $\bar G$. The latter is diagonal. The former is invariant under the sign action on the symmetric input copies and the output. On a matrix of forms its average $\mathcal A$ deletes entries between unequal sign characters. Each archived real symmetric $9\times9$ matrix $M$ satisfies
$$
 \mathcal A\!\left(E^*(I\otimes M)E-\sum_W H_W\right)
    \succ 2\delta\sum_W B_W\, I,\qquad
 \sum_i M_{3i+j,3i+j}<0\quad (j=0,1,2),
$$
where $\delta=10^{-6}$ and $B_W$ bounds every old-slot residual norm for the word by its largest absolute row sum. If actual matched projectors differ by at most $\delta$, projecting a unit vector onto the nominal slot changes its residual pairing by at most $2\delta B_W$. The word's positive terms have total trace $\operatorname{tr}\bar V$ after averaging. Thus the right-hand allowance pays for all word-pairing losses. Pairing with $\bar V$ would force $\operatorname{tr}[M(I\otimes\bar G)]\ge0$, whereas the three diagonal bounds make it strictly negative. This contradiction applies also to singular marginals and to independently split occurrences of a repeated ray. [Group-averaged residual and stability](../../round23/arcs/PROOF.md)

## Closed cover

The verifier divides each mean-slope axis into 100 closed hundredths. It expands each cell on both sides by $1/100$, clipped to $[0,1]$. This captures both actual slopes whenever their difference is at most $1/50$. One certified rectangle contains the two entire expanded intervals, allowing permutation of the planes. All 10,000 mean-slope cells, their boundaries and both independent angular intervals are included. The replay reads the integer matrices and uses the Python standard library. [Exact verifier](verify.py) · [Integer matrices](certificates/)
