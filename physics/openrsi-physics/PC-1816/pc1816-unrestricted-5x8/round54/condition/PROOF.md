# What survives after conditioning on one Bob ray?

At maximal entanglement use Alice's steered unit vectors and weights summing in projector form to $I$ per list. Fix a Bob ray $b$ and delete every Alice vector orthogonal to $b$. A triple is excludable if a POVM can hit all its answers, assigning each effect to a selected ray it annihilates.

**For three Alice inputs a word surviving this deletion has no blocker.** In particular, any prescribed nonzero Bob answer can occur in a deterministic response when Alice has three inputs and the shared two-qutrit state is maximally entangled. For a higher-rank answer pick any one of its rank-one terms.

Write $A_i$ for each retained sum. Then $A_i=P_b+Q_i$ where $0\le Q_i\le I$ acts on the two-dimensional orthogonal complement. Write $\alpha_i=\operatorname{tr}A_i$. If every retained triple were excludable, the [triple inequality](../../round53/triple/PROOF.md) and $\Re \operatorname{tr}(P_1P_2P_3)\le|\operatorname{tr}(P_1P_2P_3)|$ would give
$$
 \sum_{\rm cyc} \alpha_i\operatorname{tr}(A_j A_k)
 +2\Re\operatorname{tr}(A_1 A_2 A_3)-\alpha_1\alpha_2\alpha_3\le0
$$
by summing with the original product weights. The left side is affine separately in each $Q_i$, so it suffices to prove strict positivity for orthogonal projections by spectral decomposition and convex combinations.

For ranks $r_i$ other than the all-ones case the triple product of the $Q_i$ has nonnegative real trace. One factor is zero or identity. The pair traces are at least $\max(0,r_j+r_k-2)$ from the dimension of the intersection. Substitution gives strict positivity for each of the nine unordered cases. For three rank-one projections let $s=\sum_{j<k}\operatorname{tr}(Q_jQ_k)$. The zero determinant of the Gram matrix of their three unit representatives gives $2\Re\operatorname{tr}(Q_1Q_2Q_3)=s-1$. Thus the expression is $3s-1$. Cauchy–Schwarz on $\sum Q_i$ gives $3+2s\ge9/2$, so it is at least $5/4$.

## Four inputs fail this extension

Let $b=e_0$, let $\omega$ be a primitive cube root of unity and normalize each vector. For inputs $i=0,1,2$ take the bases
$$
 e_0+\omega^i e_1,\quad e_0-\omega^i e_1,\quad e_2.
$$
For the fourth take $e_0+e_2,e_0-e_2,e_1$. Exactly the first two positions survive in each list. Two of the first three signs of every retained word agree. Those two rays together with the fourth answer have all three squared overlaps $1/4$.

These three are excludable by three effects. The Gram matrix of their unit representatives is the sum of three positive pair blocks, each with diagonal entries $1/2$ and the corresponding off-diagonal entry of modulus $1/2$. The three representatives form an invertible matrix $V$ of columns. Conjugating each block by $V^{-1}$ on the right and its adjoint on the left gives effects summing to $I$ and killing the respective omitted columns. Thus a finite collection of ternary Bob measurements, one per retained word if necessary, prevents every completion with the prescribed $b$. The full lists still have an unblocked word, namely $e_2,e_2,e_2,e_0+e_2$ after normalization. This marks a limitation of using [Round 53](../../round53/README.md) after filtering.

The [checker](verify.py) verifies the projection inequalities and the example using Eisenstein integers and rational squared overlaps.
