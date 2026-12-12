# Four settings, the purity ball and forced Hesse measurements

Consider four finite qutrit POVMs on Alice and any finite family on Bob. Use a full rank-one refinement, merge parallel rays within each setting and normalize the common marginal $G$ to trace one. As in the [common-marginal reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover), singular marginals give a classical response. For $G>0$ use the **steered** projectors
$$
 P_a=\frac{G^{1/2}aa^*G^{1/2}}{a^*Ga}
$$
for Alice rays $a$. Under the Born weights in each setting these projectors have the same mean $G$. Opposite conditional measurements whiten to POVMs. An input blocks a word if every one of its effects annihilates a selected steered ray. No deterministic classical response means that every word is blocked.

**Theorem.** Write $L,U$ for the minimum and maximum squared overlaps $\operatorname{tr}(P_a P_b)$ between rays of distinct Alice settings. Under any one of

1. $G=I/3$ and $U\le 1/2$,
2. $4U-3L\le 1$,
3. $U\le 31/90$,

every word being blocked forces $G=I/3$ and all four settings to be the complete mutually unbiased bases, up to the stated refinements, a common unitary and relabeling. Bob needs **at least twelve settings**, including twelve specific whitened POVMs up to splitting parallel terms. Thus all three tests exclude a perfect two-qutrit advantage at $4\times11$ or smaller. They use no restrictions on the original ranks or answer counts. The last two tests allow any shared state but use its steered overlaps.

In the second test, for example, the entire interval $[1/4,7/16]$ works. The case of unrestricted cross overlaps remains open.

## The word test

Let $P_1,\ldots,P_4$ denote one selection. Put $X=(x_{ij})$, $x_{ij}=\operatorname{tr}(P_iP_j)$, including $x_{ii}=1$. By the [purity criterion](../../round38/strong/PURITY.md), a blocked word necessarily has
$$
 \min_{q\ge0,\,\sum_i q_i=1} q^T Xq\le \tfrac12.
$$
For completeness, if the minimizing mixture $R=\sum q_iP_i$ has purity $r>1/2$, then $\operatorname{tr}(R P_i)\ge r$ by differentiation along every segment. For $t<r$ sufficiently near $r$, $K=R-tI$ has negative trace, positive expectations on all four rays, and $\sigma_2(K)=((\operatorname{tr} K)^2-\operatorname{tr} K^2)/2>0$ since $\sigma_2(R-rI)=(1-2r)(1-3r)/2$. Hence it has two negative eigenvalues and one positive. Now $H=-K^{-1}$ has negative trace, while on each selected ray's orthogonal plane its compression has positive determinant $\operatorname{tr}(KP_i)/\det K$ and a positive eigenvalue by interlacing. A blocking POVM would give $\operatorname{tr}H\ge0$, impossible.

Any triple with minimum purity at most $1/2$ has squared overlaps $a,b,c$ satisfying
$$
 a+b+c+2\sqrt{abc}\le1.
$$
To see this, use the reverse direction of the purity criterion on the triple. Here is a short proof. The cone of sums of positive matrices annihilating one of the chosen rays is closed because bounded traces bound each positive summand. If it did not contain $I$, separation would give a Hermitian $H$ with negative trace and nonnegative compressions on all three orthogonal planes. A small positive scalar shift makes the compressions positive definite while keeping the trace negative. Its eigenvalues are $a',b',-c'$ with $a',b'>0$ and $c'>a'+b'$. Then $K=-H^{-1}$ has negative trace, $\sigma_2(K)>0$, and positive expectations on the rays by the same compression formula. Scale $K$ to trace $-1$. For any trace-one $R$ of purity at most $1/2$, Cauchy–Schwarz gives
$$
 \operatorname{tr}(KR)\le -1/3+\|K+I/3\|_F\|R-I/3\|_F < -1/3+\sqrt{2/3}\sqrt{1/6}=0.
$$
This contradicts the existence of the minimizing mixture. Hence a triple blocker exists. Split its effects according to the ray annihilated. In the Gram matrix of the three unit representatives, each off-diagonal entry receives a contribution only from the remaining effect. Replacing that entry and its conjugate by minus its absolute value preserves positivity of the corresponding two-by-two summand. The determinant of the resulting sum gives the stated inequality.

## The maximal-entanglement argument

Suppose $G=I/3$, $U\le1/2$. Choose a word maximizing $\sum_{i<j} x_{ij}$. Each incident sum $r_i=\sum_{j\ne i}x_{ij}$ is at least one. Indeed replacing the $i$th choice by a random outcome from that setting gives mean incident sum one. Whenever $r_i=1$, **every** replacement preserves maximality since all retained probabilities are positive.

Suppose the maximum exceeds two. A minimizing mixture of purity $r\le1/2$ cannot have full support. Otherwise $Xq=r\mathbf1$, whereas $4r=\sum_i q_i(1+r_i)>2$. A supporting subword of size at most three therefore has minimum purity at most $1/2$. Enlarge it to a triple if necessary.

Order its three squared overlaps as $a\le b\le c$. At each vertex of this triple the two internal edges must sum to at least $1/2$, since the fourth edge is at most $1/2$. In particular $a+b\ge1/2$. The triple inequality gives $a\le1/4$ and
$$
 1\ge a+b+c+2\sqrt{abc}\ge a+(1+\sqrt a)(1-2a)
 =1+\sqrt a(1-2\sqrt a)(1+\sqrt a).
$$
Equality forces $(a,b,c)=(1/4,1/4,1/4)$ or $(0,1/2,1/2)$. The entire maximizing word has one of two forms.

* In the first form the triple consists of three leaves with mutual squared overlaps $1/4$. The fourth ray, called the center, has squared overlap $1/2$ with each. Every leaf has incident sum one.
* In the second form there is an orthogonal pair. Its endpoints have incident sum one, so their four edges to the other two rays have value $1/2$. The remaining edge has value $s>0$ since the total exceeds two.

Every word of the second form lies in a two-dimensional complex plane, since both remaining rays have squared overlaps summing to one with the orthogonal pair. Replace one endpoint by an outcome outside this plane, possible by spanning. The other three rays still span the plane, so the new maximizing word must have the first form.

In a maximizing word of the first form, replace one leaf by an outcome whose squared overlap with the center differs from $1/2$. This is possible since that overlap has mean $1/3$. The unchanged triangle has edges $1/2,1/2,1/4$, identifying the old center uniquely if the first form persisted. Hence the new word has the second form, and the replacement is orthogonal to the center because the unchanged edge of value $1/4$ can only be the edge between the two non-endpoints. In particular the center and the two unchanged leaves span a plane. Applying this to every leaf shows that all four original rays belong to one plane, as each such plane contains the center and one common leaf. The replacement at each of the three leaf settings must be the same ray in that plane orthogonal to the center. Choosing it at all three settings and choosing any nonorthogonal outcome in the fourth gives a pair of distinct or identical nonorthogonal rays, whose minimum purity is strictly greater than $1/2$. This is impossible.

Consequently the maximum equals its mean two. All words have that value. Conditioning on any two choices shows that their squared overlap is $1/3$.

## A common-marginal variance bound

In this section take independent outcomes with the given Born weights. Write $e_{ij}=x_{ij}-1/3$ for $i\ne j$,
$$
 v=\sum_{i<j} e_{ij},\qquad
 R=\left\|\left(I-\tfrac14\mathbf1\mathbf1^T\right) X\mathbf1\right\|^2
 =(e_{12}-e_{34})^2+(e_{13}-e_{24})^2+(e_{14}-e_{23})^2.
$$
Let $\delta=\operatorname{tr}G^2-1/3\ge0$. For $f_i=\operatorname{tr}(P_iG)-\operatorname{tr}G^2$ put $h_{ij}=e_{ij}-\delta-f_i-f_j$. Each $h_{ij}$ has zero mean conditional on either argument. Hence the six $h_{ij}$ and four $f_i$ are centered and pairwise uncorrelated. Expansion yields
$$
 \mathbb E v=6\delta,\qquad
 \mathbb E(v^2-R)=36\delta^2+6\sum_i\mathbb E f_i^2\ge0.
$$

Now assume $v>0$ for a particular word, set $t=U-1/3$ and $d_{ij}=U-x_{ij}\ge0$. Then $\sum_{i<j} d_{ij}=6t-v$. For any real $p\perp\mathbf1$,
$$
 p^T Xp=(1-U)\|p\|^2-2\sum_{i<j}d_{ij}p_i p_j
 \ge (2/3-4t+v/2)\|p\|^2.
$$
Indeed $2p_i p_j\le\|p\|^2/2$ follows from $p_i+p_j=-(p_k+p_l)$ and the two squared differences. Writing the minimizing probability vector as $q=\mathbf1/4+p$, the purity bound implies
$$
 0\ge v/8-\tfrac12\sqrt R\|p\|+(2/3-4t+v/2)\|p\|^2.
$$
When $t\le1/6$, completing the square gives
$$
 R-v^2\ge (4/3-8t)v. \tag{1}
$$

For test 2 it suffices to take $L\le1/3$ by the minimum-purity condition, since $L>1/3$ gives $q^TXq\ge L+(1-L)/4>1/2$. Then $4U-3L\le1$ implies $U\le1/2$ and $4/3-8t\ge 2-6L$. For $v\le0$ we already have $R-v^2\ge (2-6L)v$ since $v\ge6L-2$. Taking expectations in both ranges gives
$$
 -36\delta^2\ge\mathbb E(R-v^2)\ge (2-6L)6\delta\ge0.
$$
Thus $G=I/3$, and test 1 applies.

For test 3 suppose $U\le31/90$, so $0\le t\le1/90$ by the mean. Write $z_+=\max(z,0)$ and $z_-=\max(-z,0)$. In a word with $v>0$, all $e_{ij}$ lie in $[-5t,t]$. Expanding the three squared differences gives
$$
 R\le t\sum(e_{ij})_+ + (5t+2t)\sum(e_{ij})_-\le8t\sum(e_{ij})_+.
$$
Here $2t$ bounds the cross-term coefficient for oppositely signed edges, and all sums are over unordered pairs. With $m_i=f_i+\delta$ we have
$$
 \mathbb E[v\mid P_i]=3m_i+3\delta,\qquad
 \mathbb E[v\mid P_i,P_j]=e_{ij}+2m_i+2m_j+\delta.
$$
By convexity, $\mathbb E(m_i)_-\le\mathbb E v_-/3+\delta\le\mathbb E v_+/3$. Consequently $\mathbb E(e_{ij})_+\le(7/3)\mathbb E v_+$. Combining with (1),
$$
 \mathbb E v_+^2+(4/3-8t)\mathbb E v_+\le112t\,\mathbb E v_+.
$$
Since $120t\le4/3$, we have $v_+=0$ on every word. The mean forces $\delta=0$, again reducing to test 1.

## Recovering the measurements

The four real spans of $P_i-I/3$ are pairwise orthogonal in the eight-dimensional space of traceless Hermitian matrices. Each has dimension at least two since three linearly independent rays exist by spanning, and their three projectors are linearly independent. Thus each dimension is exactly two. In any setting, three independent ray representatives are the columns of an invertible matrix $A$. Their projectors span the full three-dimensional projector span, including $I$. Since $A^{-1}I A^{-*}$ must be diagonal, the rays are orthogonal. No other rank-one projectors are diagonal in this basis. The four settings therefore give four mutually unbiased orthonormal bases.

Take the first basis to be the axes and use diagonal phases to make a vector of the second proportional to $(1,1,1)$. Its other two vectors must, up to phase, be $(1,\omega,\omega^2)$ and $(1,\omega^2,\omega)$ for $\omega=\exp(2\pi i/3)$, by the vanishing sum of three unit complex numbers. For any remaining unbiased vector $(1,z,w)$ the three Fourier intensities are equal, so its cyclic autocorrelation $z+\bar z w+\bar w$ vanishes. These three unit numbers have product one and hence are $1,\omega,\omega^2$ in some order. Thus $z,w$ are cube roots of unity. Their six possibilities split into exactly two further orthogonal triples, by elementary inner products. The checker below verifies this last split.

## Twelve individually forced POVMs

For each word in the complete bases let $K=\sum_i P_i-2I$. Then $\operatorname{tr}K=-2$, $\operatorname{tr}K^2=4$, $\sigma_2(K)=0$ and $\operatorname{tr}(P_iK)=0$ for each selected ray. Whenever $\det K>0$, the signature is one positive and two negative eigenvalues. As above, $H=-K^{-1}$ has nonnegative compressions on the four orthogonal planes, each with a one-dimensional kernel since the compression determinant vanishes. The kernel on $p_i^\perp$ is exactly the ray of $Kp_i$ for $P_i=p_ip_i^*$. Since $\operatorname{tr}H=0$, each positive term of a blocker must use one of these four kernel rays.

[verify.py](verify.py) computes the 81 words over the Eisenstein integers. It finds 72 with positive determinant. Their four-ray kernel sets come in twelve distinct sets, each occurring six times. Each consists of one axis ray orthogonal to three rays in a plane, with squared pairwise overlaps $1/4$ among those three. The sum of the three planar projectors has trace three and squared Hilbert–Schmidt norm $3+6/4=9/2$, so it equals $3/2$ times the plane projector. The four projectors therefore resolve $I$ with weight one on the axis and weight $2/3$ on each planar ray. These weights are unique by the invertible Gram matrix of the four projectors. Thus one setting cannot cover two distinct sets. The checker also verifies that the twelve required POVMs cover all 81 words. This recovers the fixed-basis optimum independently of the earlier [pair-obstruction proof](../../review/verify_mub_state.py).

Run `python3 -B verify.py` here. Only the finite basis split and the forced POVM calculation need enumeration. The overlap bounds above are analytic.
