# Pure qutrit words and convex-hull purity

For any nonempty finite list of pure qutrit projectors $P_i$, there exists a POVM $M_i$ with $M_iP_i=0$ for each $i$ if and only if
$$
 \boxed{\displaystyle \min_{q_i\ge0,\ \sum q_i=1}
     \operatorname{tr}\left[\left(\sum_i q_i P_i\right)^2\right]\le\tfrac12 .}
$$
The objective is the convex quadratic with Gram entries $\operatorname{tr}(P_iP_j)$. For a word of Alice rays $a_i$ and positive marginal $G$, apply the criterion to the projectors of $G^{1/2}a_i$. Conjugating the [positive word decomposition](../../round16/planes/PROOF.md) by $G^{-1/2}$ gives exactly this POVM condition.

## Proof

The convex hull misses the closed purity ball precisely when some Hermitian $K$ satisfies
$$
 \operatorname{tr}K=-1,\qquad \operatorname{tr}(K^2)<1,\qquad
 \operatorname{tr}(KP_i)\ge0\quad\text{for all }i . \tag{1}
$$
Indeed a convex combination $R$ of purity at most $1/2$ has $\|R-I/3\|_F\le1/\sqrt6$. Cauchy–Schwarz gives $\operatorname{tr}(KR)<0$ since $\|K+I/3\|_F<\sqrt{2/3}$. Conversely let $R$ minimize purity in the hull and put $X=R-I/3$. If $\|X\|_F^2>1/6$, optimality along every segment from $R$ gives $\operatorname{tr}(XP_i)\ge\|X\|_F^2$. Take $K=X/(3\|X\|_F^2)-I/3$.

First replace $K$ by $(K+\epsilon I)/(1-3\epsilon)$ for sufficiently small $\epsilon>0$ to make every expectation strictly positive. The trace and norm force at least two negative eigenvalues, so the third is positive. Then $H=-K^{-1}$ has negative trace since $\sigma_2(K)=(1-\operatorname{tr}(K^2))/2>0$ and $\det K>0$. Each compression of $H$ to $P_i^\perp$ has positive determinant $\operatorname{tr}(P_i\operatorname{adj}H)=\operatorname{tr}(P_iK)/\det K$ and a positive eigenvalue by interlacing. It is positive definite, so a POVM as above would imply $\operatorname{tr}H\ge0$.

Conversely, if no such POVM exists, separate $I$ from the sum of the positive cones on $P_i^\perp$. This sum is closed since a bounded convergent sequence of sums bounds all summand traces, allowing a common convergent subsequence. The separating Hermitian $H$ has negative trace and nonnegative compressions. Add a sufficiently small positive multiple of $I$ to make the compressions positive definite and keep the trace negative. By interlacing $H$ has two positive eigenvalues $a,b$ and one eigenvalue $-c$ with $c>a+b$. Hence $K_0=-H^{-1}$ has negative trace, $\sigma_2(K_0)=(c-a-b)/(abc)>0$, and positive expectations on all $P_i$ by the compression determinants. Rescaling $K_0$ to trace $-1$ gives (1).

## Replacing a setting by a mixture

If **every** selection of one projector per setting is antidistinguishable, the same minimum-purity bound holds after replacing each setting by any one mixture of its projectors. Otherwise (1) for the mixtures would give a projector of nonnegative expectation in every setting and thus a forbidden selection.

In perpendicular type 3, the two bases containing $v$ can both use the mixture $G^{1/2}(uu^*+ww^*)G^{1/2}$ normalized by its trace. Use the analogous mixture with $v$ replacing $u$ in the other two bases. Thus for every fixed fifth outcome the triangle of these two mixtures and its transformed projector must meet the purity ball. This condition is independent of all companion bases.
