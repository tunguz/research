# A four-input party needs seven independent projectors

**Theorem.** In a two-qutrit strategy without a deterministic response in the joint support, suppose Alice has four inputs and Bob has any finite number. Measurements and the shared state may be arbitrary. Refine to rank-one effects. For each Alice input $i$, choose a physical unit projector $Q$ with the Born probabilities of its answers, and write $\mathbb E_i$ for this expectation. For **every** real six-dimensional subspace $W$ of Hermitian $3\times3$ matrices containing $I$,
$$
 \boxed{\frac14\sum_{i=0}^3 \mathbb E_i\operatorname{dist}_F(Q,W)^2>\frac1{225}.} \tag{1}
$$
Here the subscript denotes the Frobenius norm. Consequently,

* The physical projectors on that party span at least **seven** real dimensions. This applies before any choice of basis for the other player.
* If all effects on the four-input side are real in a common orthonormal basis, a deterministic response always exists. Refine each effect by real eigendirections. Their projectors all lie in the six-dimensional space of real symmetric matrices. The shared state can still be complex and the other player can use arbitrary finite complex POVMs. This includes 4×4 and 4×11.
* At **4×4** the conclusion holds for both players. By [Round 61](../../round61/slots/FILTER.md) the original nonzero effects already have rank one. For the full matrix $J$ of joint probabilities and its one-party marginals $p_a,q_b$, there is a simultaneous numerical restriction
$$
 \boxed{\sigma_5\left(\left[ J_{ab}/\sqrt{p_a q_b}\right]_{a,b}\right)>1/36.} \tag{2}
$$
Thus $J$ has ordinary rank at least five. Omit zero effects. Rows and columns here include both the input and the answer.

The proof gives a uniform bound on concentration near a low-dimensional span. A coordinate change covering just one input at a time does not give a common subspace. In particular four-outcome frames can each be real in their own gauges without violating (1).

## A second moment across different inputs

Use the [Round 60 pure state reduction](../../round60/four/PROOF.md). A response for any pure vector in the support and for any rank-one refinement descends to a response in the given support. Hence every nonzero vector in the support has full Schmidt rank by the purity bound. This also forces the original state to be pure. Otherwise two independent vectors give invertible $3\times 3$ coefficient matrices $A_0,A_1$ and the cubic $\det(A_0+zA_1)$ has a complex root. The corresponding nonzero support vector would have Schmidt rank at most two. Thus we can use the actual Born probabilities and joint table of the given strategy throughout. In Schmidt coordinates conjugate Alice's physical rays once. This preserves (1) since it is an orthogonal transformation on Hermitian matrices fixing $I$. Write $G$ for the diagonal trace-one marginal, $S=G^{1/2}$, $g=\operatorname{tr}(GQ)$ and $t$ for the physical trace of the chosen effect. Then
$$
 p=tg,\qquad P=SQS/g,\qquad\mathbb E_i P=G.
$$
The Alice projectors $P$ here are normalized conditional states on Bob. Draw the four answers independently. Put
$$
 u=3\operatorname{tr}(G^2)-1,
 \qquad v=\frac1{12}\sum_{i\ne j}\mathbb E(3\operatorname{tr}(P_iP_j)-1)^2.
$$
Every such word must be blocked by an opposite measurement, otherwise one can select a compatible answer independently at each opposite input. The [Round 60 addendum](../../round60/stronger/PROOF.md) gives $0\le u<141/8000$. Three new integer polynomial comparisons bound $v$ on this entire range. The constants in the last two columns will be used below. Decimals stand for rationals.

| Range of $u$ | Strict upper bound $b$ on $v$ | Squares | $r$ | $e$ |
|---|---:|---:|---:|---:|
| [0, 0.010] | 0.3606 | 408 | 0.142 | 0.097 |
| [0.010, 0.014] | 0.3501 | 298 | 0.168 | 0.117 |
| [0.014, 0.017625] | 0.3164 | 853 | 0.188 | 0.200 |

The [checker](moment.py) uses the [Round 60 factors](../../round60/stronger/PROOF.md), the [original local matrices](../../round60/four/PROOF.md) and [Round 61 interval factors and permutation conventions](../../round61/selection/PROOF.md#integer-probability-comparison). The branch with a qualifying triple puts that triple at $012$. Branch zero has no qualifying triple. No independence is assumed within either branch. The change in the certificate is the objective. With $y_{ij}=3\operatorname{tr}(P_iP_j)-1$, the sum $\mathcal S(y_{01}^2)$ over all 24 permutations has expectation $24v$, independently of the branch labeling. On each branch the checker collects the coefficients of
$$
 A_b+\mathcal S(B)+d^2\mathcal S(y_{01}^2)-24\mu-Z_b(27\det H)
$$
under the corresponding local permutation average. Here the letter $b$ indexing a polynomial denotes the branch. The local forms $A_b$ are nonnegative, the globally symmetrized forms $\mathcal S(B)$ have nonnegative expectation, and the Gram determinant vanishes in dimension three. The form labels, integer columns and multipliers are in [low](low.json.gz), [middle](middle.json.gz) and [high](high.json.gz). As before, upper bound the residual $E$ by the larger of the branch sums of absolute coefficient errors, with factor 2 per $y$, 9 per triangular real trace, and 27 per quadrilateral real trace. This gives
$$
 v\le\frac{\mu}{d^2}+\frac{E}{24d^2}.
$$
The checker includes the full residual in each strict comparison. It is below $10^{-5}$ after normalization. The three archives contain 1,559 squares. The second moment bound applies even when the projectors occupy the whole nine-dimensional space. The rest of the proof uses only these three verified upper bounds and elementary linear algebra.

## Covariance on traceless Hermitian matrices

Use the eight-dimensional real inner product space $\mathcal H_0$ of traceless Hermitian matrices, with $\langle X,Y\rangle=\operatorname{tr}(XY)$. Set
$$
 Z_i=\sqrt3(P_i-I/3),\qquad \mu_0=\mathbb E Z_i=\sqrt3(G-I/3).
$$
Then $\|Z_i\|^2=2$ and $\|\mu_0\|^2=u$. Write $M_i=\mathbb E Z_i Z_i^T$ in any real orthonormal basis of $\mathcal H_0$, $C_i=M_i-\mu_0\mu_0^T$, and $C=\sum_i C_i$. Thus $\operatorname{tr} C=8-4u$. Independent draws give
$$
 12v=\sum_{i\ne j}\operatorname{tr}(M_i M_j)
 =\operatorname{tr} C^2-\sum_i\operatorname{tr} C_i^2
   +6\mu_0^TC\mu_0+12u^2 .
$$
To bound the diagonal terms take **two independent draws from the same input** and put $x=\operatorname{tr}(P_i P'_i)$. Then $0\le x\le1$, $\mathbb E x=\operatorname{tr}(G^2)$ and
$$
 \operatorname{tr} M_i^2=\mathbb E(3x-1)^2
 \le\mathbb E(1+3x)=2+u.
$$
Since $\mu_0^TM_i\mu_0\ge u^2$, it follows that $\operatorname{tr} C_i^2\le 2+u-u^2$. Therefore
$$
 \operatorname{tr} C^2 \le 12v+8+4u-16u^2 . \tag{3}
$$

Let $L$ be any five-dimensional subspace of $\mathcal H_0$ and put $a=\operatorname{tr}(\Pi_{L^\perp}C)$. By discarding off-diagonal blocks and applying Cauchy–Schwarz to the diagonal blocks,
$$
 \operatorname{tr} C^2\ge (8-4u-a)^2/5+a^2/3 .
$$
For each table row with upper endpoint $h$, the checker verifies that if $0\le a\le e$ the right side is at least $(8-4h-e)^2/5+e^2/3>12b+8+4h-16h^2$, contradicting (3). The lower estimate uses $e<3(8-4h)/8$ and the upper estimate uses $h<1/8$. We obtain the uniform tail bound
$$
 3\sum_i \mathbb E_i\operatorname{dist}_F(P_i-G,L)^2=a>e. \tag{4}
$$

## Returning to the actual measurement effects

Let $m,M$ be the extreme eigenvalues of $G$. Since $\|3G-I\|_{\mathrm{op}}\le\sqrt{2u}<r$, we have $(1-r)/3<m\le M<(1+r)/3$. Consider the real linear map
$$
 R(X)=SXS-\operatorname{tr}(SXS)G.
$$
Its kernel contains $I$, so $R(W)$ lies inside some five-dimensional $L\subset\mathcal H_0$. The map $Y\mapsto Y-\operatorname{tr}(Y)G$ has Frobenius operator norm at most $\sqrt{1+u}$. Indeed write $Y=Y_0+cI/\sqrt3$ to get $Y_0-c\mu_0$, and apply Cauchy–Schwarz. Thus $\|R\|\le M\sqrt{1+u}$. Now $P-G=R(Q)/g$ and $g\ge m$, so
$$
 \operatorname{dist}_F(P-G,L)
 \le \frac{1+r}{1-r}\sqrt{1+h}\operatorname{dist}_F(Q,W).
$$
The checker verifies $e>12(1+h)((1+r)/(1-r))^2/225$. Combining this with (4) gives (1).

## The two-sided test

Use the **same Schmidt coordinates** to form both sides' normalized conditional projectors $P_a,P'_b$. Write $A$ and $B$ for the real matrices with rows $\sqrt{p_a}(P_a-G)$ and $\sqrt{q_b}(P'_b-G)$ in an orthonormal basis of $\mathcal H_0$. Then $A^TA=C_A/3$, and likewise for $B$. From (4) using the top five eigenvectors, the three smallest eigenvalues of each covariance sum to more than $e$. Its sixth largest eigenvalue is therefore greater than $e/3$, so $\sigma_6(A),\sigma_6(B)>\sqrt e/3$.

The joint formula is $J_{ab}=p_a q_b\operatorname{tr}(P_a S^{-1}P'_b S^{-1})$. In particular the normalized probability table equals
$$
 \left[J_{ab}/\sqrt{p_a q_b}\right]
 =\sqrt p\,\sqrt q^{\,T}+A\mathcal T B^T,\qquad
 \mathcal T(X)=\Pi_{\mathcal H_0}(S^{-1}XS^{-1}).
$$
The square roots of the marginal vectors are entrywise. The real self-adjoint map $\mathcal T$ has smallest eigenvalue at least $1/M$ by evaluating the quadratic form in the Schmidt eigenbasis. Restrict $B^T$ to its top six right singular vectors. The image of that subspace under $\mathcal T B^T$ has dimension six in $\mathcal H_0$ and intersects the top six right singular directions of $A$ in dimension at least four. Pulling this intersection back gives a subspace of dimension at least four where $A\mathcal T B^T$ expands norms by more than $e/(9M)>e/(3(1+r))>1/36$. Finally $A^T\sqrt p=B^T\sqrt q=0$, while $\|\sqrt p\|=\|\sqrt q\|=2$. The first summand adds a singular value four on orthogonal left and right spaces, proving (2).

## Verification

Run `python3 -B moment.py` in this directory. The calculation uses integer polynomial expansion, exact rational comparisons and no solver. Its prerequisites are the [Round 60 stronger purity replay](../../round60/stronger/replay.sh) and the analytic justifications linked above.
