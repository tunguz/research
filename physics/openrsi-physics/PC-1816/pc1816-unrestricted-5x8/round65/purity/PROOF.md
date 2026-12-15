# A common marginal in the four-input moment calculation

Consider arbitrary finite lists of unit rays in complex dimension three, with positive probabilities giving the same trace-one mean projector $G$ for each of four lists. Suppose every word, choosing one ray from each list, can be excluded by a POVM, which may depend on the word. Every effect of this POVM must annihilate at least one chosen ray. This necessary condition applies whenever one party has four inputs, regardless of the number of inputs and outputs on the other side. The [pure-state reduction](../../round60/four/PROOF.md) supplies exactly these ensembles of conditional states, sampled with Born probabilities. It also rules out a mixed shared state or a singular marginal in a counterexample.

Use the notation
$$
 D=3G-I,\qquad u=\operatorname{tr}(D^2)/3=3\operatorname{tr}(G^2)-1,\qquad
 s=\operatorname{tr}(D^3)/3.
$$
Draw one projector $P_i$ independently from each list before applying any word-dependent case distinctions. Write $L_i=3P_i$, $X_{ij}=3\operatorname{tr}(P_iP_j)$ and $y_{ij}=X_{ij}-1$ for distinct labels. Average uniformly over the 24 permutations of the four lists in every global expectation below. Put $v=\mathbb E y_{01}^2$ in this convention. We use the identities
$$
 \mathbb E y_{01}=u,\quad \mathbb E y_{01}y_{23}=u^2,\quad
 \mathbb E T_3=1+3u+s,\qquad
 T_i=9\operatorname{Re}\operatorname{tr}(P_jP_kP_l)
$$
on the complementary three labels. The last expectation follows from $9\operatorname{tr}G^3$.

The [integer checker](verify.py) extends the [Round 62 calculation](../../round62/geometry/MOMENT.md). Its first four comparisons alone give $u<0.003828$, enough for the [new simultaneous filter](FILTER.md). The assumptions include no bound on the number of outcomes, frame weights or phases.

## Using two and three samples in the same square

The new term labelled BR tests a **single squared Frobenius norm**. Let a word in matrices mean an ordered matrix product, with the empty product equal to $I$. Take a real linear combination of the following matrices, allowing each term its own polynomial multiplier.

* Any word in $L_1,L_2,L_3$, multiplied by a monomial on the three edges of that triple.
* A word in $L_1,L_2,D$ using $D$ once, multiplied by a power of $y_{12}$.
* A word in $L_1,L_2$ times $d_i=\operatorname{tr}(DP_i)$ for $i=1,2$, again multiplied by a power of $y_{12}$.

The expectation of its squared norm times a nonnegative weight from $1,X_{12},3-X_{12},X_{12}(3-X_{12})$ is nonnegative. Combining the first two types in one square gives constraints on cross terms that separate squares miss. The scalar-bias terms are used in the later certificates.

To expand an inner product, take the real trace with the first product reversed. If just one factor involves $D$, replace $D$ by $L_0-I$ in expectation. In particular $d_i$ becomes $y_{0i}$. If both factors involve $D$, neither uses slot 3, so use $L_0-I$ and $L_3-I$ separately. These two draws are independent conditional on slots 1 and 2. The label checks in the program enforce these rules, including when the term involving $D$ occurs second. After the replacements, cyclic reductions of matrix products use the [Round 60 trace identities](../../round60/four/PROOF.md#keeping-the-marginal-in-the-calculation).

## Including the square of the marginal deviation

The characteristic polynomial of a traceless Hermitian three-by-three matrix gives
$$
 D^3=(3u/2)D+sI,\qquad \operatorname{tr}D^4=9u^2/2.
$$
The D2 form is twice a squared norm on the first two labels. It uses the previous rules for terms without $D^2$. Its additional vector is the constant matrix $D^2$. For its inner product with an ordinary term on labels 1 and 2, expand $D^2$ in expectation as $(L_0-I)(L_3-I)$. In cross terms with one other $D$ the checker allows only the following cases, before multiplying by two.

| Other term | Expected inner product with $D^2$ |
|---|---:|
| $D$ | $3s$ |
| $L_iD$ or $DL_i$ | $3\operatorname{tr}(GD^3)=3s+9u^2/2$ |
| $d_i I$ | $3u^2$ |
| $D^2$ | $9u^2/2$ |

The N2 form adds the direction $2(D^2-uI)$ to the [Round 60 matrix N](../../round60/stronger/PROOF.md#a-constraint-using-all-four-lists). Write $V_i=\mathbb E_i[d_i P_i]$, $q=\mathbb E d_0^2$, $t=\mathbb E d_0\operatorname{tr}(D^2P_0)$. Their scalar replacements are
$$
 q=\mathbb E y_{01}y_{02},\qquad
 t=\mathbb E y_{01}(T_1-1-y_{02}-y_{03}).
$$
For the second identity integrate 1 to get $d_0$ and 2 and 3 to get $\operatorname{tr}(D^2P_0)$. Use an outward upper bound $r$ on $\sqrt{2u}$. Take the Gram matrix of
$$
 \tfrac12(\sum_i V_i-4uI/3),\quad 2D,\quad 2(D^2-uI).
$$
In the first diagonal entry bound the squared norm of $V_i$ by $(1+r)\mathbb E_i d_i^2/3$ as in Round 60. This enlarges a diagonal entry, so the following matrix is positive semidefinite.
$$
\begin{pmatrix}
 \mathbb E X_{12} y_{01}y_{23}+(1+r)q/3-4u^2/3&4q&4(t-u^2)\\
 4q&12u&12s\\
 4(t-u^2)&12s&6u^2
\end{pmatrix}.
$$
The checker scales by $3\cdot10^6$ to allow a rational upper bound $r$ rounded upward to six places. The additional scalar term clip, where used, is a positive multiple of $u(h-u)$ for a previously proved upper bound $h$.

## Certification

For clarity, the remaining forms are exactly those of the earlier proofs. The two local branches and determinant relation are from [Round 57](../../round57/four/PROOF.md#word-inequalities). The matrix factors and local inequality for $3I-\sum P_i$ are from [Round 60](../../round60/four/PROOF.md#the-spectral-certificate), including the phase and [C2 comparisons](../../round60/stronger/PROOF.md). The older global terms are the trace squares, conditional squares, and [interval and skew bounds](../../round61/selection/PROOF.md#integer-probability-comparison). No conditional independence is assumed within the branch of words having a qualifying triple.

For each branch the program adds the local nonnegative forms, the sum over 24 permutations of the global forms, and that same sum of $d^2 y_{01}^j-\mu$, then subtracts a polynomial multiple of $27\det H$ for the word's unit Gram matrix $H$. Here $j=1$ for $u$ and $j=2$ for $v$. The scale $d$ and constant $\mu$ are integers. It collects monomials after averaging by the permutations preserving the branch labels. The residual is bounded by the sum of absolute coefficients weighted by 2 for each edge variable, 9 for a triangular trace, and 27 for a four-cycle trace. Let $E$ be the larger of the two resulting bounds. Taking expectations proves
$$
 \mathbb E y_{01}^j\le \frac{\mu}{d^2}+\frac{E}{24d^2}.
$$
The scale, all coefficient products and all comparisons are checked with integers or rational arithmetic. Floating-point optimization supplied candidates only.

### Replay order

Run `python3 -B verify.py` in this directory. Start from the [Round 60 bound](../../round60/stronger/PROOF.md) and carry each new upper bound on $u$ forward. The verifier checks that each prior bound fits inside the next certificate's interval. All table endpoints are exact decimals. The normalized residual is included and is below $10^{-5}$ in each row.

| Certificate | Assumed $0\le u\le h$ | Strict result | Squares |
|---|---:|---:|---:|
| [Step 1](step1.json.gz) | 0.017625 | $u<0.009864$ | 276 |
| [Step 2](step2.json.gz) | 0.0099 | $u<0.007764$ | 214 |
| [Step 3](step3.json.gz) | 0.0078 | $u<0.005052$ | 280 |
| [Step 4](step4.json.gz) | 0.0051 | $u<0.003828$ | 272 |
| [Step 5](step5.json.gz) | 0.0039 | $u<0.003041$ | 248 |
| [Second moment](variance.json.gz) | 0.0039 | $v<0.209388$ | 846 |

## Eight independent physical projectors

For a four-input party in a strategy with no deterministic response, refine effects to rank one and sample unit physical projectors $Q_i$ with Born probabilities. For every seven-dimensional real space $W$ of Hermitian matrices containing $I$,
$$
 \frac14\sum_i\mathbb E_i\operatorname{dist}_F(Q_i,W)^2>1/420.
$$
The real span of the projectors therefore has dimension at least eight, since completeness puts $I$ in that span.

Put $h=0.003041$, $b=0.209388$, $e=1/25$ and $r=2/25$. Work on the eight-dimensional real space of traceless Hermitian matrices. Set $Z_i=\sqrt3(P_i-I/3)$ and let $C$ be the sum of their four covariance matrices. The [Round 62 covariance bound](../../round62/geometry/MOMENT.md#covariance-on-traceless-hermitian-matrices) gives
$$
 \operatorname{tr}C=8-4u,\qquad
 \operatorname{tr}C^2\le12v+8+4u-16u^2.
$$
For any six-dimensional subspace $L$ let $a=\operatorname{tr}(\Pi_{L^\perp}C)$. Apply Cauchy–Schwarz separately to the two diagonal blocks of $C$. If $a\le e$, then
$$
 \operatorname{tr}C^2\ge(8-4u-a)^2/6+a^2/2
 \ge(8-4h-e)^2/6+e^2/2>12b+8+4h-16h^2.
$$
The middle inequality uses $e<(8-4h)/4$. The upper bound is increasing in $u$ up to $1/8$, so this is impossible. Thus $a>e$.

In Schmidt coordinates put $S=\sqrt G$, conjugating Alice's physical projectors. The map $R(X)=SXS-\operatorname{tr}(GX)G$ kills $I$, so $R(W)$ fits in such an $L$. The [physical distance estimate](../../round62/geometry/MOMENT.md#returning-to-the-actual-measurement-effects) uses $P_i-G=R(Q_i)/\operatorname{tr}(GQ_i)$ and $2h<r^2$. It gives
$$
 e<a=3\sum_i\mathbb E_i\operatorname{dist}_F(P_i-G,L)^2
 \le3(1+h)\left(\frac{1+r}{1-r}\right)^2
   \sum_i\mathbb E_i\operatorname{dist}_F(Q_i,W)^2.
$$
The checker verifies the resulting strict bound.

## Rank of the joint probability table at 4×4

Now both sides have four inputs. Drop zero effects. Every original effect left is rank one by [Round 61](../../round61/slots/FILTER.md). Let $J$ be the joint probability matrix, with rows and columns indexed by input and answer, and let $p,q$ be the local probabilities. Then
$$
 \sigma_7\left([J_{ab}/\sqrt{p_a q_b}]\right)>1/54,\qquad
 \operatorname{rank} J\ge7.
$$
Indeed, taking the top six eigenvectors for $L$ gives $\lambda_7(C)+\lambda_8(C)>e$ in decreasing order. On each side $\lambda_7(C)>e/2$. In the [Round 62 decomposition](../../round62/geometry/MOMENT.md#the-two-sided-test), the centered matrices $A,B$ have Grams $C_A/3,C_B/3$, so their seventh singular values exceed $\sqrt{e/6}$. The intervening map $\mathcal T$ has least singular value at least $3/(1+r)$. The image of the top seven right singular directions of $B^T$ under $\mathcal T B^T$ intersects the top seven right singular directions of $A$ in dimension at least six. Pulling back this intersection gives six directions on which $A\mathcal T B^T$ expands by more than $e/(2(1+r))=1/54$. The orthogonal marginal term adds singular value four. Positive row and column scalings preserve rank.
