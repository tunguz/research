# The comparison that forces equality

**Theorem.** Take four finite ensembles of unit rays in $\mathbb C^3$ with positive masses and the same mean projector $G$ of trace one. Suppose that for every choice of one ray per ensemble there is a POVM, possibly depending on the choice, each of whose effects annihilates at least one chosen ray. Then $G=I/3$ and every squared overlap between different ensembles is $1/3$.

Choose one projector $P_i$ from each list independently. In expectations average also over a uniformly random ordering of the four lists. **Hold the ordering fixed when integrating out any subset of the draws.** Define
$$
 X_{ij}=3\operatorname{tr}(P_iP_j),\qquad y_{ij}=X_{ij}-1,\qquad
 u=3\operatorname{tr}G^2-1=\mathbb E y_{01},\qquad v=\mathbb E y_{01}^2 .
$$
Both $u$ and $v$ are nonnegative. Our target is $u+v=0$. By [Round 60](../../round60/stronger/PROOF.md) and the [first five comparisons in Round 65](../../round65/purity/PROOF.md#replay-order),
$$
 0\le u<0.003041<0.00305.
$$
In particular $G$ is positive definite since a state of rank at most two would have $u\ge1/2$. The direct proof uses no prior bound on $v$.

## The additional inequality

For fixed draws at 0 and 1, consider the sum of two conditional expectations
$$
 K=\mathbb E_2(y_{02}y_{12})+\mathbb E_3(y_{03}y_{13}).
$$
The conditional Gram matrix in the [four-list argument](../spectral/PROOF.md#including-a-conditional-triangle) tests $K$ against powers of $y_{01}$, those powers times the mean of the two directional biases, and powers times a conditional triangle trace. The difficulty is the entry $\mathbb E K^2$. It contains two copies of a draw from one list. Inequality (2) in that argument bounds this entry from above using only one draw per list, by comparing each list's second moment operator to a common quadratic form defined by $G$. Increasing the diagonal preserves positivity. This gives a thirteen-row matrix with a positive semidefinite **expectation**. Its individual evaluations on words need not be positive.

The direct certificate uses only version (2), scaled by 12 and labelled T5 with index 1. The alternative comparison below also uses version (1), with a prior bound on $v$.

## Local and averaged inequalities

Let $H$ be the Gram matrix of unit vector representatives for a word. As in [Round 57](../../round57/four/PROOF.md#word-inequalities), put a word in branch 1 if a triple of squared overlaps $x,y,z$ satisfies $x+y+z+2\sqrt{xyz}\le1$. Put one such triple at positions $012$. All other words go into branch 0. A qualifying triple has at least one squared overlap at most $1/4$, so some $|y_{ij}|\ge1/4$. Hence
$$
 \Pr(\text{branch 1})\le16\,\mathbb E\sum_{i<j} y_{ij}^2=96v. \tag{1}
$$

The following are the ingredients inherited by the [checker](verify.py). The [Round 65 module](../../round65/purity/verify.py) defines their polynomials.

| Terms | Justification |
|---|---|
| Local Gram, adjugate, triple and path factors | [Round 57 word inequalities and matrices](../../round57/four/PROOF.md#matrices-used-in-the-certificates), with the [purity criterion](../../round51/geometry/PROOF.md#the-word-test) |
| Local factors 2 and 3 | [Opposite pairs](../../round60/stronger/PROOF.md#new-factors) and [the determinant of the complement](../../round60/four/PROOF.md#the-spectral-certificate) |
| Global A, B and pairs | [Ordered matrix products](../../round60/four/PROOF.md#keeping-the-marginal-in-the-calculation) |
| Global sq, triple, N and FR | [Scalar and conditional squared norms](../../round60/stronger/PROOF.md#new-factors) |
| Global shift and sk | [Interval and skew inequalities](../../round61/selection/PROOF.md#integer-probability-comparison) |
| Global BR, D2, N2 and clip | [Common-marginal terms](../../round65/purity/PROOF.md) |

One correction to the [Round 6 C2 report](../../round6/rigidity_c2/REPORT.md) matters when reading its complex boundary argument. For $G_4=\left(\begin{smallmatrix}G_3&w\\w^*&1\end{smallmatrix}\right)$ evaluate its quadratic form on $(y,-w^*y)$, conjugating the scalar printed there. This gives $y^*(G_3-ww^*)y\ge0$ as required. The inequality used by the certificate is unchanged.

Write $\mathcal S$ for summation over all 24 permutations. Local columns are paired with their indicated positive semidefinite factors and summed into $A_b$. Let $B$ be the sum of the global forms. We have $A_b\ge0$ on its branch and $\mathbb E\mathcal S(B)\ge0$. The latter sum is invariant under the relabeling of the chosen triple. Thus it retains the expectation under the original independent draws. No independence after branch selection is needed.

## A residual bound proportional to the target

In [direct.json.gz](direct.json.gz) the positive integer scale is $s$ and the signed integer bound is $\mu<0$. For each branch the program expands the polynomial
$$
 R_b=A_b+\mathcal S(B)-\mu\,\mathcal S(y_{01}+y_{01}^2)-Z_b(27\det H).
$$
Here $Z_b$ is the recorded multiplier. Dimension three gives $\det H=0$. Average this polynomial over all permutations in branch 0, or the six permutations preserving the marked triple in branch 1. We use $R_b$ also for these averaged polynomials. On taking expectations of the appropriate branch,
$$
 \mathbb E R_{\mathrm{chosen}}\ \ge\ -24\mu(u+v). \tag{2}
$$
An absolute error bound would only give a small upper bound on $u+v$. To get equality we bound the residual by a multiple of $u+v$ itself.

Write $T_i=9\operatorname{Re}\operatorname{tr}(P_jP_kP_l)$ on the other three labels and $W_{ij}=27\operatorname{Re}\operatorname{tr}(P_iP_kP_jP_l)$. For any polynomial $R$ let $w(R)$ be the sum of absolute coefficient values multiplied by 2 per $y$, 9 per $T$ and 27 per $W$. Each factor is bounded in modulus by its weight. Collecting terms over permutation orbits is exact for this norm after averaging, since all terms in one orbit have equal weight.

The checker verifies two properties of $R_0$. Each monomial contains at most one $T$ or $W$, and setting $y=0,T=W=1$ gives exactly zero. We claim
$$
 |\mathbb E R_0|\le32\, w(R_0)(u+v). \tag{3}
$$
Here $R_0$ is evaluated on **all** words, including branch 1. Three cases prove (3).

* With at least two $y$ factors keep two and bound the rest by their weights. The expected absolute product of the two is at most $v$ by Cauchy–Schwarz.
* With no $y$ factors subtract the value at $T=W=1$, using the exact cancellation above. Put $D=3G-I$ and $s_3=\operatorname{tr}(D^3)/3$. Independence gives $\mathbb E T=9\operatorname{tr} G^3=1+3u+s_3$ and $\mathbb E W=27\operatorname{tr} G^4=1+6u+4s_3+3u^2/2$. These follow by expansion and $\operatorname{tr}D^4=9u^2/2$. Since $|s_3|\le u\sqrt{u/2}$, both differences from one are bounded by $8u$.
* With one $y$, its expectation alone is $u$. In a product $yT$, integrate a label in the triangle outside the edge. Substitution of $G=(I+D)/3$ replaces the triangle by an $X$ and an error of modulus at most $3\sqrt{2u}$, since $\|D\|_{\rm op}\le\sqrt{2u}$. The absolute value of $\mathbb E(yX)$ is at most $u+v$. In $yW$ first integrate a label in the cycle outside the edge. This gives a triangle and an error at most $9\sqrt{2u}$. The two errors together cost at most $12\sqrt{2uv}$ in expectation, since $\mathbb E|y|\le\sqrt v$. Thus the bound $32(u+v)$ suffices for each such monomial.

On branch 1 add back $R_1-R_0$, using invariance of $R_0$ under the branch relabeling. Equations (1) and (3) give
$$
 |\mathbb E R_{\mathrm{chosen}}|\le E(u+v),\qquad
 E=128w(R_0)+96w(R_1).
$$
Combining with (2) and dividing by $24s^2$ proves
$$
 0\le\left(\frac{\mu}{s^2}+\frac{E}{24s^2}\right)(u+v).
$$
The 611 columns give $E/(24s^2)<5\cdot10^{-11}$ and the coefficient in parentheses is less than $-66\cdot10^{-9}$. All comparisons are rational. Therefore $u=v=0$. The first equality gives $G=I/3$ and the second gives $y_{ij}=0$ for every pair of supported draws from distinct lists. This proves the theorem.

## Alternative calculation and controls

For comparison, [bound.json.gz](bound.json.gz) starts again from the earlier bounds $u<0.003041$ and $v<0.209388$ of Round 65. It uses 1,650 columns and replaces the objective term in $R_b$ by $s^2\mathcal S(y_{01}^2)-24\mu$. The ordinary absolute residual bound $\max_b w(R_b)/(24s^2)$ is below $10^{-6}$, and after including it the checker obtains $v<0.001645$. This permits the weaker assumption $v\le0.075$ in [rigidity.json.gz](rigidity.json.gz). Its 184 columns give the same homogeneous conclusion as (2)–(3), with error coefficient below $6\cdot10^{-9}$ and final margin above $47\cdot10^{-6}$. These two calculations share the earlier factors and analytic reductions with the direct proof.

The [second expansion](crosscheck.py) evaluates every ordered pair of rows and explicitly sums each branch's local permutations. It independently implements the thirteen-row entries and uses the earlier library for the inherited factors. It requires exact equality with the first program's rational bounds. The [identity checks](../spectral/identities.py) and [complex example](../spectral/sample.py) check formulas separately.

The search used a degree-eight moment relaxation with a triangle or four-cycle variable counted as degree two. To search for the direct certificate, retain the columns with zero diagonal expectation at the unbiased solution and normalize the functional by $u+v$. A numerical semidefinite solver supplied candidate matrices. Low-rank factorization, a least-squares correction and integer rounding supplied the archived columns. Neither feasibility tolerances nor any assumption that the relaxation is exact enter the proof.
