# Round 60 addendum · A sharper necessary bound

Use the hypotheses and definitions of the [four-list proof](../four/PROOF.md). Write $u=3\operatorname{tr}G^2-1$. The additional integer certificates give
$$
 u<0.017625,\qquad \operatorname{tr} G^2<0.339209 .
$$
The minimum purity is $1/3$. The upper bound does **not** imply equality. The plane argument in the main proof already works with the weaker certificate and is independent of this addendum.

## Logic of the three comparisons

For a given upper bound $h$ on $u$, the checker expands the same polynomial comparison as the main proof with the extra terms below. It checks the new upper bound with exact fractions, including the error in all coefficients. Each proved bound suffices for the next hypothesis. The first hypothesis is the trivial $\operatorname{tr}G^2\le1$.

| Step | Assumed $h$ | Proved strict upper bound on $u$ |
|---|---:|---:|
| 1 | 2 | 0.041448 |
| 2 | 0.042 | 0.024110 |
| 3 | 0.0245 | 0.017625 |

Let $D=3G-I$, $L=3G$, $L_i=3P_i$, $s=10^6$ and $r=\lceil s\sqrt{2h}\rceil/s$. Since the three eigenvalues of $D$ sum to zero and their squares sum to $3u$, the largest absolute eigenvalue is at most $\sqrt{2u}\le r$. The checker uses integer square roots and rounds upward. Global entries are understood in expectation over independent draws and a uniformly random permutation of the four lists. As in the main argument the full sum over permutations precedes the branch averages.

## New factors

* The local factor `2` is $27-3\sum X_{ij}X_{kl}-\sum_{a=1}^3\epsilon_a W_{0a}$, summing over the three partitions into opposite pairs in the first sum and using arbitrary signs in the second. Put $a,b,c$ equal to the products of absolute inner products on opposite pairs. The first subtraction is $27(a^2+b^2+c^2)$ and the second is at most $27(ab+bc+ca)$. Apply [Theorem C2](../../round6/rigidity_c2/REPORT.md) to the four blocked rays. Its replay is included.
* The `sq` matrix is the Gram matrix of the scalars $1,u$. The expectations of $y_{03}$ and $y_{03}y_{12}$ are $u$ and $u^2$ by independence.
* The `triple` matrix uses the same real trace inner product as the main proof. Multiply products on labels $1,2,3$ and $D$ by arbitrary polynomials in edges on these three labels. For a single $D$, integrate label 0 to give $L_0-I$. Replace the $D,D$ entry $3u$ by $3h$. This adds a nonnegative multiple of a squared scalar polynomial in each column. Scale all entries by the positive denominator of $h$.

### A constraint using all four lists

For list $i$ set $d_i=\operatorname{tr}(DP_i)$ and $V_i=\mathbb E_i[d_i P_i]$. Define $q=\frac14\sum_i\mathbb E_i d_i^2$ and $C=\frac14\sum_{i\ne j}\operatorname{tr}(V_i V_j)$ using ordered pairs. Then
$$
 q=\mathbb E_{\rm sym}(y_{01}y_{31}),\qquad
 C=\mathbb E_{\rm sym}(X_{12}y_{01}y_{23}).
$$
Indeed the labels occurring just once in the last two $y$ factors integrate independently. Also $\operatorname{tr}V_i=u$ and $\operatorname{tr}(DV_i)=\mathbb E_i d_i^2$. For every matrix $T$ of Frobenius norm one, Cauchy–Schwarz gives
$$
 |\operatorname{tr}(T^*V_i)|^2\le(\mathbb E_i d_i^2)\mathbb E_i |\operatorname{tr}(T^*P_i)|^2
 \le(\mathbb E_i d_i^2)\operatorname{tr}(TT^*G)
 \le\frac{1+r}{3}\mathbb E_i d_i^2.
$$
Thus the same bound holds for $\|V_i\|_F^2$. Form the Gram matrix of $(\sum_i V_i-4u I/3)/2$ and $2D$ and enlarge its first diagonal using these bounds. The result is
$$
 \begin{pmatrix} C+(1+r)q/3-4u^2/3&4q\\4q&12u\end{pmatrix}\succeq0 .
$$
This is the global `N` entry with scale $3s$.

### Conditional squared norms

For `FR` fix the first $n=1$ or $2$ draws. Let $m=4-n$. For each remaining list $j$ take the same formula for a matrix $T_j$, a sum of products of the fixed $L_i$ with real polynomial coefficients in edges on the fixed labels and $j$. Let $B$ be an analogous matrix depending only on the fixed draws. Set $Z_j=\mathbb E_j L_jT_j$. Take $H=2I-L$ and $c=1$ if $n=1$, a case used only for $2h\le1$. Then $H\succeq0$ and $H^{1/2}LH^{1/2}=I-D^2\preceq I$. If $n=2$, take $H=I$ and $c=1+r$. In both cases
$$
 Z_j^*H Z_j\preceq c\,\mathbb E_j(T_j^*L_jT_j).
$$
For proof, form the block row with blocks $H^{1/2}\sqrt{p_a L_{j,a}}$ for the outcomes $a$ of list $j$ of probability $p_a$. Its product with its adjoint is at most $cI$. Apply this row to the block column of $\sqrt{p_a L_{j,a}}T_{j,a}$.

Expand $\|H^{1/2}(B+\sum_j Z_j)\|_F^2$ and replace each diagonal term containing $Z_j$ twice by the trace of its upper bound. The result stays nonnegative. For the cross terms use two distinct remaining labels, giving multiplicity $m(m-1)$, and for single-list terms use multiplicity $m$. When $n=1$, the unused label 3 represents $H$ by $2I-L_3$ in expectation. When $n=2$, scale the expression by $s$. This gives the two cases of the conditional matrix in the checker. No independence between outcomes after sorting a word into branches is assumed.

## Replay

Run `sh round60/stronger/replay.sh` from the project directory. The [checker](verify.py) uses the three compressed integer archives in this folder. Its role is to verify expansions and strict residual comparisons. The analytic justifications of the nonnegative terms above and in the main proof are separate.
