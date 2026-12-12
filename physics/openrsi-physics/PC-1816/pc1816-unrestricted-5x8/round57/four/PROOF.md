# An overlap theorem for four inputs

Take four finite ensembles of unit rays in complex dimension three. Write $P_i$ for a rank-one orthogonal projector selected at input $i$, with $i=0,1,2,3$. Assume all four means equal the same trace-one matrix $G$, and remove outcomes of zero weight. Call a word blocked if there exists a POVM on this three-dimensional space with every effect annihilating one of the selected rays. The POVM may depend on the entire word.

**Theorem.** If every word is blocked and
$$
 \|3G-I\|_{\rm op}\le 1/8\,000\,000,
$$
then all squared overlaps between different inputs equal $1/3$. Consequently $G=I/3$ and the four ensembles consist of the four mutually unbiased bases, allowing repeated copies of a ray at a single input. At least twelve different measurements are needed to block every word. This last count is attained.

The norm in the theorem is the maximum absolute deviation of the three eigenvalues of $3G$ from one. The bound is deliberately conservative. At maximal entanglement it vanishes exactly. The result is global over the rays, complex phases, answer counts and weights.

For a two-qutrit pure shared state, refine each measurement on Alice into rank-one terms. The corresponding normalized conditional states on Bob are these projectors. With the Born probabilities each ensemble has mean Bob's reduced state $G$. A word that no Bob measurement blocks gives a deterministic classical response by choosing a compatible outcome independently at each Bob input. Refinement preserves this implication by coarse-graining. The argument also applies to a mixed strategy if some pure state in its support has the required marginal, since every zero of a positive joint effect holds on the entire support. A condition on the mixed state's marginal alone would not ensure this.

## Word inequalities

Set $H_{ij}=\langle u_i,u_j\rangle$ for unit representatives, $x_{ij}=|H_{ij}|^2$ including the diagonal, and
$$
 X_{ij}=3x_{ij},\qquad y_{ij}=X_{ij}-1\quad (i\ne j),\qquad A=6x-3\mathbf1\mathbf1^T .
$$
Here $x$ is the four-by-four real Gram matrix of the projectors. The diagonal of $A$ is three. In a blocked word collect effects according to a ray they annihilate, assigning ties arbitrarily. Each sum $E_i$ satisfies $0\le E_i\le I-P_i$. Since $\sum_i E_i=I$, we have $\sum P_i\le3I$ and $6-\sum_{j\ne i} X_{ij}\ge0$.

By the [purity and triple lemmas](../../round51/geometry/PROOF.md#the-word-test), a blocked word has
$$
 \min_{q\ge0,\ \mathbf1^T q=1} q^TAq\le0.
$$
A triple with minimum at most zero satisfies $a+b+c+2\sqrt{abc}\le1$ for its squared overlaps $a,b,c$. Put a word with any such inequality in a **triple branch**, choosing one qualifying triple and renaming it $012$. Let $C_i=3-\sum X_{jk}$ over edges of the triple omitting $i$. Write
$$
 T_i=9\operatorname{Re}\operatorname{tr}(P_jP_kP_l),\qquad
 W_{ij}=27\operatorname{Re}\operatorname{tr}(P_iP_kP_jP_l)
$$
for the three remaining indices or two remaining indices, respectively. $W_{ij}$ is indexed by a missing diagonal of the cycle, so $W_{ij}=W_{kl}$. On the triple branch the three expressions
$$
 C_3,\qquad 3C_3^2-4X_{01}X_{02}X_{12},\qquad 3C_3-2T_3
$$
are nonnegative, the last by the absolute value of the three-cycle. Some edge of this triple has $x_{ij}\le1/4$, by substituting $a,b,c>1/4$ in the triple inequality.

### Words with no qualifying triple

Here every nonzero nonnegative vector on the boundary of the orthant has strictly positive $A$-form. This follows from the triple lemma, enlarging any smaller support to a triple. Each principal three-by-three submatrix is positive semidefinite. Its two-by-two principal minors are nonnegative and its determinant is
$$
 108\big(4abc-(1-a-b-c)^2\big).
$$
If the sum is at most one use failure of the triple inequality. If the sum exceeds one use $\det H_{\hat i}\ge0$, which gives $a+b+c-1\le2\sqrt{abc}$.

Let $q$ minimize the form on the simplex. Then $q>0$, $Aq=\mu\mathbf1$, $\mu\le0$. The form is nonnegative on $\mathbf1^\perp$ since $x$ is a Gram matrix. A nonzero null direction there would keep the minimum unchanged out to the boundary, which is impossible. Thus the restriction is positive definite. With $J=\operatorname{adj}A$ we obtain
$$
 -\det A\ge0,\qquad J_{ii}\ge0,\qquad J_{ij}\ge0,\qquad
 \sum_j J_{ji}-2J_{ii}\ge0.
$$

For the off-diagonal sign, if $\mu=0$ then $J$ is a positive multiple of $qq^T$. Otherwise $A$ has three positive and one negative eigenvalue by splitting along $q$ and $\mathbf1^\perp$. For $v=Je_i$, $v^TAv=(\det A)J_{ii}\le0$ and $q^TAv=(\det A)q_i<0$. The segment from $q$ to $v$ has nonpositive form by expansion and cannot meet the origin because its pairing with $q$ is negative. Its first exit from the positive orthant would contradict boundary positivity. Finally $AJ=(\det A)I$ and $A_{ij}\ge-3$ give $3J_{ii}\le3\sum_{j\ne i}J_{ji}$. These arguments include the singular case.

## Matrices used in the certificates

The scalar and matrix factors in [verify.py](verify.py) have the following meanings. A scalar is treated as a one-by-one matrix.

| Code | Nonnegative scalar or positive semidefinite matrix |
|---|---|
| A, X | $1,\ X_{ij}$ |
| S, T | $6-\sum_{j\ne i}X_{ij},\ R_i=3C_i+2T_i=9\det H_{\hat i}$ |
| B, M, G, N, F | On the no-triple branch only, the principal triple of $A$, $-\det A$, $J_{ii}$, $J_{ij}$ and $\sum_j J_{ji}-2J_{ii}$ |
| C, D, K | On a triple branch only, the three displayed expressions for $012$ |
| P, p | $27$ times the real Gram matrix of the four complex numbers below, or its first three rows and columns |
| J | $27$ times the real part of $B^*(\operatorname{adj}H)_{\{i,j\},\{i,j\}}B$, with $B=\operatorname{diag}(1,H_{ji})$ |

The four numbers are
$$
 H_{ij},\quad H_{ik}H_{kj},\quad H_{il}H_{lj},\quad H_{ik}H_{kl}H_{lj}.
$$
For the last row $\operatorname{adj}H$ is positive semidefinite, by continuity from positive definite matrices. The dimension also gives the identity
$$
 27\det H=27-9\sum X_{ij}+3\sum_{\rm opposite}X_{ij}X_{kl}
          +6\sum T_i-2\sum_{j=1}^3 W_{0j}=0 .
$$
The first sum is over all six edges and the second over the three opposite pairs. [identities.py](identities.py) checks the determinant, the triple minors and both matrix formulas by expansion in formal directed entries $H_{ij}$, with conjugation reversing each edge. It uses no numerical sample.

### Splitting by the largest squared overlap

Let $U$ be the maximum between different inputs. The intervals below use percentages. In the first interval $U\le80/100$, codes U and Y give $240-100X_{ij}$ and $X_{ij}(240-100X_{ij})$. Take all four choices independently.

For $80\le100U\le90$ or $90\le100U\le96$, fix answers achieving the maximum at inputs 0 and 1. Draw the answers at 2 and 3 independently. Call the current label of the fixed pair $e$ and set $p=X_e$. For interval $[l,h]$, both $L=100p-3l$ and $V=3h-100p$ are nonnegative. Prefixes + and − multiply factors by $L$ and $V$, respectively. Codes o and u give $L$ and $L(3-p)$. U gives $p-X_{ij}$ on a different edge, or $100(3-p)$ on $e$. Y gives $100X_{ij}(3-X_{ij})$.

For the last interval $U\ge96/100$ use the [two-free-input proof](../../round51/pair/PROOF.md). Its midpoint direction $v$ satisfies $v^*Gv\ge(1-r)/3$ for $r=1/8\,000\,000$. With $a=27/200$, $b=15/14$ and $k=a(b-1)/(b-a)$ the checker verifies $((1-k)/(1+k))^2\le96/100$. The quadratic
$$
 (2-a)^2t^2+(2-b)^2/2-(at+b)^2
$$
has positive value and derivative at $t=(1-r)/(2+r)$ and positive leading coefficient. This contradicts the necessary pair inequality with $t=v^*Gv/(1-v^*Gv)$. This is the last part of the proof, independent of the polynomial certificates.

## What the integer calculation proves

Start with the independent draws above. In the first interval use the sum over all 24 permutations of labels. In either interval with a fixed pair use the sum over the four permutations preserving the set $\{0,1\}$. Write $\mathcal S$ for the corresponding sum on polynomials. The normalizing polynomial is
$$
 g=\mathcal S(y_{01}^2)=4\sum_{i<j}y_{ij}^2
$$
in the first interval, and $g=\mathcal S(1)=4$ with a fixed pair. We will show that $\mathbb E g$ cannot be positive.

For each sampled word make the following branch choice before computing the certificate.

* Branch 0 has no qualifying triple. Average its labels over the whole applicable group.
* In the first interval a qualifying triple gives branch 1. Move that triple to $012$ and average under permutations fixing 3.
* With a fixed pair, if a chosen triple omits a free input, use branch 1. Swap the free inputs if needed to put the omission at 3. If it omits a fixed input, use branch 2. Exchange the pairs by $(0\,2)(1\,3)$, putting the fixed inputs at $23$, and arrange the omission at 3. In branches 1 and 2 average over swapping 0 and 1.

The checker collects monomials under exactly these averages. It adds every polynomial $\mathcal S(f)$ to every branch, with the pair exchange applied on branch 2. Thus the expected value of that contribution over the original draws is $\mathbb E\mathcal S(f)$ even when the branch depends on every outcome. No independence is used inside a branch. Each branch has its own sum $F$ of forms $v^T Qv$ from the table, hence $F\ge0$.

### Integrating one input

Let $r=\|3G-I\|_{\rm op}$ and let $D=3G-I$. Consider a monomial $m$ in $y$ on the three labels other than $i$. The label $i$ is 0 without a fixed pair, or 3 with a fixed pair. The following polynomials $f$ have conditional expectations, after integrating input $i$, bounded in absolute value as shown.

| Code | $f$ | Conditional mean | Bound |
|---|---|---|---|
| y | $y_{ij}$ | $\operatorname{tr}(DP_j)$ | $r$ |
| t | $T_l-X_{jk}$ | $3\operatorname{Re}\operatorname{tr}(DP_jP_k)$ | $3r$ |
| w | $W_{ij}-T_i$ | $9\operatorname{Re}\operatorname{tr}(DP_kP_jP_l)$ | $9r$ |

Here $i,j,k,l$ are different. The bounds follow from unit representatives and submultiplicativity of scalar overlaps. They also hold after applying any permutation in the relevant sum. In particular, with a fixed pair the integrated label is always one of the two random inputs.

In the first interval, for a monomial of degree $d\ge2$ one has $\mathcal S(|m|)\le2^{d-2}g$. Keep two factors, use $|ab|\le(a^2+b^2)/2$, and bound each remaining factor by two. With a fixed pair $\mathcal S(|m|)\le2^d g$ for all degrees. These give a cost $C$ by summing the appropriate powers of two times $1,3,9$ from the table and the absolute coefficient of each contraction. Their combined contribution in expectation is bounded above by $rC\,\mathbb E g$.

In the first interval the only lower-degree contractions used are $y_{ij}$ and $y_{ij}$ times one other edge. Each has nonnegative expectation. For a single edge this is $3\operatorname{tr}(G^2)-1$, for disjoint edges it is the square of that value, and for incident edges it is the expected square of the conditional mean at the common vertex. The checker requires nonpositive coefficients. It reads the final linear coefficient from branch 0 and subtracts that multiple of the symmetric single edge in both branches, multiplying the identity by 24 to keep integer coefficients.

### Residual check

The data describe an expansion
$$
 F+\lambda g=\sum a\,\mathcal S(mf)+\text{multiples of }27\det H+R
$$
in each branch after averaging, with the same contraction terms on every branch. For a monomial of $R$ use weight $w$ equal to the product of 2 per $y$, 9 per $T$ and 27 per $W$. In either fixed-pair interval its absolute value is at most $wg/4$. In the first interval the checker requires at least two $y$ factors in every surviving branch-0 monomial, so it is at most $wg/16$. In branch 1 of this interval at least one $|y|\ge1/4$, hence $g\ge1/4$ and the bound is $4wg$. Summing the resulting absolute coefficient bounds over all branches gives $|R|\le Bg$. Permutation averages preserve $g$.

All recorded integers, including the scale of the margin, are used directly. The field `den` records the common scale used when generating the vectors and is unnecessary for the inequality. The checker establishes
$$
 0\le\mathbb EF\le(-\lambda+B+rC)\,\mathbb E g,
 \qquad \lambda-B>C/8\,000\,000.
$$
The integer column below rounds the ratio $C/(\lambda-B)$ strictly upward. The other column is a strict upper bound on $10^6 B/\lambda$.

| $100U$ | Polynomial vectors | $10^6 B/\lambda$ below | $C/(\lambda-B)$ below |
|---|---:|---:|---:|
| 0 to 80 | 228 | 6 | 206,437 |
| 80 to 90 | 5,016 | 1,307 | 1,952,440 |
| 90 to 96 | 5,016 | 21,458 | 7,298,820 |

This rules out both fixed-pair intervals. In the first interval $\mathbb E g=0$, so all cross overlaps equal $1/3$ because every retained outcome has positive mass. Averaging a pair gives $\operatorname{tr}G^2=1/3$, forcing $G=I/3$. The [basis recovery and forced measurements](../../round51/geometry/PROOF.md#recovering-the-measurements) then apply. In particular, the twelve different required POVMs follow from the 72 nonsingular words, and these twelve suffice for all 81 words.

## Reproducibility

Run `sh round57/verify_all.sh` from the project directory. The certificate checker uses integer arithmetic and rational comparisons with the Python standard library. The final basis check runs the Round 51 Eisenstein-integer enumeration.

Each compressed JSON file has `forms` entries $[b,\mathrm{code},p,\mathrm{terms}]$. The index $b$ selects the branch and $p$ orders the four labels in the formula. A term $[i,m,u]$ adds the monomial $m$ times row $u$ to row $i$ of a polynomial matrix. Each column of that matrix is one vector $v$ for the indicated factor. The digits 0 through 5 in $m$ denote the edges $01,02,03,12,13,23$. The field `eq` lists the contractions or local determinant multipliers with signed coefficients. The checker expands the whole identity independently of the search.

The search used a semidefinite relaxation with real cycle variables. It kept monomials through degree eight in the first interval and five in the other two, counting a phase variable as degree two and using at most one phase per monomial. The positive semidefinite matrices were factored, converted to integer vectors and checked as above. Strict residual bounds replace any reliance on floating-point feasibility or optimality.

