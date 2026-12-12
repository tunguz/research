# A purity bound and a plane obstruction

Consider four independent finite lists of unit vectors in $\mathbb C^3$ with common mean projector $G$ of trace one. Retain only positive masses. Write $P_i$ for the rank-one projector selected from list $i$. A word is blocked if some POVM has each of its effects annihilating at least one of the four selected vectors. The choice of POVM may depend on the word.

**Purity theorem.** If all words are blocked, then
$$
 u=3\operatorname{tr}G^2-1<489/10000<1/20 .
$$
The integer proof below uses no initial spectral restriction. In particular it gives $\operatorname{tr}G^2<7/20$.

**Plane theorem.** Fix any two answers from different inputs. Consider a family of blocking POVMs that covers all their completions by the other two lists. The ranges of all effects that annihilate at least one of the two fixed vectors must together span three dimensions.

To apply the statements to a game, pass to any pure vector in the support of the state and refine to rank-one effects on both sides. A positive joint effect with zero expectation annihilates the whole support. A positive refined response for the pure vector descends to an allowed response in the original game. The normalized conditional states on Bob give Alice's four lists with common mean Bob's reduced state $G$. This uses Born weights. Blocking a word means all Bob answers at some input are forbidden by at least one of the four choices. A word never blocked gives a classical response. The purity bound itself rules out rank at most two by Cauchy–Schwarz. At full Schmidt rank, the antilinear map to conditional vectors is invertible. Thus rays, distinctness and linear span behave as required. The purity inequality applies to the pure vectors separately.

## From purity to spanning

Suppose that the specified effects have ranges in a plane. Let $p$ be a unit normal to that plane and $P=pp^*$. Every completion by free unit rays $r,s$ is then excludable using just the three vectors $p,r,s$. Indeed, each effect used on a fixed answer annihilates $p$ and all others annihilate $r$ or $s$. This argument permits a normal that occurs in no list.

Write $x=|p^*r|^2$, $z=|p^*s|^2$ and $w=|r^*s|^2$. For an excludable triple,
$$
 x+z+w+2\sqrt{xzw}\le1 .
$$
One proof groups the excluding effects into three matrices, each annihilating its corresponding vector. Compress by the matrix of the three unit representatives. Each summand is positive semidefinite and supported on at most two indices. Each off-diagonal of the sum comes from at most one summand. Negating each off-diagonal modulus in its summand preserves positivity. The determinant of the sum gives the inequality.

Let $M$ be the maximum of the squared overlaps with $p$ in the two free lists. Interchange the lists if needed and take an answer $r$ attaining $M$. Write $R=rr^*$, $g=\operatorname{tr}(GP)$ and $h=\operatorname{tr}(GR)$. We have $M\ge g>0$ by full rank. Average the triple inequality over $s$ with $r$ fixed. Dropping its square root gives
$$ M+g+h\le1. $$
For any real $a$, Cauchy–Schwarz on the traceless parts of $G$ and $aP+R$ gives
$$
 3(ag+h)\ge a+1-\sqrt{u\,[3(a^2+1+2aM)-(a+1)^2]} .
$$
If $M\ge1/2$, substitute $a=1$ to get $3M-1\le\sqrt{u(2+6M)}$. This contradicts $u<1/20$ because
$$
 20(3M-1)^2-(2+6M)=(2M-1)(90M-18)\ge0 .
$$

For $M<1/2$ use the full triple inequality. Completing the square gives
$$
 \sqrt w+\sqrt{Mz}\le\sqrt{(1-M)(1-z)} .
$$
Rearranging the resulting bound on $w$ and using $0\le z\le M$ yields
$$
 1\ge M+z+w-2Mz+2\sqrt{M(1-M)z(1-z)}
 \ge M+(3-4M)z+w.
$$
Here $M(1-z)\ge(1-M)z$. Average over $s$ and apply the same trace estimate with $a=3-4M$. The bracket in that estimate is $(1-M)(14-8M)$. It follows that
$$
 1-M\le \sqrt{u(1-M)(14-8M)},\qquad
 u\ge\frac{1-M}{14-8M}\ge\frac1{20}.
$$
The last comparison uses $20(1-M)-(14-8M)=6(1-2M)$. This is the other contradiction. The checker verifies the scalar polynomial identities exactly.

If the two fixed directions coincide, every effect they hit lies in their common orthogonal plane. This proves the prohibition of repetitions. If an answer hits no slot, pair it with any answer at another input to get a plane. Pairing two degree-one answers or a degree-one answer and another answer hitting its sole neighbor also gives a plane.

These consequences also constrain the original effects. If two nonzero effects at different inputs have a common unit vector $v$ in their ranges, subtract $\epsilon vv^*$ from each, taking $\epsilon$ positive and smaller than both least positive eigenvalues. This refines both with the same rank-one answer, which is impossible. In dimension three, a rank-three range meets every nonzero range and two rank-two ranges always meet. Hence at most one input on that side can contain any rank-two effect and no effect there has rank three. At 4×4 the argument works in both directions.

In fact a mixed state of rank greater than one is impossible here. Every nonzero vector in its support would have full Schmidt rank. For two independent coefficient matrices $B,C$ of support vectors, both invertible, $\det(B+tC)$ is a cubic with nonzero leading coefficient. A complex root gives a nonzero singular vector in the support, a contradiction.

## The spectral certificate

Use the [four-input word inequalities](../../round57/four/PROOF.md#word-inequalities). Here are the definitions and the hypotheses needed in this replay. For the unit Gram matrix $H$ set $x_{ij}=|H_{ij}|^2$, $X_{ij}=3x_{ij}$, $y_{ij}=X_{ij}-1$ for different labels. For $\{i,j,k,l\}=\{0,1,2,3\}$ set
$$
 T_i=9\operatorname{Re}\operatorname{tr} P_jP_kP_l,\quad
 W_{ij}=27\operatorname{Re}\operatorname{tr} P_iP_kP_jP_l,\quad
 C_i=3-\sum_{a<b,\ a,b\ne i}X_{ab},\quad R_i=3C_i+2T_i .
$$
Products in traces are ordered. The cycle $W_{ij}=W_{kl}$ omits diagonals $ij$ and $kl$.

Use branch zero if no triple satisfies the triple inequality. Otherwise choose any qualifying triple and move it to labels $012$ for branch one. With $A_{ij}=6x_{ij}-3$ including $A_{ii}=3$ and $J=\operatorname{adj}A$, the [word proof](../../round57/four/PROOF.md#words-with-no-qualifying-triple) shows that on branch zero the principal triples of $A$ are positive semidefinite, $-\det A\ge0$, all entries of $J$ are nonnegative and $\sum_jJ_{ji}-2J_{ii}\ge0$. The proof uses the minimum-purity criterion on one word. On branch one we have $3C_3^2-4X_{01}X_{02}X_{12}\ge0$ and $3C_3-2T_3\ge0$.

The local factors of [verify.py](verify.py) are exactly the [Round 57 matrices](../../round57/four/PROOF.md#matrices-used-in-the-certificates), with $U=1$ as the trivial bound on squared overlaps and one extra factor labelled `3`. For this last factor let $S=\sum P_i$. Group the blocking effects by which ray they annihilate, assigning ties arbitrarily. Each group sums to at most $I-P_i$, giving $S\le3I$. Thus
$$
 9\det(3I-S)=81-9\sum_{i<j}X_{ij}-\sum_i R_i\ge0 .
$$
Indeed $\operatorname{tr}S=4$, its second elementary symmetric function is $6-\sum x_{ij}$ over the six edges, and its determinant is the sum of the four principal triple Gram determinants $R_i/9$. The checker also uses $27\det H=0$. The companion [identities.py](identities.py) expands the cycle, path and cofactor identities formally.

### Keeping the marginal in the calculation

Let $D=3G-I$ and $L_i=3P_i$. The inner product of two complex matrices is the real part of the trace of the first adjoint times the second. Use the empty product $I$. The trace routine reduces words in the $L_i$ by cyclicity, $L_i^2=3L_i$ and $L_iL_jL_i=3X_{ij} L_i$. The real part of each remaining trace of length two, three or four with distinct letters is $3X$, $3T$ or $3W$, in the indicated order.

The global terms are sums of squared norms **in expectation**. There are three constructions. All use independent draws before making any branch choices.

* `A` uses matrix products of $L_1,L_2,L_3$ times real polynomials on these three labels, together with the matrix $D$ times polynomials in $y_{12}$ only. For a cross term containing one $D$, use $L_0-I$ under expectation. For two occurrences use $\operatorname{tr}D^2=3u=3\mathbb E y_{03}$, since the remaining multipliers involve only 1 and 2.
* `B` uses real scalar polynomials in $y_{12}$ multiplying either one or $\operatorname{tr}(DP_i)$ for $i=1,2$. In the two factors of each product use respectively $y_{i0}$ and $y_{i3}$ for these traces, integrating two independent unused labels. A common nonnegative multiplier can be $1$, $X_{12}$, $100(3-X_{12})$ or $100X_{12}(3-X_{12})$.
* `pairs` uses matrix products in $L_1,L_2,D$ with at most one $D$ per product, again with polynomial coefficients on 12 and the same allowed common multipliers. A digit 0 in these products denotes $D$. Replace it in the first product by $L_0-I$ and in the second by $L_3-I$ under expectation. Reversal gives the adjoint.

The use of different unused labels is essential. For instance, the two trace replacements in `B` multiply conditional expectations, which would generally fail if the same sample were used twice.

### Integer comparison

Let $\mathcal S$ denote summation over the 24 permutations of the four labels. Average local terms within branch zero over all 24 permutations, and within branch one over the six fixing 3 after moving the chosen triple to $012$. These operations preserve local nonnegativity. Terms of the form $\mathcal S(f)$ are unchanged by either averaging or relabeling, even if the branch depends on the full word. Consequently their expectations use the original independent sampling identities.

The archive [purity.json.gz](purity.json.gz) contains polynomial vectors with integer coefficients. For each local matrix $F$, a column $v$ contributes $v^T F v$. For each global entry the columns form the squared norms just described. Write $A_b$ for the resulting local sum and $B$ for the sum of the expanded global expressions. The checker collects coefficients of
$$
 A_b+\mathcal S(B)+d^2\mathcal S(y_{01})-\mu\mathcal S(1)
       -Z_b(27\det H)
$$
under the appropriate branch average. Here $d$ is the positive scale, $\mu$ the integer constant and $Z_b$ the recorded determinant multiplier. The coefficient residual in either branch has absolute value bounded by $E$, the larger of the two sums of absolute coefficients weighted by 2 per $y$, 9 per $T$ and 27 per $W$. These bounds follow directly from unit representatives.

Taking expectations gives $24d^2 u\le24\mu+E$. With 198 squares the exact comparison yields
$$
 u\le\frac{24\mu+E}{24d^2}<\frac{489}{10000}.
$$
The normalized residual $E/(24d^2)$ is below $4222/10^9$. This bound uses no test of floating-point solver success. Discovery used a degree-eight moment relaxation, low-rank truncation and a least-squares refinement. Only the integer columns and the residual inequality enter the replay.
