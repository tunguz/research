# Two four-outcome inputs and the common Gram matrix

Suppose there is a 4×4 two-qutrit strategy without a deterministic response. By [Round 60](../../round60/four/PROOF.md) and [Round 61](../../round61/slots/FILTER.md) the shared state is pure and full Schmidt rank and every nonzero effect is rank one. Merge parallel terms within an input. No direction repeats across inputs on a side. In this note a **slot** is a remaining answer and a **hit** is a zero joint probability. The results apply with either party in the role of Bob.

Take two Bob inputs with four slots apiece.

1. **Any four distinct Alice answers, even from different inputs, together hit at most 13 of the 32 pairs with these eight slots.** In particular, in the array of 4×4 probability blocks the blocks with seven or more zeros form a partial matching of inputs. A block with eight zeros leaves at most five in any other block sharing its row or column input, and a block with nine leaves at most four.
2. **At most seven Alice answers can each hit three or more of those eight slots.** If there are seven, exactly one of the two inputs has a unit-weight effect and receives a forced reply. In this equality case, a common unitary change of basis makes the two physical Bob measurements real. Every steered Alice ray hitting at least two of these slots is real in that same basis.
3. The [quantitative result below](#a-lower-bound-on-the-fourth-effect) also forces at least one measurement per party away from the three-outcome limit, even if the weights are unknown.

## Four answers and eight slots

Use the [joint amplitude table](../../round61/joint/PROOF.md) with entries $K_{ij}=\sqrt{t_i s_j}\,a_i^*G^{1/2}b_j$. The weights are positive. For any Alice answers $i,k$, summing $K_{ij}\overline{K_{kj}}$ over each Bob input gives the same number $\sqrt{t_i t_k}\,a_i^*G a_k$. Thus two answers cannot have no common compatible slot at one input and exactly one at another.

For each Bob slot $j$ let $d_j$ count hits from the four selected Alice answers. Two Alice answers have at most one common hit anywhere by invertibility and distinctness, as their steered rays determine a plane. Thus
$$
 \sum_j d_j\le 8+\sum_j\binom{d_j}{2}\le14 .
$$
Equality requires every slot to be hit once or twice, with the six double hits using all six pairs of the four answers. The two remaining slots are single hits. The [enumerator](incidence.py) puts two, three or four of the six pairs at the first input and tries all labels for the two remaining hits. Among the 800 cases, 744 give a reply to each answer at each input. Each of these has a pair violating the Gram condition above.

## Seven or eight answers with at least three hits

Regard the eight physical Bob rays as points in the complex projective plane. Each Alice answer specifies a projective line, the rays perpendicular to its steered vector. These lines are distinct. Select three of its points for each line with at least three hits. No pair of points occurs in two selected triples. Each point therefore belongs to at most three triples, and there are at most eight triples.

For seven or eight triples, the following list is complete up to relabeling. Triples encode collinearity and do not assert absence of additional points on the same line.

| Case | Triples |
|---|---|
| A | 012 034 135 245 236 146 056 |
| B | 012 034 135 245 236 146 057 |
| C | 012 034 135 245 236 147 067 |
| D | 012 034 135 236 456 147 257 |
| E | 012 034 135 236 456 147 257 067 |

Two triples must intersect, so normalize them to 012 and 034. [incidence.py](incidence.py) exhausts all remaining choices under the pair condition. Relabeling the five displayed diagrams covers respectively 6, 114, 216, 144 and 24 normalized systems without overlap.

Since the two initial lines are distinct, points 0, 1 and 3 are independent. An invertible complex matrix $L$ and individual rescalings put the first six points at
$$
 p_0=(1,0,0),\quad p_1=(0,1,0),\quad p_2=(1,1,0),\quad
 p_3=(0,0,1),\quad p_4=(1,0,1),\quad p_5=(0,1,t).
$$
Here $t\ne0$. Line 236 gives $p_6=(1,1,r)$. When 147 occurs take $p_7=(1,s,1)$. These charts use distinctness from the coordinate points. In A, B and C, line 245 forces $t=-1$. In A and B, line 146 gives $r=1$. Case A would also require $r=t$ by 056, an impossibility.

The crucial simultaneous constraint is
$$
 \sum_{i=0}^7 c_i p_i p_i^*=0,\qquad c_i\in\mathbb R\setminus\{0\}.
$$
Subtract the two positive resolutions of identity after conjugating each by $L$ and absorbing the squared moduli of the rescalings into the coefficients. In B only point 7 could still be nonreal, so its projector has zero imaginary part and that ray is real. In C, D and E the possible imaginary parts of $p_i p_i^*$ for $i=5,6,7$ are scalar multiples of three linearly independent real skew matrices. Indeed on taking the entries with indices $(1,2),(0,2),(0,1)$ in zero-based coordinates, the vectors up to overall sign are
$$
 \operatorname{Im}(t)(1,0,0),\quad
 \operatorname{Im}(r)(1,1,0),\quad
 \operatorname{Im}(s)(-1,0,1).
$$
Thus all three parameters are real. In E the extra equations 456, 257 and 067 require $r=1+t$, $s=1+1/t$ and $rs=1$. They imply $t^2+t+1=0$, impossible over the reals. This eliminates eight triples.

When seven survive, the projective reduction has made each projector real. Applying $L$ to either physical resolution of identity shows $LL^*$ is real and positive definite. The unitary $(LL^*)^{-1/2}L$ therefore makes every original projector real. In this basis a steered ray perpendicular to two of the points is the unique normal to a real plane, hence real up to phase.

### Exactly one unit effect and one forced reply at equality

In the seven-line case **exactly one of the two Bob inputs has a unit-weight effect, and there is exactly one directed forced reply into these two inputs**. In particular two inputs that both have unit effects, or both lack unit effects, admit at most six opposite answers hitting three or more slots. The pairs admitting seven form a bipartite graph, so among four inputs at most four of the six pairs can reach seven. The sum of the six counts is therefore at most 40, counting an answer once per pair where it qualifies. The [conjugation argument](../geometry/PAIRS.md) improves this upper bound to **39**.

Here is the additional positivity check. Retain points 0 through 5 as above. In the three real diagrams take the representatives below, with a real nonzero parameter $a$. We rescale point 7 in C and D to clear a denominator.

| Diagram | $t$ | $p_6$ | $p_7$ |
|---|---:|---|---|
| B | $-1$ | $(1,1,1)$ | $(1,a,-a)$ |
| C | $-1$ | $(1,1,a)$ | $(a,1,a)$ |
| D | $a$ | $(1,1,1+a)$ | $(a,1+a,a)$ |

In B use 057 and distinctness from point 5. In C use 067. In D use 456 and 257. The first six real outer products are independent since the three off-diagonal coordinates occur individually on 2, 4 and 5, and the three coordinate projectors are independent. Two vectors $l,r$ span the real relations among all eight outer products. For the first six entries take respectively $F(p_6),F(p_7)$ with
$$
 F(x,y,z)=\big(tx(y+z-x),\ y(tx+z-ty),\ -txy,\ tz(x+ty-z),\ -txz,\ -yz\big).
$$
Their last two entries are $(t,0)$ and $(0,t)$. The checker verifies the relations by polynomial identities. Each polynomial involved has degree at most eight and nine distinct evaluation nodes suffice.

The two groups of four must be the sign classes of some vector $l+\lambda r$ with no zero entries, up to exchanging labels. Indeed the relation from positive weights has nonzero coefficient at point 6. For fixed $a$ the possible signs are constant between successive roots $-l_i/r_i$ with $r_i\ne0$. The ordering of these roots, including coincidences and zero coefficients of either vector, is determined by the signs of the two-by-two minors of $[l,r]$, using the last two rows and the sign of $t$. Collinearity is determined by three-point determinants. The checker verifies that these minors and determinants are constant multiples of products of
$$
 a,\qquad a-1,\qquad a+1,\qquad a^2+a+1
$$
by matching polynomials of degree at most eight at nine rational nodes. Therefore it suffices to sample each open interval cut by $-1,0,1$ and check the two permitted boundary values $-1,1$. For every split into four positive and four negative entries the checker finds **exactly one** collinear triple internal to a sign class, and this triple belongs to the selected seven. All other internal triples span.

Positive completeness makes the exceptional fourth ray perpendicular to the internal triple and gives it unit weight. Conversely, a unit-weight ray requires the complementary three to lie in its perpendicular plane. The selected line through that triple gives an answer with the exceptional ray as its sole compatible reply. No second such answer can exist by distinctness of the steered rays, and the other group has no internal triple.

## A lower bound on the fourth effect

Assume now that both players have four slots per input. On either side, there is an input whose **four physical effect traces all exceed $9/4003$**. In fact the same conclusion about some opposite input holds for a four-input party facing any finite number of four-slot measurements. A version for larger measurements is given below.

Use [Round 61's sampling convention](../../round61/selection/PROOF.md). Independently draw one answer per Alice input with its actual Born probability. A word is blocked if at some Bob input every slot is hit by at least one of these four answers. A failure of deterministic response requires all words to be blocked. Write $x,y,z$ for the three squared overlaps of the normalized steered rays in a triple. Say a word passes at $h=1+\delta$ when every triple satisfies
$$
 h(x+y+z)+2\sqrt{xyz}>h^3. \tag{1}
$$
In particular $x+y+z+2\sqrt{xyz}>h^2$. The following bounds use $u=3\operatorname{tr}G^2-1<141/8000$ from [Round 60](../../round60/stronger/PROOF.md).

| $h$ | Passing probability for $0\le u\le 1/100$ | Passing probability for $1/100\le u\le141/8000$ |
|---|---:|---:|
| $2001/2000$ | $>57/1000$ | $>69/1000$ |
| $2003/2000$ | $>11/2000$ | $>13/1000$ |

### Polynomial comparison

[robust.py](robust.py) is an integer replay of four new archives using the [Round 61 comparison](../../round61/selection/PROOF.md#integer-probability-comparison). In branch 0 all triples pass (1). This implies failure of the ordinary triple test for all triples, so the same branch-0 factors apply. In branch 1 distinguish a triple failing (1). On this triple set $X_i$ equal to three times each squared overlap and $T$ equal to nine times the real cyclic product. For $h=a/d$ replace the three local multipliers C, D and K by
$$
 C'=3a^2-d^2\sum_i X_i,\qquad
 D'=3a^2(C')^2-4d^6 X_1 X_2 X_3,\qquad
 K'=3a C'-2d^3 T.
$$
Failure of (1) gives $h(h^2-x-y-z)\ge2\sqrt{xyz}$, proving all three signs by squaring or bounding the real cyclic product by its modulus. No other local or averaged inequality is changed. The two branches separate the whole sample space, even if more than one triple fails.

The checker expands the squared integer forms and the determinant multipliers and bounds the absolute residual as in Round 61. In order of the table the archives are [s4](s4.json.gz), [s5](s5.json.gz), [s8](s8.json.gz), [s9](s9.json.gz) with 385, 1,284, 1,815 and 1,701 squares. Each normalized residual is below $10^{-7}$. At the first threshold the sum of products of the physical weights over passing words exceeds three. Indeed each blocked word has probability below the product of its four weights times $(0.365)^4$ or $(0.375)^4$ on the respective intervals by the [trace bound](../../round61/selection/PROOF.md#from-probability-to-a-sum-over-the-physical-effects). Thus at least four distinct words pass at the first threshold.

### Dropping effects from a blocker

For a passing word take any blocking measurement. Retain any three effects, or three sums of effects, each annihilating one of the four rays. Let $R$ sum all omitted effects. We prove
$$
 \|R\|_{\rm op}>\frac{3\delta}{2+\delta}. \tag{2}
$$
Take a triple of positions containing the positions used by the three retained effects, adding arbitrary positions if necessary. Let $V$ have the three corresponding steered unit vectors as columns, $H=V^*V$ and $Z=V^* R V$. For a positive semidefinite matrix $B$ let $C(B)$ keep the diagonal and replace every off-diagonal entry by minus its absolute value. Then $C(H-Z)$ is positive semidefinite. To see this, each of the three retained terms compressed by $V$ misses a row and column, so it remains positive semidefinite under this replacement. Sum these comparisons and use the triangle inequality on nonnegative vectors. Nonpositive off-diagonal entries make absolute values of test vectors sufficient.

Write $-d_0$ for the least eigenvalue of $C(H)$. The determinant of $C(H)+\delta I$ is $h^3-h(x+y+z)-2\sqrt{xyz}<0$, hence $d_0>\delta$. Take a nonnegative unit eigenvector $b$ for that least eigenvalue. Entrywise comparison gives $\lambda_{\max}(H)\le 2+d_0$, since the entrywise absolute value of $H$ is $2I-C(H)$. Also
$$
 -d_0=b^T C(H)b\ge b^T C(Z)b .
$$
Write the right side as $\operatorname{tr}(WZ)$ with $W_{ii}=b_i^2$ and $W_{ij}=-b_i b_j Z_{ij}/|Z_{ij}|$ for $i\ne j$, taking arbitrary conjugate phases on zero entries. Every principal two-by-two block of $W$ is positive semidefinite, so at most one eigenvalue is negative. On any unit vector $v$ its quadratic form is at least
$$
 2\sum_i b_i^2 |v_i|^2-\left(\sum_i b_i|v_i|\right)^2\ge -1/3
$$
by two applications of Cauchy–Schwarz. Since $0\preceq Z\preceq \|R\|_{\rm op} H$, we obtain
$$
 -d_0\ge -\|R\|_{\rm op}(2+d_0)/3 .
$$
This proves (2). For four slots omit each one in turn. With $h=2003/2000$, all four weights exceed $9/4003$ at every blocker of a passing word. With more slots the same bound holds on the norm of the complement of any three chosen effects. At the smaller threshold the bound is $3/4001$.

### A constraint on all twelve off-diagonal entries

For four slots, every blocker of a passing word must hit each position privately, since an ordinary three-position blocker contradicts (1). Order the slots so these four zeros are diagonal. In the omitted column $j$ let $z_i$ be the square roots of the three conditional probabilities of that slot given the other three Alice answers. The rank-one comparison above gives
$$
 \delta < \left(\sum_i b_i z_i\right)^2-2\sum_i b_i^2z_i^2.
$$
For any of the three indices $i$, dropping two negative squares bounds the right side by $2b_i z_i\sum_{k\ne i} b_k z_k\le z_i\sqrt{\sum_{k\ne i}z_k^2}$. Consequently each of these probabilities exceeds $\delta^2/(2s_j)$, with $s_j\le1$ the effect trace. At the second threshold **all twelve off-diagonal conditional probabilities exceed $9/8{,}000{,}000$**. Every two unit slot directions $f_i,f_j$ also satisfy $1-|f_i^*f_j|^2>\delta^2/(2s_j^2)$ since the steered vector in position $i$ is perpendicular to $f_i$.

## Replay

Run `sh verify.sh` in this directory with Python 3.9 or newer and assertions enabled. The comparisons depend on the analytic reductions linked above. The [Round 60 replay](../../round60/stronger/replay.sh) checks the purity and C2 prerequisites.
