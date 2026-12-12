# A prescribed ray and three free inputs

Let $P_u=uu^*$ for a unit vector $u$ in $\mathbb C^3$. Each of three independent lists of unit vectors has a probability distribution with mean projector $G_i$ satisfying
$$
\|3G_i-I\|_{\rm op}\le\rho=1/8\,000\,000.
$$
Write $s$ for any prescribed unit vector and $e=1/50\,000\,000$.

**Theorem.** Some draw of the three lists admits no POVM with at most three effects in which every nonzero effect either annihilates a selected vector or has range projection $Q$ with $\|Qs\|\le e$.

The POVM in this statement may depend arbitrarily on the draw. We prove the negation impossible by combining two word inequalities with identities for the unconditional average.

## Reduction to two tests

For three unit vectors write $a,b,c$ for the three squared overlaps. If three positive semidefinite matrices summing to $I$ each annihilate the corresponding vector, then
$$
 a+b+c+2\sqrt{abc}\le1.
$$
Indeed their compressions by the matrix of the vectors sum to the Gram matrix. Each compression is positive semidefinite with a zero row and column. Replacing each remaining off-diagonal entry by its negative absolute value preserves positivity on the two remaining indices. Since each pair receives an off-diagonal entry from just one compression, the determinant of the new sum is exactly the claimed nonnegative difference. This also allows zero effects and dependent vectors.

Assume every draw admits the stated POVM. Assign each effect to one free label it annihilates if possible, otherwise to the unit vector $f$ obtained by normalizing $(I-Q)s$. Then $\|P_f-P_s\|=\|Qs\|\le e$ and the effect annihilates $f$. Merge effects assigned to the same free label. Pad to three positions with zero effects assigned to unused free labels. Three positions near $s$ are impossible since each pair would have squared overlap at least $1-4e^2$.

On the marked triple define
$$
 C=9(1-a-b-c),\qquad D=729[(1-a-b-c)^2-4abc].
$$
There are two possible tests per draw.

* **Branch 0.** The three free vectors have $C,D\ge0$.
* **Branch 1.** Two distinct free labels together with $s$ have $C\ge-36e$ and $D\ge-8748e$.

With one position near $s$, replacement by $s$ changes two squared overlaps by at most $e$ each. The product changes by at most $2e$. The square in $D$ decreases by at most $4e$, since the original $1-a-b-c$ lies in $[0,1]$. With two positions near $s$ and one free vector $r$, the triple inequality gives $\|P_f r\|\le2e$ and hence $\|P_s r\|\le3e$. For any other free label $t$, the squared overlaps of $t$ with $r,s$ sum to at most $\|P_s+P_r\|=1+|s^*r|$. Thus $C\ge-9(3e+9e^2)$ and $D\ge-4\cdot729\cdot9e^2$, sufficient since $e\le1/9$. No regularity of the rule assigning a test is required for finite lists.

## Integer separation

The [verifier](verify.py) reads [integer data](certificate.json.gz). Put $h_{ij}=3u_i^*u_j$, with $h_{ii}=3$. Initially $0,1,2$ are free and $3$ is fixed. For the branch calculations the tested triple is always $0,1,2$. To arrange this in branch 1, permute the free labels so that the chosen pair is $0,1$, then exchange $2,3$. A code such as `011220` means $h_{01}h_{12}h_{20}$.

1. For each block of `squares`, form polynomials with the given monomials as rows and integer coefficients as columns. Sum their squared moduli and multiply by the indicated $1,C,D$ (tags A, C, D). Every column has constant phase change under rephasing of each vector. There are 173 squares in total. On branch 1 charge $36e$ or $8748e$ times a uniform upper bound for each sum of squares with multiplier C or D. A polynomial is bounded by summing absolute coefficients times $3^{\rm degree}$, since $|h_{ij}|\le3$.
2. Subtract signed monomial multiples of the determinant of the $4\times4$ Gram matrix $h$. These vanish pointwise by dimension.
3. Subtract the **same** combination of contraction errors in both branches, with the label exchange in branch 1. For a monomial $M$ containing exactly one incoming and one outgoing edge at a free label $i$, contract $h_{ji}h_{ik}$ to $h_{jk}$, or to 3 for $j=k$. The conditional average over label $i$ before branching replaces the product by $9u_j^*G_i u_k$, within $3\rho$ of the contracted entry. Hence the expectation of the difference is bounded in modulus by $\rho 3^{\deg M-1}$. Each of the 590 entries is summed over all six free permutations and both conjugations **before** the branch choice. This makes the sum independent of how the tested pair is placed. The proof uses independence only in the unconditional average. Conditioning independently within the two branches would be invalid.
4. Average the remaining polynomial in each branch under conjugation and the permutations preserving both the free positions and the marked triple. These are all permutations of $0,1,2$ in branch 0, and just the two permutations of $0,1$ in branch 1. The contraction sum is invariant under this averaging. Bound the nonconstant part by the absolute coefficient bound above after collecting terms by orbit. A monomial key uses four bits per edge. Every product formed has degree at most 14 so addition cannot carry between edges.

If $c_b$ is the residual constant and $T_b$ its tail bound, let $A$ be the sum of the contraction bounds with $\rho$ factored out, and $B_b$ the multiplier cost with $e$ factored out. The exact integer and rational tests give
$$
 c_b+T_b+\rho A+eB_b<0\qquad(b=0,1).
$$
This contradicts the lower bound on the expected sum of squares after the same subtractions and charges. Dividing by the square of the stored common denominator for display, both $-c_b-T_b$ exceed $0.0000204$, $A<68$, $B_0=0$ and $B_1<458$. The proof uses no solver or floating-point sign decision.

## Game consequences

For a pure state with qutrit reduced state $G$ in the stated neighborhood, compress the opposite space to its Schmidt support and refine Alice's finite effects to rank one. Each input gives a list of pure steered states of mean $G$, weighted by the outcome probabilities. A Bob effect is hit when the selected state is in its kernel.

Prescribe answers on all except three Alice inputs. If all the effects hit by these answers have range projections satisfying $\|Qs\|\le e$ for the same $s$, the theorem supplies a completion. Every Bob input of at most three nonzero effects has a surviving answer, so choosing one independently at each input gives a classical response. In particular this applies when the prescribed projectors have distance at most $e$ from $P_s$. The claim descends to the original measurements by forgetting refinements.

In an obstruction the ranges hit by **every** choice on all but three inputs must therefore span the qutrit space. With five inputs no two different inputs can share a ray. Every answer must hit at least one effect since a single answer can hit only a subspace of its perpendicular plane. Two different inputs cannot both have answers whose hit ranges span only a line. If one such answer exists, each answer at every other input must hit ranges spanning its whole perpendicular plane, and that plane cannot contain the line. In particular for rank-one Bob effects at least four of the five inputs have every answer hit at least two distinct Bob rays. With six inputs no ray can occur at three inputs.

These consequences do not bound the number of Bob inputs. They require the answer bound on each Bob input, even for nonprojective strategies.
