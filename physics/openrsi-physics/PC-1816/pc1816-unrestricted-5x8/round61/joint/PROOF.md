# One amplitude table for both players

Work in the two-qutrit, four-input setting with no deterministic response. By the [rank result](../slots/FILTER.md) every nonzero original effect has rank one. We can merge parallel effects within each input. Write $X$ and $Y$ for Alice and Bob input groups, and $i,j$ for their respective answers. Conjugate Alice's physical rays in Schmidt coordinates once. For unit physical directions $a_i,b_j$ and positive physical weights $t_i,s_j$, the simultaneous equations are
$$
 \sum_{i\in X}t_i a_i a_i^*=I,\quad
 \sum_{j\in Y}s_j b_j b_j^*=I,\quad
 K_{ij}=\sqrt{t_i s_j}\,a_i^*G^{1/2}b_j,
 \qquad G>0,\quad\operatorname{tr}G=1.
$$
Every input uses the same $G$ and all probabilities are $|K_{ij}|^2$. In particular each row has a fixed total on every opposite group, and likewise for each column.

## Exact formulation

For a proposed pattern the following matrix feasibility problem is equivalent to realization with a full Schmidt rank pure state and rank-one measurements. All specified nonzero entries must be nonzero in **one** complex matrix $K$.

1. $K$ has rank three and the prescribed zero pattern. No entire row or column vanishes.
2. $K_{:,Y}K_{:,Y}^*$ is independent of $Y$ and $K_{X,:}^*K_{X,:}$ is independent of $X$.
3. One input pair has squared Frobenius norm one.

Necessity follows from the resolution identities. Conversely factor $K=UV^*$ with both factors of column rank three. Left and right inverses in condition 2 show that $P=U_X^*U_X$ and $Q=V_Y^*V_Y$ are constant over their respective groups. Both are positive definite since summing over all groups gives the full positive definite Gram matrices. Replace $U,V$ by $UP^{-1/2},VQ^{-1/2}$ to obtain isometries on every input. Their middle factor is now $P^{1/2}Q^{1/2}$. Absorb its left and right singular vectors in the isometries. The three positive singular values have squared sum one by condition 3. Their squares form the diagonal of $G$. Every isometry row has positive squared norm by condition 1, giving the effect weights. This argument also explains why averaging or fitting unrelated states on different tables would lose a constraint.

The implementation checks necessary consequences. The unrestricted complex feasibility problem above is still open for the surviving support patterns.

## A test using only the pattern

Call a word **hard** if every choice of three of its four positions has some compatible answer on **each** opposite input, yet the full word is blocked. Calculate this on the original lists. Every word with no qualifying triple in the [probability proof](../selection/PROOF.md) is hard. In particular every blocker of a hard word needs four distinct private witnesses. The converse can fail if another measurement blocks a triple.

Let $H$ denote the hard words on one side. In an obstruction,
$$
 \sum_{w\in H}\prod_{i\in w} t_i>5,\qquad
 \sum_{w\in H}\prod_{i\in w} p_i>86/1000,
 \qquad p_i=\sum_{j\in Y}|K_{ij}|^2 .
$$
The same inequalities hold on the other side. One can eliminate the unknown physical weights from the first test. Every input vector satisfies $0<t_i\le1$, $\sum t_i=3$. Allow zero as well. The vertices of this closed polytope select three slots. Indeed a nonintegral point has at least two fractional entries and can be perturbed in both directions along their difference. Since the objective is linear in each input separately, its maximum is attained on vertices, by replacing one input at a time. Thus **a selection of three answers at each of the four inputs must contain at least six hard words**. This is a restriction on the original words. Do not recompute the blocking relation after deleting the other answers.

## Positive table control

[example.txt](example.txt) is an abstract no-signalling table in units of $1/900$. The group sizes are $(3,3,3,4)$ on both sides. A Boolean search supplied the zeros and a linear program supplied the entries. Only the rational table is used in verification.

* The table has no four-cycle of zeros. Every answer hits at least two opposing slots, and any two from distinct inputs jointly hit at least three. There are eight arrows forming a matching, all pointing into ternary inputs.
* Both parties have consistent positive marginals. Assign tentative physical weights one to the ternary slots and $3/4$ to the others. These sum to three per input, and the marginal-to-weight ratios lie between $0.270$ and $0.396$. These are scalar requirements only.
* All 108 words on each side are blocked. Four have some private blocker and two are hard. Thus qualitative existence of a hard word and the preceding support checks leave this pattern. The six-word test excludes **all probabilities with these zeros**, whatever the positive weights and shared state.
* Independently, if rows $i,k$ have a single common compatible slot $j$ in an opposing group, then the squared modulus of their Gram entry in condition 2 is $|K_{ij}|^2|K_{kj}|^2$. An empty intersection sets it to zero. On the supplied table different groups force different values on 26 row pairs and 27 column pairs. This last contradiction concerns these particular probabilities.

Run `python3 -B verify.py` here. The functions `groups`, `words`, `max_on_triples` and `gram_conflicts` also accept other finite list sizes, zero sets or rational tables. No output of this check can certify the existence of a quantum strategy.
