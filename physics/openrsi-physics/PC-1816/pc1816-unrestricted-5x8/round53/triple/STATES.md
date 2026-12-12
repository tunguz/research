# Four inputs versus three answers, all states

**Theorem.** Let Alice have four inputs, arbitrary finite POVMs and local dimension at most three. Give Bob any finite number of inputs, with arbitrary local dimension and at most three nonzero effects per input. At **every shared state**, the joint support admits a deterministic response.

This applies in particular to projective Bob measurements on a qutrit. The three-outcome condition is on the original Bob effects, which can have any rank. The conclusion is independent of Bob's input count. In the original two-qutrit problem, a projective strategy beating 45 must therefore use at least five inputs on both sides. An unrestricted strategy with four inputs on Alice would need at least one Bob input with four or more nonzero effects.

The result follows from a statement entirely about four ensembles.

**Ensemble theorem.** Given any four finite lists of unit vectors in $\mathbb C^3$, each with a probability distribution and the same mean projector $G$, there is a choice of one vector from each list for which **every** triple has
$$
 a+b+c+2\sqrt{abc}>1,
$$
where $a,b,c$ are its three squared overlaps. No hypothesis on the spectrum or rank of $G$ is needed.

For the game application, make the reduction in [the shorter maximal-entanglement proof](PROOF.md#reduction-to-one-triple-in-every-word) on the support of $G$, ignoring zero-probability Alice answers. Inverses are on that support. Effects on the support summing to its identity suffice for the triple inequality. Pad the space to three dimensions for the ensemble theorem. A response for rank-one subanswers descends to the given measurements. This handles mixed and singular states as well.

## Two different averages

Suppose the ensemble theorem fails. Draw an independent word from the four lists, put a qualifying triple first, permute that triple uniformly and conjugate all four vectors with probability $1/2$. Write $E$ for expectation after these operations. Either choice of a qualifying triple works if several are available. Use the edge and polynomial convention of the [first certificate](PROOF.md#polynomial-test). In particular $q_i=\sqrt3 p_i$, $h_{ij}=q_i^*q_j$, $h_{ii}=3$, $\det h=0$, $|h_{ij}|\le3$. Its three multipliers $A,C,D$ are nonnegative pointwise on the distinguished triple.

For any function $f$ let $[f]$ be the sum over all permutations and both conjugations, with **48** terms. Then $E([f])/48$ can be computed by drawing from the original four lists in a uniformly random order, with a common optional conjugation. Conditional on the order and conjugation, the four samples are independent and every $q_i q_i^*$ has mean $3G$ (or its conjugate). Write $G$ also for the conjugated matrix in that branch. Thus the terms below using independence are always fully symmetrized. The other terms use only the 12 symmetries preserving the triple.

Put
$$
 L=3G-I,\qquad s=\operatorname{tr}L^2=9\operatorname{tr}G^2-3\in[0,6],\qquad
 t=\operatorname{tr}L^3 .
$$
For a traceless Hermitian three-by-three matrix, $|t|\le s\sqrt{s/6}$. For example the discriminant of its characteristic polynomial $z^3-sz/2-t/3$ is $s^3/2-3t^2\ge0$ since the roots are real. Both traces are unchanged by conjugation.

## Nonnegative forms used in the certificates

The following describes every row accepted in [states.py](states.py). Each file has rational endpoints $l\le s\le b$. Coefficients of the polynomial rows are integers. The sign of the resulting expectation is what matters. All computations up through the sign check use integers and rational numbers.

### Rows A, C and D

Each row is a sum of monomials $f(h)$. Take $E(A|f|^2)$, $E(C|f|^2)$ or $E(D|f|^2)$, respectively. No full symmetrization is used. The determinant terms also use only $E$ and can have arbitrary real coefficients.

### Conditional rows B, V and R

Using the first three positions, form a sum $F$ of edge monomials times, respectively, a scalar one, a vector $q_i$, or a matrix $q_iq_j^*$. The file index 3 represents an absent vector here. In each term the ket and bra at position 2 occur equally, either once each or not at all. Thus it is affine in $q_2 q_2^*$. Write $F'$ for the identical expression with position 2 changed to 3. Use
$$
 E\big([\langle F,F'\rangle]\big)\ge0 .
$$
In each original ordering, fix the first two draws. The other two are independent, and $F,F'$ have the same conditional mean. The expected inner product is its squared norm. For matrices the inner product is $\operatorname{tr}(F^* F')$. The verifier explicitly checks positions and occurrences before multiplying.

### Matrix rows F

A row encodes two functions of positions 0 through 2 only. Entries with vector indices $i,j<3$ are an edge monomial times $q_i q_j^*$, summed into $Y$. An entry with indices $3,3$ contributes its monomial to a scalar $u$. Set $Y_0=Y-I\operatorname{tr}(Y)/3$. Then
$$
 3\|Y_0+uL\|_F^2+3(b-s)|u|^2\ge0.
$$
Expand before averaging. The first term in the expansion involving only $Y$ is $3\operatorname{tr}(Y^*Y)-|\operatorname{tr}Y|^2$. The quadratic term in $u$ after both summands is $3b|u|^2$. In the cross terms, replace $L$ by $q_3q_3^*-I$ using the unused independent draw. Explicitly, the fully symmetrized expectation of
$$
 3\operatorname{tr}(Y^*Y)-|\operatorname{tr}Y|^2+3b|u|^2
   +6\Re\left(u\operatorname{tr}(Y^*(q_3q_3^*-I))\right)
$$
is nonnegative. No pointwise positivity is claimed after this replacement.

### Scalar and spectral rows

Let $U=h_{01}h_{10}$, $V=h_{23}h_{32}$, $W=h_{01}h_{12}h_{20}$. In each original ordering
$$
 \mathbb E(U-3)=\mathbb E(V-3)=s,\qquad
 \mathbb E((U-3)(V-3))=s^2,\qquad
 \mathbb E(W-3U+6)=t.
$$
These follow by independence and tracing the products of the mean matrices. The first two pairs use disjoint inputs, so a polynomial in $U$ can multiply either sign bound on $V-3$ in expectation.

The file field `cone` encodes only the following nonnegative expressions. The checker expands them with the preceding substitutions and takes the full symmetrization.

* A row X gives $(a_0+a_1s)^2$.
* L and J give nonnegative squared coefficients times $s-l$ and $b-s$, respectively.
* A row I with an empty exponent list gives a squared coefficient times $(s-l)(b-s)$ or $m s\pm t$, where $m$ is rounded **up** from $\sqrt{b/6}$ by integer arithmetic.
* The remaining I rows give $U^j(\sum a_k U^k)^2$ times either $s-l$ or $b-s$, where $j$ is zero or one. Here $s$ is replaced by $V-3$.

## Contradiction and coverage

After subtracting multiples of the vanishing determinant, the sum of all the forms above has nonnegative expectation. Collect coefficients up to permutation of the distinguished triple and simultaneous conjugation. If $c_0$ is the constant, every other term $c_m m$ contributes at most $|c_m|3^{\deg m}$ in absolute expectation. The checker requires
$$
 c_0+\sum_{m\ne1}|c_m|3^{\deg m}<0
$$
separately for every file. The strict sign is checked before any rounding for display. This contradicts the supposed distribution on words.

| File | Lower $s$ | Upper $s$ | Polynomial rows |
|---|---:|---:|---:|
| 1 | 0 | 3/100 | 98 |
| 2 | 1/40 | 1/20 | 92 |
| 3 | 1/25 | 3/50 | 80 |
| 4 | 11/200 | 2/25 | 79 |
| 5 | 3/40 | 11/100 | 77 |
| 6 | 1/10 | 4/25 | 76 |
| 7 | 7/50 | 9/40 | 76 |
| 8 | 17/100 | 1/4 | 72 |
| 9 | 1/4 | 6 | 62 |

The [archive](all_states) covers the **entire** allowed scalar range with closed intervals, verified in rational arithmetic. Each certificate includes all marginal eigenbases, all orientations of the four measurements, and all finite list lengths. A computation for one representative matrix per interval would not suffice. The role of the endpoints is solely in the inequalities above.

The search used numerical semidefinite optimization on degree-12 and degree-14 moment matrices. Low-rank factors were adjusted by least squares before rounding. Neither solver status nor a matrix rank determined numerically is an assumption of the proof. Run `python3 -B states.py` in this directory for a standalone replay with Python 3.9+ and no external libraries.
