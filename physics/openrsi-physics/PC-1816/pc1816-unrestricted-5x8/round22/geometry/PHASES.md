# Four independent companion phases and an unbiased fifth basis

Let $u,v$ be perpendicular repeated rays and let $w$ be perpendicular to both. In each of the four bases containing one of the repeated rays, suppose the other two outcomes are unbiased to the two coordinate rays of its perpendicular plane. Suppose the fifth basis is unbiased to $(u,v,w)$. All four companion phases vary independently. For **every shared state and every finite collection of Bob settings**, some Alice word survives. The exclusion holds even after every matched Alice projector moves independently by operator distance at most **$1/200$**. [Integer replay](phases.py) · [Word certificates](phases.json.gz)

## Coordinates

Order the frame as $(u,v,w)=(e_0,e_1,e_2)$. By row and column rephasing and outcome permutation the fifth basis has representatives $(1,\omega^j,\omega^{2j})$, where $j=0,1,2$ and $\omega^3=1$, $\omega\ne1$. Indeed three complex numbers of modulus one summing to zero are proportional to $1,\omega,\omega^2$. Apply this to the two nonconstant rows of a dephased unitary; row orthogonality fixes their opposite orders. The row phases change only the four free companion phases.

In a basis through $e_{1-h}$ the companion pair has representatives $(e_h\pm q e_2)/\sqrt2$. The unordered pair is invariant under $q\mapsto-q$, so $q=(1+it)/(1-it)$ for $-1\le t\le1$ covers every pair. Partition this interval into sixteen closed intervals. The two bases through the same anchor can be interchanged, giving $\binom{17}{2}^2=18,496$ cells. A repeated interval index allows the two phases to vary independently inside that interval.

## Testing positive decompositions

For a word to be excludable, its trace-one marginal $G$ must split into positive operators, each supported perpendicular to one selected ray. A Hermitian form $H$ nonnegative on all these planes consequently requires $\operatorname{tr}(HG)\ge0$. It suffices to find several such words and positive integer weights for which the weighted sum of forms is negative definite. The words may have different excluding settings. [Conditional decomposition](../../round16/planes/PROOF.md)

Every archived $H$ has two positive eigenvalues and one negative eigenvalue. The larger eigenvalue of its compression to $a^\perp$ is positive by interlacing. Thus the compression is positive semidefinite whenever $a^*Ka\ge0$ for the unit ray $a$, where $K=\operatorname{adj}(H)$. For each $H$ the checker determines on which phase intervals **every basis offers at least one such ray**. The word can depend on the phases.

Let $B$ be the maximum absolute row sum of $K$, counting a complex entry by the sum of the absolute values of its real and imaginary parts. If a unit-ray projector moves by $\delta$, the expectation of $K$ changes by at most $2B\delta$, by the trace norm of a difference of rank-one projectors. Each hit test reserves $2B/200$ before perturbation. For the fifth basis all comparisons use integer arithmetic in $\mathbb Q(\sqrt3)$. For a companion basis the anchor can supply the hit, or the two companions have maximum expectation
\[
 \frac{K_{hh}+K_{22}+2|\operatorname{Re}(K_{h2}q)|}{2}.
\]
When the trace term alone suffices the outcome may change with the phase. Otherwise fix one of the two signs on the interval. Multiplying by $1+t^2$ turns the reserved lower bound into a quadratic inequality. Its three Bernstein coefficients on the closed interval being nonnegative suffices everywhere, including the endpoints. The verifier calculates these coefficients as integers after clearing denominators.

For each positive sum the verifier checks negative definiteness by principal minors and recomputes the cells on which **all** its forms offer a hit in all five bases. The union covers every cell. The discovery stage used semidefinite and linear programming to find forms and weights. Only the integer data enter the replay. From the project directory run `python3 -B round22/geometry/phases.py`.
