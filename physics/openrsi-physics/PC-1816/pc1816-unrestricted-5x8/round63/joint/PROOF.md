# One complex amplitude problem on sixteen blocks

The [solver](model.py) models all eight measurements, every joint amplitude and all four copies of every Gram product on each side. It also tests a proposed full rational amplitude table exactly in the stated gauge. See [the round report](../README.md) for the run commands and the unresolved search.

## Equations and equivalence

Start with four distinct positive rank-one effects per input and full Schmidt rank. For a counterexample these reductions follow from [Round 61](../../round61/slots/FILTER.md) and [Round 62](../../round62/geometry/MOMENT.md), after dropping zero effects and merging parallel effects. Let $K$ be one complex $16\times16$ table, split into groups $X,Y$ of four consecutive rows and columns. Use squared normalization $N>0$ per block. The joint probabilities are $|K_{ij}|^2/N$. The physical effects have traces $t_i,s_j$. The solver imposes all of the following.

1. There are real vectors $d_X,e_Y$ of norm one with nonnegative entries. Set $t_i=1-d_i^2>0$, $s_j=1-e_j^2>0$. A zero kernel coordinate is allowed. At each block
$$
 d_X^T K_{X,Y}=0,\qquad K_{X,Y}e_Y=0.
$$
2. For every pair of rows $i,k$ including equal rows, use the same complex number for all four sums
$$
 R_{ik}=\sum_{j\in Y} K_{ij}\overline{K_{kj}} .
$$
Impose the analogous equality of $T_{jl}=\sum_{i\in X}K_{ij}\overline{K_{il}}$ for every column pair. Both real and imaginary parts agree. Each diagonal is positive and has sum $N$ on every input.
3. On the first four rows put $R_0=R_{X_0,X_0}$. Require
$$
 N^3-3N\operatorname{tr}(R_0^2)+2\operatorname{tr}(R_0^3)>0.
$$
This is six times the third elementary symmetric polynomial in its eigenvalues. The kernel equations and common row Gram imply $\operatorname{rank}K\le3$ because $KK^*=4R$ and $R$ is the Gram from any one column group of rank at most three. The last strict inequality gives the reverse bound.

Necessity follows by writing
$$
 K_{X,Y}=\sqrt{N}\,A_X S B_Y^*,\qquad A_X^*A_X=B_Y^*B_Y=I,\qquad
 S=\sqrt{G}>0,\qquad \operatorname{tr}G=1 .
$$
The rows of the two isometries are the weighted physical directions, with the Alice conjugation convention of [Round 61](../../round61/joint/PROOF.md). Independent phases of each answer make the two kernels real and nonnegative. Each input uses its gauge once for the whole table.

Conversely, factor $K=U V^*$ in rank three. The Gram equalities imply that $V_Y^*V_Y$ is independent of $Y$ by applying a left inverse of $U$ and its adjoint. The column equations similarly fix $U_X^*U_X$ for all $X$. Each common matrix is positive definite since its quadruple is the Gram of a full-column-rank factor. Normalize the two factors by their positive square roots and take a singular value decomposition of the resulting common middle matrix. Absorb both unitaries, yielding the displayed representation with the same $S$ at every block. The four-row isometry projections are $I-d_Xd_X^T$ and $I-e_Ye_Y^T$ since their null spaces are one-dimensional. This recovers the specified traces and positive completeness exactly.

In game mode all directions on one side are required to be distinct by strict two-by-two Gram determinants. In addition the program enforces both 256-word covers, the [two-hit minimum](../../round61/slots/FILTER.md), the [45-hit minimum](../../round62/count/PROOF.md) and the [purity bound](../../round60/stronger/PROOF.md)
$$
 8000(3\operatorname{tr}R_0^2-N^2)<141N^2 .
$$
It requires a common compatible reply somewhere for each same-side pair by the [two-plane argument](../local/PROOF.md). It enforces the [maximum of eight blocks, or five without forced replies](../real/PROOF.md) by counting blocks where
$$
 \left|\sum_{i\in X,j\in Y} K_{ij}^2\right|^2=N^2.
$$
Equality in the triangle inequality says all nonzero entries have a common phase modulo sign. When all traces are below one, this is also equivalent to being real up to separate row and column phases in the kernel gauge. Indeed any rephasing that makes the block real must preserve the reality of its one-dimensional left and right kernels up to overall phases. Since both kernels have full support, the rephasings on each side are constant modulo sign.

Without forced replies, it also requires [at least seven blocks with double hits and at least 26 double rows and columns](../moment/PROOF.md). These additional conditions are necessary for an obstruction. Realization-only mode omits them, allowing arbitrary physically realizable tables in the specified rank and gauge, even when they admit classical responses.

## Exact cancellation tests on partial supports

A specified one denotes a required nonzero amplitude. A zero denotes a required zero. Unknown entries may take either status. A common compatible set for two rows at one input is determined only when each column has either two known nonzero entries or at least one known zero.

For rows $i,k$ let $z_j=K_{ij}\overline{K_{kj}}$. A singleton common set gives exactly $z_j$ as the Gram entry. Two singleton witnesses therefore force $z_j=z_l$. An empty witness forces the entry to vanish. If two terms remain elsewhere, $z_j=-z_l$. Both equations force equal moduli, and the sign fixes the phase of the four-cell product
$$
 K_{ij}\overline{K_{kj}}K_{kl}\overline{K_{il}} .
$$
Apply these rules to both orientations together. [signs.py](signs.py) assigns to each specified nonzero entry its phase divided by $\pi$ in $\mathbb R/(2\mathbb Z)$. A positive product has signed phase sum zero, a negative product has sum one. Integer row operations, swapping pivots and Euclidean subtraction reduce the equations. A zero left side equal to one is a contradiction. No division of a phase congruence is used. Passing this check alone does not show realizability. The complete solver retains all modulus and complex-sum equations, including sums longer than two.

Two forbidden partial supports illustrate the interaction. Number rows and columns from zero. Both remain forbidden under relabeling and transposition, with all question marks unrestricted.

* [Square](square.json). Rows 0 and 1 have only column 0 in common at the first input and only column 4 at the second. Their four-cell product must be positive. Conversely columns 0 and 4 have no compatible row in common at the second row input, and precisely rows 0 and 1 at the first. The same product must be negative.
* [Triangle](triangle.json). Rows 0, 4 and 8 have pairwise empty compatible intersections at three different column inputs. At the remaining input each pair has exactly columns 0 and 1 in common. All three corresponding four-cell products must be negative. Orient the pairs cyclically and multiply. Each factor is then paired with its conjugate, giving a strictly positive result.

The [exact controls](verify.py) check that both templates avoid the empty-versus-singleton test and that removing any fixed entry removes the detected phase contradiction. This is minimality only for this test. They also use a complex positive example with $N=281$ and common singular values $9,10,10$ before normalization. Multiplying any individual block by $i$ preserves its support, probabilities, singular values and both local kernels. All sixteen such changes fail the global Gram equalities. The check separately rejects a wrong physical trace, a bad phase gauge and a rank-one table.
