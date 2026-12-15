# A simultaneous reduction and a lower bound on distinct directions

Consider 5×8, 6×7 or any smaller instance obtained by reducing either input count. Suppose a two-qutrit strategy with arbitrary finite measurements has no deterministic response in its positive support. Both conclusions below apply on **each** side. The first is an exclusion for a given rank-one refinement. The second permits changing weights and the shared state to obtain a smaller obstruction.

* If the distinct rays on one side number $n$ and their projectors have real span dimension $r$, then $r\ge5$ and **$n\ge r+3$**. In particular eight distinct rays are necessary, rising to twelve if the projectors span the full Hermitian space.
* There is a restriction on both sides simultaneously in which the number of slots on a side with $m$ inputs is at most **$(m-1)r+1$**, where $r$ is recalculated on the retained directions. Each input has linearly independent projectors. The intersection of all its side's input projector spans is exactly one-dimensional. These conditions concern a reduced representative. They need not hold for the original lists.

| Inputs | Maximum total slots | Some input has at most | Maximum if span dimension is at most six | Some input then has at most |
|---:|---:|---:|---:|---:|
| 5 | 37 | 7 | 25 | 5 |
| 6 | 46 | 7 | 31 | 5 |
| 7 | 55 | 7 | 37 | 5 |
| 8 | 64 | 8 | 43 | 5 |

The last two columns include lists real in a common basis. These bounds do not exclude all strategies of any of the indicated input sizes.

## Both common sums can vary

Use the [conditional formulation](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover). One side has lists of weighted unit projectors summing to $I$ on each input and the other has lists summing to a fixed marginal. Positive pairs are exactly nonorthogonal rays. Omit zeros, refine to rank one and combine parallel terms within inputs. A deterministic response in this restriction would give one in the original strategy.

Allow the two sides to have their own common sums $A,B$, both positive semidefinite of trace one. Normalize the original $I$ to $I/3$ to start. This freedom is legitimate independently on both sides.

First, if one sum is singular and the other positive definite, there is a deterministic response. Project each list on the other side onto the support of the singular sum. The projected common sum remains positive definite there. A dimension-one support is immediate, and in dimension two one may whiten the nonsingular sum on that support, applying the inverse congruence on the other side. The [qubit argument](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover) gives a response. We only change one sum at a time while the opposite sum is positive definite. Consequently every new sum supported on a subtable is positive definite in an obstruction.

For $A,B>0$, apply $A^{-1/2}$ to the first side's vectors and $A^{1/2}$ to the second's. The inner products stay unchanged. The first sum becomes $I$ and the second sum becomes $A^{1/2}BA^{1/2}$, which after positive rescaling has trace one. These are actual effects and conditional matrices, realizable on a purification. The transformation preserves the dimension of every span of projectors by invertibility of congruence and the irrelevance of individual positive scalings.

## Linear reduction of all lists together

On each side independently keep the directions fixed and allow nonnegative coefficients on all slots. Require equality of the $m$ input sums and normalize the trace of the first sum to one. Every input sum then has trace one. This is a nonempty bounded polytope. Choose a vertex and discard the zero coefficients. The resulting support is a subtable, so it still has no response. The preceding paragraph guarantees full rank and a physical realization after both choices.

Write $U_i$ for the real span of the retained projectors on input $i$, $s_i$ for the number of retained slots there and $r=\dim\sum U_i$. The equality map subtracts the first input sum from each of the other $m-1$ sums. On the retained slots its kernel has dimension exactly one. It contains the vertex, and a second independent direction could be made trace zero by subtraction of a multiple of that vertex. A small perturbation in either sign would preserve positivity, contradicting extremality. Thus
$$
 \sum_i s_i - 1 \le (m-1)r .
$$
An internal dependence on any one input would belong to the kernel with zero common sum, so the projectors within each input are independent. The kernel identifies with $\bigcap_i U_i$ by taking the common sum. In particular at least two inputs have fewer than $r$ slots, since each $s_i\ge3$. Equivalently, the codimensions $r-s_i$ sum to at least $r-1$. This also gives a local test. For any subfamily $J$, the inputs outside it must supply at least $\dim(\bigcap_{i\in J} U_i)-1$ total codimension.

## A span of dimension four is insufficient

Take any three linearly independent vectors from a side, available by full rank. Transform them into coordinate axes by an invertible linear map, applying the inverse adjoint on the opposite side. In the new coordinates the diagonal matrices are in the projector span. If $r\le4$, the off-diagonal parts therefore span at most one real dimension.

If no vector has all coordinates nonzero, at most one coordinate pair can occur as support of a non-axis vector. The remaining axis must occur in every input by spanning. If a vector has three nonzero coordinates, its off-diagonal entries determine its ray uniquely among non-axis vectors. Indeed the off-diagonals of any other non-axis projector are real multiples of these, and ratios within each row determine the coordinate ratios. There are at most four directions, with independent projectors since at least one is off-diagonal. The common sum therefore has the same expansion in every input. In either case there is a direction in every input. Choosing it repeatedly leaves a compatible slot at each opposing input by full rank, a contradiction.

## The polygon argument

This argument applies directly to any given refinement. Enumerate its distinct projectors as $P_1,\ldots,P_n$. In $\mathbb R^n$ let $p_i$ be the weight vector of input $i$, padded with zeros for absent directions. All $p_i$ have the same image under $t\mapsto\sum_j t_jP_j$, so their convex hull has dimension at most $n-r$.

Keep one input per vertex of this hull. Every omitted input contains all directions used by at least one retained input, by nonnegativity of the convex combination representing it. Thus any response would extend. By [Round 66](../../round66/README.md) at least five vertices remain since the opponent has at most eleven inputs.

No direction occurs on all but one of these inputs. Otherwise choose that direction everywhere possible and one other direction on the last input. In coordinates in which the opposing sum is $I$, choose the latter nonorthogonal to the former by spanning. The identity resolution on each opposite input has at least one summand pairing nontrivially with both, since the inner product is nonzero. This gives a response. The same reasoning shows that any two directions whose occurrence sets together cover the vertices must be orthogonal in these coordinates.

Suppose $n-r\le2$. With five or more vertices the hull must be a convex polygon. Every coordinate is nonnegative and somewhere positive. It vanishes at at least two vertices, so its zero set on the polygon is exactly one edge. Label that edge by the corresponding direction. Some edges could carry no labels. Labels of disjoint edges are orthogonal, because their occurrence sets cover the polygon's vertices.

If an edge carries two or more labels, there is at most one label in total off that edge and its two neighbors. Indeed two independent vectors have a unique common perpendicular direction. At each endpoint of the edge the two incident edges carry absent labels, and at least three labels must remain by spanning. Each neighboring edge must therefore have at least two labels. The neighbors are disjoint, giving two independent directions perpendicular to two independent directions, impossible.

Thus each edge has at most one label. Now $n=r+2\ge7$. In any seven occupied edges taken in cyclic order, the first two are each disjoint from both the fourth and the fifth. This gives the same impossible orthogonality rectangle. The contradiction proves $n-r\ge3$.

## Replay

Run the following command here with standard-library Python 3.9 or later.

    python3 -B verify.py

The checker tests the finite edge counts, enumerates the slot profiles allowed by the two elementary size restrictions at $r=9,6$, and checks the common-sum kernel on both halves of the exact Cabello control. The proofs of positivity, the linear reduction and the convex polygon argument are analytic.
