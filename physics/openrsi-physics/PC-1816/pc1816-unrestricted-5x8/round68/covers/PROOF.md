# Independence of five lists and a conic exclusion

Suppose a two-qutrit strategy with arbitrary finite POVMs has no deterministic response. Use the full-rank rank-one reduction of [Round 66](../../round66/README.md), omitting zeros and combining parallel terms within inputs. On a side with $m$ inputs let $n$ be the number of distinct rays across its lists, and $r$ the real dimension of the span of their projectors in Hermitian space.

**Theorem.** For $5\le m\le8$ with at most eleven opposite inputs, the following bounds hold at every shared state.

| Projector dimension $r$ | Five inputs | Six, seven or eight inputs |
|---|---:|---:|
| 5 | $n\ge12$ | $n\ge10$ |
| 6 | $n\ge10$ | $n\ge9$ |
| 7 | $n\ge11$ | $n\ge10$ |
| 8 | $n\ge12$ | $n\ge11$ |
| 9 | $n\ge13$ | $n\ge12$ |

The [previous bounds](../../round67/covers/PROOF.md) exclude $r<5$ and give $n\ge r+3$. Here we improve this to **$n\ge r+4$ at five inputs** and sharpen the conic case $r=5$. In particular the two parties need at least ten and nine distinct rays at 5×8 and at least nine each at 6×7. These are necessary conditions. The full cases remain unresolved.

## Balancing a relation on five inputs

Write $P_j$ for the steered rank-one unit projectors in coordinates in which the opposing measurements resolve $I$. Each input has a vector of probabilities $w_i\in\mathbb R^n$ with
$$
 \sum_j (w_i)_j P_j=G>0,\qquad \operatorname{tr}G=1.
$$
The steering map is invertible, so distinctness and projector span dimensions are unchanged. By [Round 66](../../round66/README.md), no input on the five-input side can be deleted without introducing a response. Thus no vector $w_i$ is a convex combination of the others. If it were, its support would contain the support of another input, and any response could repeat the answer chosen there.

**Claim.** The five vectors are affinely independent. Suppose a dependence exists. Separate the positive and negative terms and normalize. Neither side has only one term, so after renaming
$$
 p w_1 + (1-p)w_2 = d_3 w_3+d_4 w_4+d_5 w_5 ,
 \qquad 0<p\le1/2,\quad \sum_i d_i=1,\quad 0\le d_i<1 .
$$
This includes a relation on four inputs.

Split each coordinate $j$ at each of the last three inputs in the proportion in which the first two inputs supply that coordinate on the left. Explicitly, use the fraction $p(w_1)_j/(p(w_1)_j+(1-p)(w_2)_j)$ for the first part, or zero for zero denominator. Sum the weighted projectors in the two parts to get $A_i,B_i$ with
$$
 A_i+B_i=G,\qquad \sum_{i=3}^5 d_i A_i=pG .
$$
For $d_i>0$ every ray used in $A_i$ also occurs at input 1, and every ray used in $B_i$ occurs at input 2.

Use the real symmetric trilinear form on Hermitian matrices
$$
 F(X,Y,Z)= \operatorname{tr}(XY)\operatorname{tr}Z
 +\operatorname{tr}(YZ)\operatorname{tr}X
 +\operatorname{tr}(ZX)\operatorname{tr}Y
 +2\operatorname{Re}\operatorname{tr}(XYZ)
 -\operatorname{tr}X\operatorname{tr}Y\operatorname{tr}Z .
$$
For an excludable triple of rays the [three-ray inequality](../../round60/four/PROOF.md#from-purity-to-spanning) gives $F\le0$ on its projectors, since the real part of the cyclic product is at most its absolute value.

For distinct $i,j$ with $d_i d_j>0$, choose a ray in the first part at $i$, a ray in the second part at $j$, and any ray at the remaining input among $3,4,5$. These three suffice for the whole word since the first two choices can be repeated on inputs 1 and 2. A measurement blocking the word excludes this triple. Summing with the split weights gives
$$
 F(A_i,B_j,G)\le0. \tag{1}
$$

## The diagonal term cannot balance the mixed triples

Put $D_i=A_i-pG$, $T=F(G,G,G)$ and $L(X)=F(X,G,G)$. Select $i$ maximizing $L(D_i)$ among those with $d_i>0$. The maximum is nonnegative because $\sum d_i D_i=0$. Expanding (1) gives, for each other $j$ with $d_j>0$,
$$
 F(D_i,D_j,G)\ge p(1-p)T+(1-p)L(D_i)-pL(D_j)\ge p(1-p)T .
$$
Multiply by $d_j$ and sum. For $R=d_i/(1-d_i)>0$ this implies
$$
 -R F(D_i,D_i,G)\ge p(1-p)T. \tag{2}
$$

All $D_j$ are bounded between $-pG$ and $(1-p)G$ in matrix order, and so is $-RD_i$ by averaging the other $D_j$. In the eigenbasis of $G$ with eigenvalues $g_a$, write $x_a=(D_i)_{aa}$. If $x_a\ge0$, then $x_a\le(1-p)g_a$ and $Rx_a\le pg_a$. If $x_a<0$ the same inequalities hold for $|x_a|$ with $p$ and $1-p$ exchanged. Thus $R x_a^2\le p(1-p)g_a^2$ for either sign.

The following identities are verified by [polarization and interpolation](identities.py). In each sum over $a<b$, let $c$ denote the remaining index.
$$
 \begin{aligned}
 F(D_i,D_i,G)
 &=4\sum_a g_a x_a^2
 -2\sum_{a<b} g_c x_a x_b
 +2\sum_{a<b}(\operatorname{tr}G+g_a+g_b)|(D_i)_{ab}|^2,\\
 T&=6\det G+2(\operatorname{tr}G)\sum_{a<b}(g_a-g_b)^2.
 \end{aligned}
$$
By the diagonal bounds, $R g_c |x_a x_b|\le p(1-p)\det G$. Consequently
$$
 -R F(D_i,D_i,G)<6p(1-p)\det G\le p(1-p)T.
$$
The first inequality is strict since any nonzero $x_a$ gives a strictly positive diagonal contribution to $F$, and if all vanish the left side is nonpositive. This contradicts (2).

The five probability vectors therefore have affine span of dimension four. Their differences lie in the kernel of $w\mapsto\sum_j w_j P_j$, of dimension $n-r$. This proves the five-input claim.

## Arcs on a real conic

Suppose $r=5$. By the [classification](../../round67/conic/PROOF.md#classification) the physical rays lie on a nonsingular real conic in suitable orthonormal coordinates. A real change of variables sends its defining quadratic form to $xz-y^2$, by its indefinite signature. Hence the rays in cyclic order have representatives
$$
 v(t)=T(\cos^2 t,\cos t\sin t,\sin^2 t)^T,\quad 0\le t<\pi ,
$$
with $T$ a real invertible matrix. Apply the invertible complex steering map and normalize to get a continuous periodic lift $z(t)$. Complex conjugation in the steering operation has no effect on the real parameters. Work in the real three-dimensional image of the parameter space with scalar product $\operatorname{Re}(u^*v)$. Distinct projective parameters remain distinct rays.

For any finite selection in cyclic order the sum of the spherical angles between consecutive lifted unit vectors, including the closing angle, is **strictly less than $2\pi$**. A uniform random real unit normal gives opposite signs on a pair with probability their angle divided by $\pi$, by rotational invariance in the plane of that pair. Almost surely the normal has nonzero scalar product at each chosen point. Up to a positive normalization the signed value along the lift is a homogeneous quadratic in $\cos t,\sin t$, with at most two projective roots. Thus there are at most two cyclic sign changes. There is positive probability of none because the positive definite quadratics form an open nonempty set and the map from normals before normalization to quadratic coefficients is invertible. Taking expectations gives the strict bound.

Consider a consecutive arc of the cyclic list, including its endpoints, containing a choice at every input. If its polygonal length were below $\pi/2$, let $s_i$ be the cumulative spherical distances to the chosen positions from the start of the arc. Pairwise spherical distances are at most $|s_i-s_j|$. The squared absolute complex overlaps are therefore at least $\cos^2(s_i-s_j)$. The purity of every probability mixture of these selected projectors is at least
$$
 \sum_{i,j} q_i q_j \cos^2(s_i-s_j)
 =\frac{1+|\sum_i q_i e^{2\mathrm i s_i}|^2}{2}>\frac12 .
$$
The exponential factors lie in an open semicircle. This contradicts the [word test](../../round51/geometry/PROOF.md#the-word-test). In particular **four cuts into four arcs, sharing endpoints but no intervening segments, cannot each meet every input**.

## Which cyclic lists need checking?

In the physical coordinates the outer products $v(t)v(t)^T$ span the binary quartic evaluations. Indeed the entries before congruence by $T$ contain each monomial of degree four, and normalization is by a positive scalar. Any five distinct such projectors are independent by interpolation at distinct projective parameters. For example a product of linear forms vanishing at the other four points isolates each point.

Restrict each input to a vertex of its polytope of nonnegative weight vectors giving the same common sum, using only directions already present on that input. This deletes slots, so cannot introduce a deterministic response. Each vertex has independent supported projectors, otherwise one can perturb the weights in both signs. Thus every support has three to five directions. Remove duplicate inputs. At least five remain by Round 66. Every retained vertex is also a vertex in the weight polytope on the union of all retained rays, by nonnegativity of the coordinates omitted at that vertex. This restriction may reduce the number of distinct rays. The earlier span and polygon bounds give at least eight remaining, since the reduced span must still be five.

A difference of distinct weight vectors is a nonzero dependence of quartic evaluations. The signs of the nonzero coefficients must change **at least six times cyclically**. If there were at most four changes, take a linear form vanishing once in each gap with a change and multiply them together. There are evenly many changes. Multiply also by a power of $\cos^2 t+\sin^2 t$ to reach degree four. This quartic has exactly the prescribed signs on the support of the dependence up to overall sign, contradicting the dependence. In particular any two supports together contain at least six rays. For the sign test, the signs are prescribed on their symmetric difference and may be freely assigned on their intersection, filling any zeros without reducing the number of changes.

Any three distinct vertices are affinely independent. For a union of $h\ge6$ rays the kernel dimension on those rays is $h-5$. Thus three inputs have union size at least seven. When there are exactly five inputs the first part of this proof also gives union size at least eight for any four of them.

Finally every ray must be absent from at least two lists, as in the [polygon proof](../../round67/covers/PROOF.md#the-polygon-argument). If a ray occurs in all but one list, choose it and a nonorthogonal steered ray on the last list. These two cannot be blocked by a resolution of the identity.

## Replay

Run from this directory with Python 3.9 or later and a C++17 compiler.

    sh verify.sh

[identities.py](identities.py) uses integer real block matrices to check the two trace identities. For the quadratic identity in $D_i$ it suffices to test basis elements and sums of two basis elements for each diagonal basis element of $G$, by polarization and linearity. The cubic identity in the eigenvalues is checked on a grid with four values per variable.

[arcs.cpp](arcs.cpp) tests the following finite statement. Number the distinct rays in cyclic order. Encode a support by a mask of three to five positions. Keep only families with union the whole set and every position absent from at least two supports. Require the pair sign test and the three-support union bound, and also the four-support union bound in the two five-input-only rows. Every such family in the table admits four distinct cuts at labelled positions so that each closed arc between successive cuts meets every support.

| Rays | Numbers of inputs tested | Recursive calls |
|---:|---|---:|
| 8 | 5–8 | 472,616 |
| 9 | 5–8 | 198,546,994 |
| 10 | 5 | 16,359,444 |
| 11 | 5 | 160,167,098 |

The search takes increasing lists of distinct masks. The first mask must be minimal under cyclic rotations. A family whose smallest mask violates this test can be rotated to decrease its smallest mask, so some representative passes. The function `alternating` tries all sign assignments on shared positions. The set of possible next masks keeps the pair tests against all masks chosen so far. The union conditions are checked at each extension.

The program maintains all partitions that still meet every chosen support on all four arcs. For each mask and each partition it tests whether any arc misses that mask, including both endpoints. In particular, from a cut outside the support it scans up to the first member of either the support or the cuts. A missed arc occurs exactly when that first member is also outside the support. Before adding the final permitted input, the program keeps only masks spoiling **every** surviving partition. All other extensions already have four arcs. Every eligible family visited must have a partition, or the checker fails. No floating-point optimization or classification of polyhedra is needed.

The [twelve-ray control](identities.py) shows a limitation of this method. The five masks 137, 275, 660, 1067 and 2370, in zero-based bit order, pass the sign, union, cardinality and absence tests but have no successful partition among all 495 choices of four cuts. This is an abstract pattern. Existence of corresponding measurements is unknown.
