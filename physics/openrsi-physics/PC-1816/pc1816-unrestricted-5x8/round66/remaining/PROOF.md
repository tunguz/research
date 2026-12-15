# What a fifth or sixth input must accomplish

Suppose Alice has $m=5$ or $6$ inputs, Bob has at most eleven and there is no deterministic response. Use a pure vector from the state's support and rank-one refinements as in the [four-input proof](../README.md). Write $A_x$ for each list of steered unit vectors on Bob and $G$ for their common mean projector under the Born probabilities. The [rank reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover) gives $G>0$. Bob's slots are the nonzero directions of his refined effects. A hit means $a^*b=0$ for a selected vector $a$ and slot $b$.

## Words that cannot be blocked by any measurement

On any four Alice inputs there is a word unblocked by the actual Bob measurements. Otherwise we would have a four-input strategy with at most eleven opposite inputs.

In fact, unless $G=I/3$ and those lists are a complete set of mutually unbiased bases up to parallel copies, some word $w$ on them satisfies
$$
 r(w)=\min_{q_i\ge0,\ \sum q_i=1}\operatorname{tr}
 \left[\left(\sum_{a_i\in w} q_i a_i a_i^*\right)^2\right] > 1/2 .
$$
Here the square is taken before the trace. Indeed the [purity criterion](../../round51/geometry/PROOF.md#the-word-test) says that $r(w)\le1/2$ is equivalent to existence of a blocking POVM for this word. Its separation argument works for any finite word length. If all four-input words met this inequality, the [four-list theorem](../moments/PROOF.md) would force precisely the exception above, even allowing a different POVM for each word.

In a strategy with distinct direction sets at distinct inputs, **at most one** four-subset is exceptional. Two such subsets share at least two inputs. By the [Fourier calculation](../../round51/geometry/PROOF.md#recovering-the-measurements) an unbiased pair in dimension three determines the other two bases of its completion uniquely as an unordered pair. Two different exceptional subsets would repeat a direction set.

Thus at least **4 of 5** four-subsets for five inputs and **14 of 15** for six inputs have a word of purity strictly above $1/2$. If $G\ne I/3$ all do. Duplicated direction sets can be deleted because a deterministic response on the smaller table could repeat the same direction on the deleted input. At five inputs duplication is therefore impossible. At six the count assumes duplicates were removed, as holds in a minimum-product strategy. A duplicate there would reduce to the five-input problem.

## Completing an unblocked word

For any unblocked four-word $w$ let $S_y$ contain the slots at Bob input $y$ that survive, meaning they have nonzero inner product with every entry of $w$. Set $R_y=\operatorname{span} S_y$. These spaces are nonzero. A Bob input contributes if it blocks at least one completion of $w$. Every completion must hit every member of some $S_y$.

With **one** input left this says that its list lies in the union of the $R_y^\perp$. With **one or two** inputs left, pick any one surviving slot $b_y$ per contributing input. At least one remaining list is contained in
$$
 \bigcup_{y\ \mathrm{contributing}} b_y^\perp.
$$
Otherwise one could choose independently at each remaining input a vector compatible with all these slots. That completion would escape all contributing inputs, which is impossible.

At least two inputs contribute since each list spans. If just two contribute, say $y,z$, then for every $b\in S_y,c\in S_z$ an entire remaining list lies in $b^\perp\cup c^\perp$. Expand $G$ using that list to get
$$
 b^*G c=\sum_a p_a(b^*a)(a^*c)=0.
$$
The list may depend on $b,c$ but the marginal is common. Consequently $G^{1/2}R_y$ and $G^{1/2}R_z$ are orthogonal and their dimensions sum to at most three. At least one survivor span is a line.

When only one list remains, the corresponding POVM has a further restriction. Whiten its effects to $p_a G^{-1/2}aa^*G^{-1/2}$, which sum to $I$. Write $U=G^{1/2}R_y$ and $V=G^{1/2}R_z$. Partition the effects according to which subspace they annihilate, assigning ties arbitrarily. The sum killing $U$ equals the identity on $V$, so is
$$
 \Pi_V+t\Pi_{(U+V)^\perp},\qquad 0\le t\le1,
$$
since the last subspace has dimension at most one. In particular, when the dimensions sum to three this is a projective split into a line and a plane.

## A test for merging inputs

Choose any $m-3$ Alice inputs. For every tuple $t$ selecting one answer at each, let $L_t$ be the orthogonal complement of the span of **all** Bob slots hit by at least one member of $t$, over all his inputs. A necessary condition is
$$
 G\notin\left\{\sum_t C_t:\ C_t\succeq0,\ \operatorname{ran} C_t\subseteq L_t\right\}.
$$
Indeed any such decomposition gives a single replacement list of mean $G$ by resolving each $C_t$ into rank-one terms. Each replacement ray preserves all hits of its tuple. A deterministic response using that ray could therefore be extended by picking the whole tuple at the original inputs. The three untouched lists and this replacement would give a four-input counterexample. To see that these lists describe a physical strategy, take a purification of $G$ in its eigenbasis and use the transposes of the whitened effects on Alice.

Equivalently, there must be a Hermitian $H$ with $\operatorname{tr}(HG)<0$ whose compression to each $L_t$ is positive semidefinite. This follows by separation since the cone is closed. Along any convergent sequence of sums the traces of the finitely many positive summands are bounded, so there is a subsequence converging term by term. The condition tests every pair of inputs at five and every triple at six. It permits repeated directions and arbitrary weights.

## Exact check on Cabello's 5×9 example

The [replay](cabello.py) uses the [Round 43 control](../../round43/controls/verify.py), including its fingerprint of 33 rays, 50 words blocked per Bob input and the ordered sets of blocked words. It then recomputes minimum purities of all four-input words. Input numbers start at zero.

| Omitted input | Minimum purity and multiplicity among the 81 words | Words above $1/2$ | Contributing Bob inputs per such word |
|---|---|---:|---:|
| 0 | $1/3$ (3), $11/27$ (24), $1/2$ (18), $11/21$ (36) | 36 | 2 |
| Each of 1, 2, 3, 4 | $2/5$ (9), $23/47$ (54), $7/13$ (18) | 18 | 4 |

For the projector Gram matrix $M$ of a word the objective is $q^TMq$. Choose a minimizer with smallest support $F$. Its projectors are linearly independent, since a dependence has coefficients summing to zero by trace and would allow movement to a smaller face preserving the mixture. On this face $(Mq)_i=r$ and off it $(Mq)_i\ge r$ by first-order optimality. The checker solves $M_{FF}c=\mathbf1$, extends $c$ by zero and tests positivity on $F$ and $Mc\ge\mathbf1$. These conditions suffice by convexity, with $r=1/\sum_i c_i$. All operations use rational arithmetic.

Every two-input case in the table passes the orthogonality test. The 243 full words all have minimum purity at most $1/2$ and are blocked by the nine actual measurements. For the merging test each answer hits two independent Bob directions, so a replacement preserving its hits must be parallel to it. Across distinct Alice inputs no directions coincide, giving $L_t=0$ for every tuple on all ten pairs.

In particular a universal requirement of three contributors per partial word would fail on the known example. These restrictions alone do not exclude 5×8 or 6×7.
