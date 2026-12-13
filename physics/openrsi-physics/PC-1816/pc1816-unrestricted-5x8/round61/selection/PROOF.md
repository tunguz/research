# A lower bound on the probability of needing four private answers

Consider a two-qutrit strategy with four inputs on one side and finitely many on the other. On both sides refine finite measurements to rank-one effects and merge parallel effects within each input. All counts refer to these lists. The physical effects of a list are $t_a a a^*$, with $a$ unit, $t_a>0$ and $\sum_a t_a a a^*=I$. Thus every $t_a\le1$. Suppose every assignment of one outcome per list is blocked by an opposite measurement. For an assignment $w$, each answer of such a measurement is forbidden at some position of $w$. Call $w$ **private** if it has a blocking measurement such that for every one of its four positions some answer of that measurement is forbidden at that position alone. Count each assignment just once, irrespective of the number of witnesses.

**Claim.** In any such strategy, writing $\mathcal P$ for the private assignments,
$$
 \sum_{w\in\mathcal P}\prod_{a\in w}t_a>5.
$$
In particular every four-input party must have **at least six distinct private assignments**. An answer is eligible if it occurs in a word with no qualifying triple, as defined below. At least two inputs have multiple eligible answers. If just two inputs have multiple eligible answers, one has at least three. If the other party has only one input with at least four directions, at least three inputs have multiple eligible answers. This strengthens the [qualitative three-answer obstruction](../../round53/triple/STATES.md). For 4×4 the bound must hold on both sides in the same support. Here "forbidden" refers to zero joint probability. An answer with zero probability with two or more chosen positions is never a private witness at any of them.

## Sampling and the two measurements

Take a pure vector in the shared state's support, as in the [Round 60 reduction](../../round60/four/PROOF.md). A deterministic response in the refined support for that vector descends to the original game. Every such vector must have full Schmidt rank. In fact the state itself must be pure by the determinant argument there. Use Schmidt coordinates, conjugating one list, so the pair amplitude on unit directions is $a^*G^{1/2} b$ with the **same** positive trace-one matrix $G$ in either direction. Write $P_a$ for the projector on $G^{1/2} a$ normalized to trace one. Sample independently with probabilities $p_a=t_a a^*G a$. Every list has mean projector $G$ and
$$
 p_a=\frac{t_a}{\operatorname{tr}(G^{-1}P_a)}
 \le t_a\operatorname{tr}(G P_a).
$$
The inequality is Cauchy–Schwarz. The [stronger Round 60 comparison](../../round60/stronger/PROOF.md) gives $u=3\operatorname{tr}G^2-1<141/8000$.

A triple of positions qualifies when its three squared steered overlaps satisfy
$$
 x+y+z+2\sqrt{xyz}\le1.
$$
By the Gram compression proof in Round 60, every triple blocked after dropping a position qualifies. In a word with **no** qualifying triple, every blocking measurement therefore has a private witness at each position. If a position had none, deleting it would still leave all opposite answers forbidden. The four witnesses are necessarily distinct. Write $\mathcal N$ for these words. We have $\mathcal N\subseteq\mathcal P$.

## Integer probability comparison

The [low](low.json.gz), [middle](middle.json.gz), and [high](high.json.gz) certificates bound the probability of at least one qualifying triple. The [checker](verify.py) uses the factor formulas and permutation averages of the [first Round 60 proof](../../round60/four/PROOF.md) and its [addendum](../../round60/stronger/PROOF.md), now with a different objective. All words are assumed blocked. Branch 0 has no qualifying triple. On branch 1 choose any qualifying triple, relabel so it is $012$, and use the six local permutations preserving that triple. The pooled terms always sum over all 24 permutations before taking the branch average, so their expectations are still those of independent draws. In particular no conditional independence inside either branch is needed.

With the notation of those proofs, in branch $b$ the checker expands
$$
 A_b+\mathcal S(B)+24 d^2\mathbf 1_{b=1}-24\mu-Z_b(27\det H)
$$
under the local permutation average. Here $A_b$ is a sum of local nonnegative forms, $\mathcal S(B)$ is nonnegative in expectation and $H$ is the four-vector Gram matrix, whose determinant vanishes in dimension three. All coefficients are integers. The checker takes $E$ to be the larger branch sum of absolute coefficients weighted by 2 per $y$, 9 per $T$ and 27 per $W$. This bounds the absolute residual since these weights bound the absolute values of the respective variables. In each interval $[l,h]$ of $u$ we also use two further kinds of terms in $B$.

* For any univariate polynomial $q$, multiply either $y_{03}-l$ or $h-y_{03}$ by $q(y_{12})^2 g$ where $g$ is one of $1,X_{12},100(3-X_{12})$. As in Round 60, $X_{ij}=3\operatorname{tr}(P_iP_j)$ and $y_{ij}=X_{ij}-1$. For each fixed permutation, the second factor is nonnegative and independent of the first before branch conditioning. Also $\mathbb E y_{03}=u$. These are the terms called `shift`, scaled by $10^6$.
* Let $D=3G-I$ so $\operatorname{tr} D^2=3u$. The real triple trace $T_3$ has expectation $9\operatorname{tr} G^3=1+3u+\operatorname{tr}(D^3)/3$. For the three eigenvalues of $D$ whose sum is zero, $\operatorname{tr}D^4=(\operatorname{tr}D^2)^2/2$ by direct expansion. Applying Cauchy–Schwarz to $D$ and $D^2-uI$ gives $|\operatorname{tr}(D^3)/3|\le u\sqrt{u/2}$. Thus for $r=\lceil10^5\sqrt{h/2}\rceil$ the terms `sk` given by $r y_{03}\pm10^5(T_3-1-3y_{03})$ have nonnegative expectation.

In each archive $E/(24d^2)<10^{-7}$. The comparison $\Pr(b=1)\le\mu/d^2+E/(24d^2)$ gives

| Assumed range of $u$ | Squares | Lower bound on $\Pr(\mathcal N)$ | Range used below | $c$ |
|---|---:|---:|---|---:|
| $[0,1/100]$ | 313 | $>86/1000$ | $[0,1/250]$ | $71/200$ |
| $[1/250,1/100]$ | 936 | $>89/1000$ | $[1/250,1/100]$ | $73/200$ |
| $[1/100,141/8000]$ | 336 | $>1/10$ | $[1/100,141/8000]$ | $3/8$ |

Thus the lower bound $86/1000$ holds uniformly. This estimate uses blockability, unlike the qualitative existence theorem in Round 53.

## From probability to a sum over the physical effects

For each blocked assignment, set $S=\sum_{a\in w} P_a$. Assign each blocking effect to a position it annihilates. The group assigned to position $a$ sums to at most $I-P_a$, since the group annihilates that ray and sums to at most $I$. Summing gives $S\le3I$. The eigenvalues are in $[0,3]$ and sum to four. The maximum of $\operatorname{tr}S^2$ on that polytope occurs at a permutation of $(3,1,0)$, so is at most ten. Cauchy–Schwarz on traceless parts gives
$$
 \operatorname{tr}(GS)
 \le \frac43 +\sqrt{\frac u3\left(10-\frac{16}3\right)}
 <\frac32 .
$$
For each row of the table, on the $u$ interval in the fourth column we have $\operatorname{tr}(GS)<4c$. The arithmetic–geometric mean inequality gives $\Pr(w)<c^4\prod_{a\in w}t_a$. Each probability bound in the third column exceeds $5c^4$. Summing over $\mathcal N$ proves the claim, even with $\mathcal N$ in place of $\mathcal P$. A single word contributes at most one to the sum of trace products.

If $E_i$ is the set of eligible answers at input $i$, then
$$
 5 < \sum_{w\in\mathcal N}\prod_{a\in w}t_a
 \le\prod_{i=1}^4\sum_{a\in E_i} t_a
 \le\prod_{i=1}^4\min(3,|E_i|).
$$
The last product is at most three if only one input has multiple eligible answers, and at most four if just two inputs do and both are binary among eligible answers. This supplies a necessary test for known positive weights, independent of the numbers of outcomes. It does not construct a common state from a proposed support or show the conditions sufficient.

## A single blocking input with two prescribed answers

Fix two answers on different Alice inputs, and one Bob input $y$. Consider words extending that pair for which $y$ blocks the word and supplies a private witness at **all** four positions. Their sum of trace products is at most five. A sharper bound of four holds if at least three Bob directions at $y$ are compatible with both prescribed answers.

To see this, let $U$ be the set of these compatible directions at $y$. For each of the two free inputs retain the answers that occur in such a word. For a retained answer $a$, let $M(a)$ be the set of slots in $U$ compatible with $a$. Two answers $a,b$ occurring together must have disjoint sets since $y$ blocks the word. Both sets must be nonempty because each of $a,b$ has a private witness. Thus $|U|\ge 2$ whenever there is such a word.

For any fixed $a$, every partner $b$ must be forbidden by all slots in $M(a)$. The corresponding physical directions lie in a space of dimension at most two, or at most one if $|M(a)|\ge2$. Indeed the Schmidt map is invertible and slots in a list are distinct after merging. The total trace of the partner effects is at most that dimension since their sum is bounded by identity. The weights of the two prescribed answers are at most one and can be omitted in an upper bound.

* If $|U|=2$, every $M(a)$ is a singleton. Group the two inputs by these singletons and denote their trace sums by $(x_1,x_2)$ and $(z_1,z_2)$. Each component is at most two because the entire group is forbidden by the other slot. Each row sum is at most three. The trace product sum is at most $x_1z_2+x_2z_1$, at most five by checking the vertices of the two polygons.
* If $|U|\ge3$, a singleton $M(a)=\{j\}$ forces the steered ray of $a$ to be orthogonal to every direction of $U$ except $j$. The others span a plane as they include two distinct directions, so this ray is unique. By the [Round 60 prohibition](../../round60/four/PROOF.md#from-purity-to-spanning) on repetitions across inputs and merging within inputs, at most one answer across both free inputs can have this singleton. Each possible slot direction $j$ lies outside the span of the other directions of $U$, so there are at most three such indices. At least one free input therefore has at most one answer with singleton set. Sum over that input first. Its total trace is at most three, and the singleton answer, if any, has trace at most one. By the partner bounds its contribution is bounded by twice its trace and each other contribution by the corresponding trace, giving at most four.

When Bob has just one input with at least four directions, every word in $\mathcal N$ must be blocked by that input since all others have too few answers to supply four private witnesses. Hence **at least three Alice inputs must have multiple eligible answers**. Otherwise one could prescribe the unique eligible answers of two inputs and the upper bound of five would apply to all of $\mathcal N$. The same conclusion applies with parties exchanged.

## Why prescribing every answer would go too far

The [exact real example](pin_example.py) takes $G=\operatorname{diag}(11,11,14)/36$, so $u=1/72$ meets the spectral cap. The four physical measurements are orthonormal bases after normalizing the integer rays in the file. All directions are distinct and every cross-input steered overlap lies strictly between zero and one. For the first answer at input four, **every** one of the 27 completions contains a strictly qualifying triple. For each other answer, 19 of the 27 completions do. Thus the purity cap, positive weights and absence of repetitions alone do not force a no-triple completion for each prescribed answer.

The example even admits a three-answer blocker for each of the 27 completions if the blocker may depend on the word. For a chosen triple with squared overlaps $a,b,c$ on pairs $12,13,23$, use three real unit vectors with coordinate squares $(0,X,1-X)$, $(Y,0,1-Y)$, $(Z,1-Z,0)$. Put $Y=1-a/(1-X)$ and $Z=1-b/X$. The checker brackets a root $b<X<1-a$ of
$$
 (1-X-a)(X-b)-c X(1-X)=0,
$$
so $Y Z=c$. The three inner-product signs can be chosen independently because each pair shares just one coordinate. Equality of Gram matrices supplies a common orthogonal transformation, and the coordinate measurement excludes the transformed triple. This example is a limitation of the prescribed-answer argument. It makes no claim of a game or of a single family of four opposite measurements.

## Reproduction

Run `python3 -B verify.py` and `python3 -B pin_example.py` here. Both use the standard library with assertions enabled. The polynomial comparison assumes the established Round 60 cap and its analytic factors. Replay those prerequisites with `sh ../../round60/stronger/replay.sh`.
