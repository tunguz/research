# How many answers can extend a fixed pair?

Consider a rank-one support on two qutrits, with four inputs per side. Use [the normalized coordinates](../../round51/geometry/PROOF.md) in which a compatible pair of answers consists of two nonorthogonal directions. Merge parallel terms within each input. We call an answer direction a slot. A partial Alice word hits a Bob slot if some chosen Alice direction is perpendicular to it. The word is blocked if it hits an entire Bob input.

Fix Alice answers $p,q$ on different inputs. At Bob input $y$, let $S_y$ be the slots not hit by this pair. Assume every $S_y$ is nonempty. On either free Alice input call an answer **active** if adding it to the pair still leaves at least one slot in each $S_y$. Let $c$ be the number of $S_y$ with at least two slots.

## The active-list theorem

Assume no ray repeats across the two free Alice inputs, or across distinct Bob inputs. From the two active lists take $m,n$ directions respectively, in either order, with at most four selected directions from each list in any complex plane through the origin. If the sizes reach any row of the table **the pair has a deterministic classical completion**.

| $c$ at most | $m$ | $n$ | Patterns tested | Search nodes |
|---:|---:|---:|---:|---:|
| 1 | 1 | 5 | 3 | 19 |
| 2 | 2 | 5 | 13 | 246 |
| 3 | 2 | 8 | 51 | 14,210 |
| 3 | 3 | 5 | 64 | 11,048 |
| 4 | 3 | 7 | 399 | 1,956,595 |
| 4 | 4 | 5 | 395 | 1,520,878 |

If $c=0$, any two active answers complete the pair. The finite test needs only the stated incidence conditions and holds in particular at arbitrary full-rank marginals when those conditions hold. The conclusion is about the specified partial word. Below we explain how to use the test on unrestricted finite POVMs at $G=I/3$.

### No input-size cutoff

The table applies directly to the full active lists by selecting subsets. For $5\le k\le8$, a list of at least $k$ distinct directions has a $k$-subset with at most four in each plane **unless all but at most $k-5$ directions lie in a single plane**. Indeed take a largest subset with the plane bound. If it has fewer than $k$ elements, every omitted direction belongs to a plane containing four selected directions. Call such a plane saturated. Two distinct saturated planes require at least seven selected directions because their intersection is a single ray. With at most six selected directions the result follows. With exactly seven and two saturated planes, they share one selected ray and their union contains all seven. There is no third saturated plane because it could contain at most one ray from each of the two. If each plane has an omitted ray, replace the shared ray by one omitted ray on each plane. This gives eight directions satisfying the bound, a contradiction. Otherwise one saturated plane contains all omitted rays, as claimed.

Thus already on the original lists, four active answers on one side force at most four on the other or **all the latter in one plane**, in any counterexample. Three active answers force at most six on the other or all but at most two in one plane. In the case $c\le3$, two active answers force at most seven on the other or all but at most three in one plane.

Alternatively, in a refinement reduced to linearly independent rank-one projectors on each input, the plane bound is automatic. Such a reduction preserves each weighted sum and cannot create a classical response, by [the positive-dependence argument](../../round51/fourth/PROOF.md#necessary-conditions-for-a-blocker). Compute the active lists **after** any reduction, since removing Bob slots can shrink them.

## Proof of the finite test

Suppose no completion exists. Every opposite pair of selected active items, one from each free list, must jointly hit all the slots of some $S_y$. No single selected item hits all the slots of any $S_y$. A singleton $S_y$ therefore contributes nothing. A pair of different qutrit directions has exactly one common perpendicular direction. In particular, two different selected items jointly belong to the hit lists of at most one Bob slot, counting all inputs together. This is where we need distinctness on both sides.

Reduce every nonsingleton $S_y$ as follows, using only the selected $m+n$ items.

* If some two slots have no common hitter among the items, keep that pair. Every item hits at most one kept slot.
* Otherwise choose any two slots. They have exactly one common hitter. Keep a third slot missed by this hitter, possible by activity. Every pair of kept slots has a unique common hitter, and these three items are distinct. Indeed any common hitter of two of the three pairs would hit all three, contrary to the choice of the third slot. All other items hit at most one of the three.

Every previously covered opposite pair is still covered after this deletion. Even though more pairs may now be covered, each item still misses at least one slot per input. We may append empty binary coordinates, on which all items hit nothing, to reach the value of $c$ in the table.

### Enumerating the triple inputs

For a three-slot coordinate mark the three items hitting two slots apiece. Marked triples at different coordinates intersect in at most one item. Otherwise the same two items would have a common hit slot twice. Name each of the three slots by the marked item that misses it, so the marks determine all two-slot hits.

[verify.py](verify.py) enumerates all systems of up to $c$ marked triples. Starting from an empty system, append every possible triple satisfying the intersection test. For each ordering of the triples, encode each item's incidences by a bitmask and sort these masks within each list. Minimize over all triple orders. Two systems with the same key differ only by reordering the triples and permuting items within the two lists. Keeping one representative after each extension is sufficient because every further extension is tried.

### Enumerating the remaining hits

[search.cpp](search.cpp) assigns each item a code with one bit per retained slot, at most twelve bits. At an unmarked coordinate an item either hits no slot or hits one of the slots there. At each marked coordinate its two hits are forced. An all-zero code is impossible since the opposite list is nonempty and no opposite item hits every slot of any coordinate.

The recursion assigns the most frequently marked items first. A candidate is rejected if it gives a slot more than four hits in either list. At each assignment it filters every remaining item's codes by two pair tests. The bitwise intersection has size at most one. For items in opposite lists, their bitwise union contains every bit of at least one coordinate. Within either list, items with no marks anywhere are interchangeable, so their assigned codes may be nondecreasing.

**Singleton multiplicities are allowed.** In particular an identical one-bit code may occur four times on one list. Two different slot positions may also have identical single-item hit lists. Neither is merged in this search. A positive control requires four copies of each of two opposite one-bit codes and verifies that the search accepts them. The exclusions use neither a heuristic timeout nor any external SAT solver.

The searches of all 925 patterns give no cover. Hence some pair of active answers leaves at least one available Bob slot on every input, completing the proof.

## Which active lists must occur at $G=I/3$?

Here assume there is no classical response. After normalization both parties' rank-one measurements resolve $I$ on each input. Neither party can have a repeated direction between inputs by the [averaged triple argument](../../round51/fourth/PROOF.md#normalization-and-repeated-directions). Thus the distinctness hypotheses above hold even before reducing the numbers of outcomes.

Take any pair with $h=|p^*q|>0$, using unit representatives and phases so $p^*q=h$. The expansion of this inner product in each Bob POVM shows $S_y\ne\varnothing$. Define the orthogonal unit vectors
$$
 v=\frac{p+q}{\sqrt{2(1+h)}},\qquad w=\frac{p-q}{\sqrt{2(1-h)}}.
$$
For an answer $r$ on either free input, set $x=|p^*r|^2$, $z=|q^*r|^2$. Then
$$
 F_r=(1+h)^2|v^*r|^2+(1-h)^2|w^*r|^2
 =x+z+2h\Re(p^*r\,r^*q)\le x+z+2h\sqrt{xz}.
$$
An inactive answer gives a blocked triple. By the [triple inequality](../../round51/geometry/PROOF.md#the-word-test), $F_r\le1-h^2$ there. On the entire input, summing $F_r$ with POVM trace weights gives $2+2h^2$ and the weights total three. Consequently $h^2>1/5$ forces an active answer on each free input.

Choose now a pair with **largest absolute cross-input overlap on its party**, and suppose $1/2<h<1$. Then $x,z\le h^2$ and $F_r\le2h^2(1+h)$ everywhere. The total trace $T$ of the active answers on each free input satisfies
$$
 T\ge\frac{5h^2-1}{(2h-1)(1+h)^2}>1,
$$
where the numerator exceeds the denominator by $2h^2(1-h)$. Each rank-one effect has trace at most one. Thus each free input has at least two active answers. The same bound holds on the subset where $F_r>1-h^2$, so these extensions cannot even be excluded by a different choice of a single Bob POVM.

### At most two singleton residual inputs

Choose the maximum over **both parties** and call the party attaining it Alice. By the [four-input rigidity theorem](../../round51/geometry/PROOF.md), a perfect advantage at four inputs each would require $h^2>1/2$. If $S_y=\{b\}$, with unit slot direction $b$ and weight $t_b\le1$, then $h=t_b(p^*b)(b^*q)$. The arithmetic-geometric mean inequality gives
$$
 |v^*b|^2=\frac{|p^*b+q^*b|^2}{2(1+h)}\ge \frac{2h}{1+h}=:u.
$$
Rephase the singleton directions so $v^*b$ is real and positive. If there are three such directions, the sum of their components perpendicular to $v$ has nonnegative squared norm. The three pairwise real inner products of those perpendicular components therefore average at least $-(1-u)/2$. Some pair of the original directions has real inner product at least
$$
 u-(1-u)/2=\frac{5h-1}{2(1+h)}>h
$$
because $1/2<h<1$. The directions are on distinct Bob inputs, contradicting the global choice. Thus $2\le c\le4$.

These bounds constrain the free inputs. They leave, for example, pairs with only two active extensions on each input open.

## Replay

Run `python3 -B verify.py` here with Python 3.9+ and a C++17 compiler. The printed pattern counts are grouped by increasing number of three-slot coordinates.
