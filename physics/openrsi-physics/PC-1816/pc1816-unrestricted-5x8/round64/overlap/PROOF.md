# At most 21 hits in two inputs against two

**Theorem.** In a 4×4 two-qutrit counterexample with four distinct nonzero directions per measurement and no forced replies, **every choice of two Alice and two Bob inputs has at most 21 zeros among its 64 joint probabilities**. The spectrum and positive weights may vary. As in [Round 63](../../round63/README.md), a counterexample means there is no deterministic response in the joint support.

Consider the 8×8 square consisting of the selected answers. It contains four blocks. Throughout, a bit set in a mask means a hit, that is, a zero probability. The [ratio checker](../ratios/PROOF.md) uses the opposite character convention in support strings.

## Complete enumeration for 22 or more hits

[The enumerator](squares.cpp) builds eight row masks. A row has at most two hits in each four-slot group by the absence of forced replies. Apply the following necessary conditions.

* Every column also has at most two hits in either opposing group.
* No two rows share two hits by [invertibility and distinctness](../../round62/coupled/PROOF.md#common-state-rules). Also their union of hit masks cannot have sizes four and three in the two groups, since the common row Gram entry would be both zero and nonzero. Apply both rules to columns.
* At most six rows hit three or more of these eight columns, and conversely. Indeed the [eight-slot theorem](../../round62/gram/PROOF.md#exactly-one-unit-effect-and-one-forced-reply-at-equality) requires a forced reply at equality seven.

Before assigning rows to groups, order by decreasing hit count, breaking ties by decreasing eight-bit mask. For any prefix, stop if even repeating its last hit count cannot reach 22. Each column can be used at most four times. For the first five positions, discard a prefix if permuting columns within their groups or exchanging those groups and re-sorting gives a larger prefix. A largest ordered representative has only maximal prefixes, since adding the unused rows to a larger image and sorting cannot lower its leading entries. Try all 35 partitions into two groups of four up to group exchange. Apply the column tests in those groups. The final representative maximizes the row list over the 1,152 column permutations, sorting the rows within each group and ordering the groups, and also allowing transposition.

There are 6,775 representatives with 22 hits, 124 with 23, and none with more. For each representative [classify.py](classify.py) performs the following successive exclusions. A row of the table counts the **first** reason for exclusion in that order.

| First obstruction | 22 hits | 23 hits |
|---|---:|---:|
| Two-term common Gram signs alone | 1,809 | 39 |
| Add double-hit kernel ratios and longer-sum checks | 75 | 2 |
| Also propagate relations among triples with a common hit | 3,081 | 49 |
| Forced common real coordinates | 1,798 | 34 |
| Full 4×4 extension fails | 12 | 0 |

The first three rows follow from [the exact ratio equations](../ratios/PROOF.md). The last two arguments are given below. The counts are for the specified order of checks and equivalences. They are not counts of feasible quantum configurations.

## How much did the double-hit rule contribute?

[compare.py](compare.py) repeats the tests on the same 6,899 squares, changing one set of equations at a time. Two-term Gram signs alone exclude 1,848. Keeping just two-term equations and adding double-hit ratios raises this to 1,869. The second row of the table above includes longer sums as well, which explains the larger gain there.

Of the 5,051 squares passing the first test, the full ratio checker finds 2,746 inconsistent phase cycles and 461 sums of nonzero terms forced to point in the same direction. The latter split into 456 Gram sums and five sums from triples. This leaves 1,844 squares for the next stages. The 21 additional short contradictions are already included in the 2,746.

On **each** square the decision of the full ratio checker stays the same when the kernel equations are disabled but triple relations and longer sums remain enabled. So the kernel rule gives shorter proofs here, with no additional coverage over those other tests combined. This agreement is specific to this enumeration. The [partial example](../ratios/PROOF.md#a-contradiction-around-four-blocks) exhibits a difference on incomplete data.

## Propagating real projective coordinates

Take the eight physical vectors $a_i$ on one side and the eight opposite steered vectors $S b_j$ in the [Schmidt convention](../../round63/joint/PROOF.md). The zero pattern is unchanged by replacing these by
$$
 u_i=L a_i,\qquad v_j=(L^{-1})^* S b_j
$$
for any invertible complex $L$. Each side has a signed dependence of its eight rank-one projectors with all coefficients nonzero, by subtracting its two positive resolutions after the transformation. Individual vector rescaling only rescales these coefficients by positive numbers.

The test starts with any four rays on one side whose triples are all certified independent. Independence is certified if an opposite ray hits exactly two members of the triple, since the two hit members span a plane missing the third. The four rays can simultaneously be made real up to phase by an invertible transformation. Take the first three to coordinate axes and rescale the axes to put the fourth at $(1,1,1)$. Either side can seed this procedure. No assumption about real measurements or a real state is imposed.

Repeat the following deductions while they add rays.

* A ray hitting two known real rays is the unique normal to a real plane and is therefore real up to phase.
* A remaining single unknown is real by the imaginary part of the signed dependence. With two unknowns, either both are real or the imaginary parts of their projectors are proportional nonzero skew matrices. The latter have the same range, hence the same real normal. The two rays must then hit exactly the same known real rays. Any disagreement forces both real.
* With three unknowns, the checker acts only if each hits a known real ray. After the first rule each hits just one. Identify real skew matrices with real three-vectors by the cross product. For $z=x+iy$ the imaginary part of $zz^*$ corresponds to $x\times y$ up to the chosen sign convention. Thus each of the three unknown contributions is zero or points along its known real normal. If the distinct normals are independent, every normal occurring just once has zero coefficient in the signed relation. Its contributing ray is real. Independence is automatic for at most two distinct normals. For three, use the triple test above.

If all sixteen transformed rays are real, the two positive sums $LL^*$ and $(L^{-1})^*G L^{-1}$ are real. Write $L=H U$ with $H=(LL^*)^{1/2}$ real positive and $U$ unitary. Now $UGU^*=H(L^{-1})^*G L^{-1}H$ is real, hence so is $USU^*$. Also $Ua_i=H^{-1}u_i$ and $U b_j=(USU^*)^{-1}H v_j$ are real up to phase. All four measurements are therefore real in one basis with the state. This is impossible by the [Round 63 two-against-two exclusion](../../round63/real/PROOF.md). Failure of this sufficient test gives no conclusion.

## Extending the last twelve squares

[complete.py](complete.py) fixes each remaining square in the first eight rows and columns of one 16×16 Boolean hit matrix. The last two inputs on each side are free. It again forbids four-hit rectangles and three hits in any row or column of a block. Each answer needs at least two hits by the [Round 61 theorem](../../round61/slots/FILTER.md). For each of the 256 words in either orientation, at least one blocker flag must be true. A flag requires that every slot of that opposing input is hit by at least one of the four choices.

For pairs among the original eight answers, the two new inputs obey the same common-Gram test. If the fixed part forces a zero Gram entry, a free input cannot have a single common reply. For each possible sole reply the clauses forbid hitting the other three slots by the pair while missing that reply. If the fixed part forces a nonzero Gram entry by a singleton, a new input cannot have no common reply. With the two-hit cap this only requires testing all partitions into two complementary pairs. Interchangeable answers and input groups on the free side of each strip are ordered by the lexicographically least row-major realization. The fixed square is unaffected.

[complete.cpp](complete.cpp) uses the [same checked resolution search](../unit/PROOF.md) as the unit-effect profiles. Each extension must reach a level-zero contradiction. A cutoff, satisfying assignment or missing result fails the replay. This last step uses necessary conditions for a counterexample in the full game. It does not claim that the twelve isolated squares have no quantum realization.

Run `sh round64/overlap/verify.sh` from the project directory. The enumeration is regenerated without an external solver or a saved list of survivors.
