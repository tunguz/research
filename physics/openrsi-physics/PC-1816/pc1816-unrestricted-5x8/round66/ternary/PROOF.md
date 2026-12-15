# A ternary input against seven long inputs

**Claim.** Suppose Alice has one input with three directions and all seven other inputs at 4×4 have at least five directions each. Then any strategy with no deterministic response in the joint support must have an answer on that ternary input forcing a single compatible reply on a Bob input. Exactly one such answer exists. This argument gives a necessary condition independent of the broader four-input rigidity question.

Count distinct directions after omitting zeros and merging parallel effects within an input. In a counterexample all nonzero effects already have rank one by [Round 61](../../round61/slots/FILTER.md). A hit is a zero joint probability. An arrow means a sole compatible reply, with the reply its target. We use the following properties.

* Two answers on one side have at most one common hit, by distinctness across inputs and the invertible Schmidt map. [Round 61](../../round61/slots/PROOF.md) also shows that arrows form a matching, allowing reciprocal pairs.
* An input with at least five directions is called long. A long input receiving an arrow is a star. All but the target lie in a plane orthogonal to that target. Thus a star has only one possible target and by invertibility only one source. Distinct stars on one side have their sources in distinct opposite inputs by [Round 65](../../round65/general/PROOF.md#every-other-input-must-block-through-an-arrow-source). This proves uniqueness in the claim.
* Every answer hits answers on at least two different opposing inputs by the [Round 65 filter](../../round65/purity/FILTER.md).

We prove existence by contradiction. Suppose no answer of the ternary input sends an arrow. We may select sublists and require every word of selected Alice answers to hit an entire selected Bob list. Otherwise that word extends to a deterministic response on the original lists.

## Selecting five directions

For any long input choose five directions. If all but one lie in a plane, take the exceptional direction and four plane directions. Any four of the five that fail to span must be the plane directions. Any opposite answer hitting those four therefore sends an arrow into this input.

In all other cases we can choose five with no four in a plane, keeping **any prescribed set of at most three**. Extend the prescriptions to three. If the three are in a plane, add two outside it. If they span, consider the three planes of their pairs. If there is a new direction outside all three planes, take it and any fifth direction. Otherwise each new direction belongs to just one of the three planes, since their intersections are the three directions already taken. Choose two new directions on different pair planes. Such a choice exists since otherwise all but one direction lie in the same plane. In every case the five span and no four share a plane.

## Case 1. Bob receives no arrows

Select five answers at each long input as above. Each arrow into a long Alice input has a Bob source. Keep that source on its Bob input. Choose one additional Alice answer hit by it on a different input and keep this answer as well. At most one prescription per Bob input and at most three per Alice input are needed. Even in the exceptional plane case we can retain all the prescriptions along with the exceptional direction.

The resulting lengths are 3555 against 5555. A selected Alice answer hits at most three slots in any selected Bob list. A selected Bob answer hitting four slots in an Alice list must be the source of an arrow and must hit some other selected Alice input. Each Bob input has at most one such source. If there is no quadruple hit anywhere, the [3555 bound of Round 61](../../round61/count/PROOF.md) gives an immediate contradiction.

For one Bob input let $B$ count the blocked Alice words. Let $n_j$ count slots hit by exactly $j$ answers from a single long Alice input, summed over those three Alice inputs. Let $P$ count slots hit by two ternary answers. Let $V$ count incident pairs of answers from different long Alice inputs sharing a hit, and $W$ the corresponding count between the ternary input and a long input. Consider the score
$$
 30B-147(n_2+3n_3+6n_4)-282P-21V-20W.
$$
The four costs have budgets $30,3,75,45$ respectively, since any pair of Alice answers can be charged at most once. The sum of the four scores must therefore reach
$$
 375\cdot30-30\cdot147-3\cdot282-75\cdot21-45\cdot20=3519.
$$
Furthermore, writing $N_j=\sum n_j$ over Bob inputs, we need $1\le N_4\le3$ and $N_3\le2(3-N_4)$. A five-element group with a quadruple cannot have a triple, as they would have two answers in common. Every other group has at most two triples. Two triples must share exactly one answer and two further answers chosen one from each of their disjoint parts cannot be extended to a third triple sharing at most one with each.

### The finite check

[ordinary.cpp](ordinary.cpp) uses the [Round 61 mask enumeration](../../round61/count/PROOF.md#exhaustion). For each Bob input the mask of an Alice answer is the subset of its five slots that it hits. Generate every assignment of masks with two or three hits up to permutations, with no pair of slots reused. Try all four placements of the short group. Enforce the lengths and per-group degree limits. Try every multiset of singleton masks padded with empty masks on the first three groups after sorting by free capacity.

On the last group a singleton at a specified slot adds a fixed number of blocked words relative to an empty mask. The cross costs are linear in the singleton count, and the within-group cost on a slot is a convex function of its degree. Thus choosing the greatest remaining positive increment at every step gives an upper bound before imposing the extra restrictions on quadruples. Whenever the bound reaches 801, exhaust all last-group singleton completions, impose the quadruple restrictions and count blocked words by direct enumeration. The largest score found is 906, which also bounds entries below 801. This validates the cutoff since $3519-3\cdot906=801$.

The checker keeps 575 tuples of score and counts after 493,882,066 checks of the first three groups. It records, for each tuple, which of the three pairs of ternary answers have a shared hit, and how many words are blocked separately for each choice of ternary answer. It restores all permutations of the three ternary labels. Try every multiset of four tuples. Reject sums violating the budgets, the triple or quadruple restrictions, or covering fewer than 375 words with multiplicities. A prefix can be discarded if even repeating the largest available score would fall short. Exactly 34 multisets remain. None admits choices of labels with disjoint sets of charged ternary pairs and at least 125 blocked words for **each** ternary answer. This contradicts coverage.

## Case 2. Bob receives arrows, all from long inputs

Remove all such Alice sources, at most one per long input. Keep the ternary list, and on every long Alice input choose four remaining answers that span if possible. Choose five Bob slots per input as before. Every retained Alice answer hits at most three selected slots at any Bob input. If no selected Bob slot hits an entire selected Alice group, the [3444 calculation with a designated star](../../round61/count/PROOF.md#counting-the-192-words-on-3444) applies. Its no-short-triple case uses just the three-hit cap, the designated star and no repeated pair. It gives a contradiction.

Otherwise a Bob slot hits a whole group of four. The original list must have lost its source and all remaining directions must lie in a plane. Since any two of those directions span that plane, the Bob slot hits all remaining answers on the original input. It thus forces the deleted source. By the matching theorem the slot must be the very target of that source, making a reciprocal pair.

Use the Round 61 score for 3444 with coefficient 15 on blocked words. On each long Alice group charge $50,182,332$ for degrees $2,3,4$ respectively. The total for that group is at most 332. A quadruple uses all six pairs. Without a quadruple at most one triple occurs, leaving at most three pairs. Charge 86 per ternary pair and 10 and 8 per long-long and ternary-long cross pair. The four scores must sum to at least
$$
 192\cdot15-3\cdot332-3\cdot86-48\cdot10-36\cdot8=858.
$$
Every Bob input without a quadruple has score at most 286 by Round 61.

At a Bob input with a quadruple, the four selected plane slots must all be hit. Each retained answer hits at most one of them since the deleted source hits all four. Call this its color, leaving it uncolored if it has no such hit. A word blocks precisely when the four colors are all present, since the reciprocal group automatically hits the center. In the reciprocal group each color occurs at most once, as a repeated color would be a second common hit in addition to the center. In each of the two other long groups every color occurs at most three times, since a second quadruple would force a second reciprocal pair at the same star. In the ternary group the cap is two.

[reciprocal.cpp](reciprocal.cpp) enumerates the four color counts on the three groups other than the reciprocal one. It charges 332 for the quadruple, dropping any further center costs for an upper bound. For a color on the reciprocal group, the gain is 15 times the count of completions using the three other colors, less the cross charges with the other groups at that color. Sum only positive gains since each color occurs at most once. The resulting peak is $-254$. Even with three scores of 286 the total is at most 604, a contradiction.

## Verification

Run `sh round66/ternary/verify.sh` with a C++17 compiler. The earlier comparisons are in [Round 61](../../round61/count/verify.sh), and the source and hit lemmas are in [Round 65](../../round65/README.md). This count alone leaves the case of a ternary source open.
