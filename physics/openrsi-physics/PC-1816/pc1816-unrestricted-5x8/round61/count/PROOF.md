# Pair counts for 4×4 with unequal list lengths

Use the rank-one refinement, merging parallel terms within each input. At 4×4 a failure of deterministic response implies full Schmidt rank and distinct directions across inputs on either side by [Round 60](../../round60/four/PROOF.md). Compare directions in Schmidt coordinates with one side conjugated. A hit means $a^*G^{1/2} b=0$, where $G$ is the positive trace-one marginal. A pair of distinct directions has at most one common hit on the opposite side. Indeed their images under the invertible Schmidt map span a plane.

**Theorem.** Suppose both parties can select spanning sublists with at most three hits into any opposite sublist, for every selected answer. A deterministic response exists in each of the following two cases, listing the sizes of the selected sublists.

* **4444 vs 5555.** All four Alice lists have four directions each and all four Bob lists have five each. The hit bound on the Alice lists follows from spanning.
* **3555 vs 5555.** One Alice list has three directions and all seven other lists have five.

There is no restriction on the state or on the original numbers of outcomes. The selected lists need not retain positive resolutions of the identity. In particular, selecting a subset cannot invalidate a response because any compatible assignment using the selected answers remains compatible on the original support.

## Consequences for long inputs

Call a list **long** if it has at least five distinct directions. For a long input that has all but one direction in a plane, the exceptional direction is normal to that plane. Indeed the positive rank-one effects sum to the identity. Applying that identity to a normal shows that the single contributing rank-one effect must have the normal as its direction and weight one. A steered opposite answer along the normal then has a unique compatible answer at this input. This is an arrow in the terminology of the [joint measurement constraints](../slots/PROOF.md). The normal is in physical measurement coordinates while the opposite answer is steered by $G^{1/2}$.

Whenever each Alice input has at least four directions and every Bob input is long, some long Bob input in a counterexample must have an arrow into it. More precisely, remove from Alice every direction that has a unique compatible answer at any Bob input. If all four remaining Alice lists still span and each has at least four directions, select four spanning directions at each and apply the 4444 result using the Bob selections below. Thus either one Alice list loses spanning or one drops below four. The [stronger count below](#a-forced-second-arrow) forces arrows into at least two distinct Bob inputs.

If at most one of the eight inputs is short, the [Round 52 count](../../round52/count/PROOF.md) and Round 60 force exactly one short input in a counterexample. Exchange parties to put it on Alice. The theorem gives these restrictions.

* **Four directions at the short input.** At least two long Bob inputs must each have all but one direction in a plane, with an Alice answer steering to its normal.
* **Three directions at the short input.** A long input of this form with an opposite answer steering to its normal is required on at least one side.

To see this, in any long list with all but one ray in a plane, select the exceptional ray and four plane rays. A hit of four must use the four plane rays and therefore have the stated normal, since the exceptional ray together with any two plane rays spans the space. Otherwise one can select five with no four in a plane. First find four with no three coplanar. If the full list already has no three coplanar this is immediate. If a plane contains at least three rays, take two rays outside it. Their span meets that plane in a single direction. Choose two rays in the plane avoiding that direction. The resulting four have no three coplanar. Adjoin any fifth ray to finish. These selections prove the claims by contraposition.

## Local bound

Fix one Bob input with five selected slots. For each selected Alice answer use a five-bit mask of the slots hit. Any two masks intersect in at most one bit, including answers on the same input. Each mask has size at most three by hypothesis. Write $d_{xi}$ for the number of Alice answers at input $x$ hitting slot $i$. In the unequal case number Alice inputs starting at 0 with the short one. Let $m$ be the size of input 0, either 3 or 4. In both cases $d_{0i}\le m-1$ by spanning and $d_{xi}\le3$ for $x>0$ by hypothesis. All four groups are equivalent when $m=4$.

Let $B$ be the number of Alice words whose four masks cover the five slots. Use the following score, with costs at degrees zero and one set to zero.
$$
 D B-\sum_{i=1}^5\left[
 v(d_{0i})+\sum_{x=1}^3 w(d_{xi})
 +C\sum_{1\le x<x'\le3}d_{xi}d_{x'i}
 +C_s\,d_{0i}\sum_{x=1}^3d_{xi}\right].
$$

| $m$ | $D$ | $w(2),w(3)$ | $v(2),v(3)$ | $C$ | $C_s$ | Maximum score |
|---:|---:|---|---|---:|---:|---:|
| 3 | 100 | 420, 1312 | 650, unused | 72 | 92 | 3268 |
| 4 | 62 | 276, 993 | 276, 993 | 36 | 36 | 1268 |

The [C++17 checker](verify.cpp) verifies these upper bounds. The [control](control.py) separately attains them by counting all words on explicit local masks. No realizability of these maximizing systems is required.

### Exhaustion

[systems.hpp](systems.hpp) adapts the Round 52 enumeration. List all masks of size at least two in increasing order. A pair of slot indices may never be reused. Keep a lexicographically least list under slot permutations at every prefix. A least complete list has least prefixes, since a smaller sorted image of any prefix could only become smaller on sorting the whole list and keeping that many entries.

Assign each mask to one of four groups of at most five answers, naming the groups in order of first appearance and minimizing the color sequence under the permutations preserving the system. In the 3555 case, for every assignment try all four placements of the short group, including empty groups. In the 4444 case this distinction is unnecessary. This recovers every marked system even though the symmetry test was performed before marking. Reject masks of size four, excess group sizes and excessive degrees. The remaining positions can be empty or singletons.

Order the groups by number of remaining positions. In each of the first three try every multiset of singletons with zero padding. For the first two, tabulate the number of pairs whose union contains each required subset by a superset sum. For the third, sum these counts over its answers. This computes $N(z)$, the number of triples covering the complement of a proposed last-group mask $z$.

Start with empty masks on the free positions of the last group $x$. Adding a singleton at slot $i$ gains
$$
 D\big(N(\{i\})-N(\varnothing)\big)
 -\sum_{x'\ne x}C_{xx'}d_{x'i}
 -f_x(d_{xi}+1)+f_x(d_{xi}),
$$
where $f_x$ is $v$ or $w$ and $C_{xx'}$ is $C_s$ for a pair containing the short group and $C$ otherwise. The increments at a fixed slot are nonincreasing by the checked discrete convexity of $f_x$. Taking the greatest remaining positive gain until out of room is exact, because each increment requires only its predecessors on that slot and any unused positions may stay empty. No four-cycle can be introduced by a singleton within this local test. Use a sentinel for full slots.

| $m$ | Assignments after size constraints | First-three-group choices |
|---:|---:|---:|
| 3 | 19,048 | 384,598,384 |
| 4 | 5,006 | 45,023,980 |

## Global bound

Sum across all four Bob inputs. Each pair of Alice answers can be charged by at most one Bob slot. In the 3555 case the two cross-group totals are at most $3\cdot5^2=75$ and $3\cdot5\cdot3=45$. In the 4444 case the combined total is at most $6\cdot4^2=96$. For each individual group the slots hitting two or more group members give subsets of its positions with no repeated pair. The checker maximizes the sum of the corresponding degree costs over these systems as well. One five-element group contributes at most 4304, one three-element group at most 1950 and one four-element group at most 1821. Hence the scaled totals are bounded by

$$
\begin{aligned}
100\sum_y B_y&\le4(3268)+3(4304)+1950+75(72)+45(92)=37474<37500,\\
62\sum_y B_y&\le4(1268)+4(1821)+96(36)=15812<15872.
\end{aligned}
$$

There are 375 or 256 Alice words, respectively. In each case the bound is strictly below what would be needed to block them all. Choose one uncovered word and one compatible answer at each Bob input.

## A forced second arrow

**Theorem.** Suppose each Alice input has at least four directions and each Bob input has at least five. At least two distinct Bob inputs must receive arrows in a 4×4 counterexample.

Remove all the Alice sources of arrows into Bob. Select Bob sublists of size five as above. Every retained Alice direction hits at most three selected slots per input. At a Bob input receiving an arrow, label the target the *center*. The source hits the other four slots. By the no-four-cycle condition each remaining Alice direction hits at most one of those four. Thus each mask of size at least two is a pair containing the center. We call such a system a *star*, allowing unused edges or no pairs. By the [matching theorem](../slots/PROOF.md) and the unique unit-weight direction of a long input with a coplanar complement, each Bob input receives at most one arrow.

If there are no arrows we already have the 4444 result. Suppose there is just one, from $a$ to $b$. In the Alice input of $a$ retain three other directions, choosing them to span if possible. At each other Alice input retain four spanning directions. The first group can have three hits on the same Bob slot only if all remaining directions in that input are coplanar, in which case the slot hits them all. It therefore has $a$ as its sole compatible answer. The matching theorem forces this slot to be $b$. Thus a triple from the first group, if any, occurs on the star.

The count below rules out both cases. More generally, at any positive number of arrows, the unmarked Alice lists in a counterexample cannot contain a spanning 3444 selection. With at least two arrows, even dropping the spanning condition on the three-element list is impossible, by the last case below. These conclusions also hold with the parties exchanged.

### Counting the 192 words on 3444

Keep the earlier score formula, with the first group of size three. Call a degree three on this group a *short triple*. There is at most one such slot across all inputs. If there is one, all other degrees for that group are at most one. The three groups of four always have degrees at most three by spanning. Let $n_2,n_3$ count degrees two and three from these three groups, let $P$ count pairs of short answers charged together, and let $V,W$ be the two cross totals multiplying $C,C_s$ in the score. Each group of four contributes at most six pairs, with at most one degree three, since any two three-element subsets of four share a pair. The global capacities therefore include
$$
 n_2+3n_3\le18,\quad n_3\le3,\quad P\le3,\quad V\le48,\quad W\le36.
$$
Use the following prices. In the second row the short cost is identically zero. The two local upper bounds refer to one designated star and each of the other three inputs, where the star restriction is dropped.

| Case | $D$ | $w(2),w(3)$ | $v(2)$ | $C,C_s$ | Star | Other |
|---|---:|---:|---:|---:|---:|---:|
| No short triple | 15 | 50, 182 | 86 | 10, 8 | 39 | 286 |
| Short triple on designated star | 30 | 98, 463 | 0 | 16, 6 | 549 | 662 |

Since $w(3)\ge3w(2)$, total charges are at most
$$
 Q=3(w(3)+3w(2))+3v(2)+48C+36C_s.
$$
The four scores must sum to at least $192D-Q$. The first row requires 858, so the star score must be at least 0 and every other score at least 247. The second row requires 2505, giving minima of 519 and 632.

The [verifier](verify.cpp) uses the same local enumeration and greedy maximum as before. On a star, discard systems in which masks of size at least two are not all pairs with a common slot. Whenever the optimum for fixed choices of the first three groups reaches the required minimum, enumerate **every** last-group singleton multiset with empty padding. Keep the local tuples
$$
 (\text{score},n_2,n_3,P,V,W)
$$
that reach the minimum, counting all 192 words directly as a cross-check. In the second row require the short triple on the designated star for these saved tuples, allowing the local upper bound itself to ignore that requirement. Save the separate pair and triple counts for each of the three groups of four, and the six individual cross totals, in every labeling of those groups.

The [joining step](profiles.hpp) tries one star tuple and every multiset of three other tuples, including repetitions. It enforces the five global capacities above and tests whether the sum of scores **plus the actual recorded charges** reaches $192D$. A partial tuple sum can be discarded when even the maximum remaining scores cannot reach $192D-Q$. For each surviving combination, try all recorded labelings independently at each input. Check that each group of four uses at most six pairs and one triple and that each individual cross total stays within the product of the corresponding group sizes.

| Case | Star tuples | Other tuples | Aggregate combinations | After separate group limits |
|---|---:|---:|---:|---:|
| No short triple | 25 | 763 | 127 | 0 |
| Short triple on designated star | 4 | 48 | 0 | 0 |

Finally, if there are two stars and a short triple on some other input, use the second prices. The unrestricted input allowing the triple has score at most 1434. The two stars with short degrees at most one score at most 96 apiece. The last input scores at most 662. Hence
$$
 30\sum_y B_y \le 1434+2(96)+662+3255=5543<5760.
$$
This covers the promised relaxation with two stars. Nothing here excludes arbitrary 4×4 instances with two or more short inputs or proves that an arrow must occur for every pair of list sizes.

Run `sh verify.sh` here with Python 3 and a C++17 compiler. The verifier uses four threads by default, adjustable with `WORKERS`. All local bounds and the final strict inequalities use integer arithmetic.
