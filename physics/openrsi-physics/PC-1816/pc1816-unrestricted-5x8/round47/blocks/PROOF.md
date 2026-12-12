# A single exceptional input pair does not suffice

**Theorem.** In a finite two-player game of question product below 45,
select three answers per input. Suppose every pair of inputs except
possibly one has at most one forbidden answer pair among these choices.
In the exceptional block suppose three allowed cells occupy distinct
rows and distinct columns. Then there is a deterministic perfect
response. There is no condition on the total degrees of the answers
or on quantum realizability.

**Qutrit consequence.** Take the [full common-marginal refinement](../../round43/COARSE.md)
at full rank. For any spanning triples on each side, the matrix of
cross amplitudes in a block is the product of two nonsingular matrices.
A nonzero determinant supplies a permutation with three positive
probabilities. Thus **every simultaneous selection of spanning triples**
in a counterexample must have at least two different input blocks with
at least two zeros each. This allows arbitrary same-side repetitions,
states and finite POVMs. The singular case already has a response.
The [singleton theorem](../geometry/PROOF.md) covers arbitrary triples
when no block has two zeros, without requiring a spanning hypothesis.

## Reduction to shortened inputs

We can add forbidden cells until each ordinary block has exactly one
and the exceptional block $A_0,B_0$ permits only a matching of three.
Number the matched answers identically. Let $M\le N$ denote input counts.
For $M\le4$ choose Alice answers independently and uniformly. Use her
answer at $A_0$ for Bob at $B_0$. Failure there has probability at most
$(M-1)/9$ by summing over the ordinary Alice inputs. At any ordinary
Bob input, the three answers have disjoint sets of Alice inputs
controlling their forbidden cells. If the sizes are $d_i$, the blocking
probability is $\prod_i(1-(2/3)^{d_i})$. Maximizing this and adding over
the other $N-1$ inputs gives bounds $0,1/9,19/27,77/81$ for the four
possible values of $M$. All are strictly below one.

Otherwise pad with unrestricted inputs to $5\times8$ or $6\times7$
before adding the forbidden cells. Try each of the three matched
choices. Fixing one leaves $m=M-1,n=N-1$ ordinary inputs. Some lose
one answer. The others retain three. Each ordinary Alice input loses
a label for exactly one matched choice, determined by its cell against
$B_0$, and likewise on Bob. The total over the three choices is
$m+n=11$. Some choice, renamed zero, therefore creates at most three
binary inputs. Let $a,b$ be their counts on Alice and Bob respectively.

With at most two binary inputs one may shorten further to exactly two.
The first search proves every such residual instance has a response.
With exactly three binary inputs the residual problem alone can have
no response. We explicitly require consistent forbidden cells for the
other two matched choices in the same original game.

## Enumerating the residual problem

The [C++17 search](mixed.cpp) first fills blank ordinary blocks with
one forbidden cell each. It chooses the Alice endpoint at each input
pair. A row partitions the $n$ Bob inputs into two or three classes,
allowing empty classes, according to the forbidden Alice answer.
Ordering classes by their bit masks removes answer permutations.
Exchangeable Alice inputs are sorted separately by size. Permutations
of Bob inputs preserving their sizes and every preceding row identify
equivalent next rows. A least sorted representative passes all these
tests. Any decrease at a prefix would give a smaller sorted array.

An Alice word touches a Bob input when it uses one of these forbidden
Alice answers at that column. Fewer touches than available Bob answers
at every input gives an immediate response. The function `light`
implements this with a virtual first touch at each binary target.

For the other arrays, a Bob input assigns the $m$ controllers to its
two or three answers. It blocks a word precisely when the touches meet
every part of its partition. An empty part makes the input useless,
so replacing such a partition with any nonempty one only increases
coverage. This reasoning also holds after individual contacts are
erased. The code computes word sets for every partition. If a word
can be covered by only one Bob input, remove every choice there missing
it. Then branch on an uncovered word and try each remaining input
and partition that covers it. Every covering assignment has a branch
to follow.

## Restoring the matched block

Use every Alice array admitting residual coverage for $a+b=3$.
During the residual search a cell incident to a deleted Alice answer
could have been filled with either available Alice label. In `restore`
try **every subset** of contacts in each shortened row as actually
belonging to its third answer. Recheck residual coverage after each
erasure. This is necessary since later erasures only remove coverage.
If the deleted endpoint was on Bob, the corresponding residual target
could also have been filled arbitrarily. We choose the original Bob
endpoints anew below.

In the full instance each ordinary Bob input has a partition of the
$m+1$ Alice inputs into three nonempty parts. Again an empty part
would make blocking impossible. For matched label zero the first $b$
ordinary Bob inputs have the extra touch from $A_0$. At each of the
first $a$ Alice inputs the third label is unavailable. On these words
use unique possible killers to narrow the full partitions. Choose the
partitions recursively, prioritizing a remaining label-zero word with
few alternatives, then completing any unassigned columns.

At every node `completion` checks the other two matched choices.

1. For each ordinary Alice word, mark any Bob input which could block it
   with no extra touch, or with an extra touch. Use all partitions still
   possible for that input. Marking a word as possibly covered separately
   this way is a relaxation until all partitions have been chosen.
2. Split the last $n-b$ Bob inputs in all ways between labels one and
   two of $A_0$. Swapping the labels is immaterial, and either part
   may be empty. For each matched choice find every ordinary Alice
   word with no possible ordinary blocker.
3. Each such word must be blocked at $B_0$. Only rows beyond the first
   $a$ can do this. Each of them has six possible forbidden cells
   against $B_0$, three Alice labels times two matched labels. Record
   the cells blocking each word as a bit mask. The recursive
   `possibleHits` chooses a cell of an unsatisfied mask and removes
   all other possibilities in that row. It explores every way to hit
   all masks using at most one cell per row. Unused rows can be filled
   freely.

No full choice survives. This last step retains the dependence of
all three residual games on the original cells.

| Input counts | Alice arrays tested | Beyond light test | Arrays with residual cover | Restorations | Joint tests |
|---|---:|---:|---:|---:|---:|
| 5×8 | 22,711,517 | 64,205 | 1,437 | 2,963 | 2,986 |
| 6×7 | 40,443,131 | 1,009,484 | 60,918 | 120,100 | 298,226 |

Run `python3 -B verify.py`. [The verifier](verify.py) checks the small
bounds and all fourteen parameter cases. [counts.txt](counts.txt)
records $m,n,a,b$, array count, number beyond the light test, residual
search nodes, arrays with a residual cover, restorations and joint
tests. Solver libraries and floating-point calculations are unnecessary.
