# Three ternary inputs on each side

Consider a 4×4 obstruction with arbitrary shared state and finite POVMs. Count directions after merging parallel effects and omitting zero effects. Call a directed pair an **arrow** if the target is the sole compatible answer on its input for the source. The target input is called ternary if it has three directions. Count both directions separately in a reciprocal pair.

**Theorem.** If each party has three ternary inputs, there must be at least two arrows whose target inputs are ternary. The two remaining inputs may have any number of answers. In particular three disjoint pairs of ternary inputs with three permutation zeros each are impossible.

## Why there are only two searches

Assume at most one such arrow. [Round 60](../../round60/four/PROOF.md) and [the filtered-triple theorem](../slots/FILTER.md) put us in the full-rank, rank-one case with distinct directions on each side. A forbidden pair is an edge. No two vertices on a side have two common neighbors since their steered rays span a plane. This is the no-four-cycle constraint used in [Round 52](../../round52/count/PROOF.md). By [Round 53](../../round53/triple/STATES.md), or by the [private word bound](../selection/PROOF.md), the fourth inputs have at least four directions on **both** sides. Each answer has a compatible answer on every opposite input by positive completeness.

Write the nine ternary-by-ternary blocks as one 9×9 core. Two hits in a row or column of a ternary block give an arrow. Consequently all ordinary blocks are partial matchings. A matching with three edges excludes another such matching and excludes any other arrow on those two inputs by the [common-marginal cone theorem](../axes/PROOF.md). This is the restriction that uses the continuous state even when only the pattern of zeros is stored.

1. **No arrow inside the core.** If there is an arrow into a ternary input, exchange parties so it starts on Bob's fourth input. Remove that source from Bob's fourth list. At least three directions remain. Every Alice answer still has some compatible Bob answer at input four. Otherwise it originally had the removed source as its sole compatible answer, giving a nonreturning chain of length two, excluded by the [matching theorem](../slots/PROOF.md). Every remaining Bob answer has a compatible Alice answer on her fourth list as well. For the search retain four arbitrary Alice answers and three arbitrary remaining Bob answers. Each retained answer has a compatible partner in the **full lists after removal**, even if that partner is outside the selected sublist.
2. **One arrow inside the core.** Exchange parties and order the core to place its source at the first Alice answer and its target at the first Bob answer. In their block the first row hits columns 1 and 2 (numbering from 0). A further hit is possible only in column 0 since no column may contain two hits. Either there is none, or it is placed in row 1 by relabeling. There is no arrow from a fourth input to a ternary input. Retain four arbitrary answers at each fourth input.

In both searches, every answer available on a fourth input hits **at most one** answer at each opposite ternary input. No positivity or spanning assumption is needed on a sublist. A solution on a sublist gives a solution on the full lists.

## Exhaustion of cores

[replay.py](replay.py) loops over arrays of the nine block sizes, using a special marker for the exceptional block. It enforces the restrictions on three-edge matchings above. It keeps the lexicographically greatest array under independent permutations of rows and columns of blocks, fixing index 0 on each side in the exceptional case. For each column order, sorting the permutable rows suffices. No transpose symmetry is taken here since the retained counts can differ.

[verify.cpp](verify.cpp) generates every partial matching on three by three slots. A size-one matching names its used endpoints and a size-two matching names its missing endpoints. At each ternary input the names are assigned in order of first occurrence across blocks. Previously assigned names are also tried. Inside the exceptional block the source and target are already named, as is row 1 if there is an extra hit. Relabeling the remaining slots to achieve this convention is always possible. Zero- and three-edge blocks name nothing, and all possible bijections of occupied slots are tried. During the search a pair of rows sharing two hits prunes the branch. Rows in the same group cannot share a hit since no block has a column of degree two in this orientation.

## Simultaneous extension

Represent a fourth-input answer by its **profile**, the subset it hits in the opposite core. There are $4^3=64$ possibilities, including the empty set. Discard any profile that shares two hits with an existing row or column on its side. For every possible Bob profile $e$ form a table of Alice profiles $d$ as follows.

* Enumerate all 27 triples on Alice and all 27 triples on Bob. A pair of triples survives when no core edge joins them.
* Keep the Bob triples compatible with at least one surviving Alice triple disjoint from $e$. If one of those Bob triples is disjoint from $d$, then the pair $(d,e)$ **must be forbidden**. Otherwise these two fourth answers together with those two triples give a response.
* Store in `can_reply[e]` the remaining Alice profiles. Take the two projections of this relation as the possible domains. Each actual fourth answer occurs in the projection since it has some partner in the available lists. This is the reason for checking compatibility after the removal in case 1.

Each domain must admit the required number of profiles with pairwise intersections of size at most one. The checker first tests the two domains separately, then tries all ordered multisets for Bob in nondecreasing order. Repeated profiles are allowed when they have at most one bit. Extend each original row by its hits in the selected Bob columns. Extend each fourth Alice profile by the hits forced by the test above. Extra hits may be omitted because omission can only remove four-cycles. Every extended Alice row must share at most one hit with each of the nine old rows. From the survivors try to select four rows obeying the same rule pairwise. Repetition of a row of weight zero or one is allowed. This last enumeration would accept any actual obstruction. Both searches give none.

The separate [control](control.py) shows a limitation of the finite test. With only three selected answers in **both** fourth groups, a four-cycle-free abstract table passes the profile conditions and blocks all 81 words in either direction. Every word has a blocked triple, so this table violates Round 53. It is not a quantum construction.

## Exact checks

Run `sh verify.sh` in this folder with Python 3 and a C++17 compiler. `WORKERS` controls parallelism. Cores are counted with any residual symmetry multiplicity.

| Arrows inside core | Block size arrays | Cores | Cores needing the joint extension test | Survivors |
|---:|---:|---:|---:|---:|
| 0 | 3,792 | 42,039,799 | 95,041 | 0 |
| 1 | 4,347 | 103,320,712 | 280,119 | 0 |
