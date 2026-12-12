# Two repeated directions on Alice

**Theorem.** Let Alice have at most five inputs and Bob any finite number. In a full rank-one refinement of any shared two-qutrit state and finite POVMs, merge parallel terms within each input. Suppose exactly two Alice directions occur across different inputs, no Bob direction does, and every direction has at most two distinct perpendicular partners on the other side. Then the support admits a deterministic response.

The [singular case and common-marginal reduction](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover) leave vectors whose rank-one matrices sum to $I$ at each Alice input and to $G>0$ at each Bob input. A deterministic response here gives one on the original answers. All lists have at least three slots. We can add generic orthonormal bases on Alice to reach five inputs, avoiding all listed directions and all incidences with the finite opposite list.

A selected Alice answer **hits** the Bob slots perpendicular to it. A word chooses one answer at each Alice input. If no response exists then each word hits some whole Bob input, called a blocking input. We work under this assumption. For any Alice pair $p,q$ hitting a whole input together,
$$
p^\dagger Gq=\sum_b(p^\dagger b)(b^\dagger q)=0.
$$
No other input may then have exactly one slot missed by both. The relation of forced zero inner products has no rectangle, since two distinct probes $Gp,Gq$ have just one common perpendicular ray. The original hit graph on distinct directions also has no rectangle.

Write $x,y$ for the two repeats. Neither can occur on more than three inputs. For example, choose $x$ at every occurrence. If there is just one other input, spanning lets us choose $p$ there with $p^\dagger Gx\ne0$. This word cannot be blocked. Nor can a word consisting only of $x$.

## Choosing three answers

Call an original input with three distinct answers a true triple. Such an Alice input is an orthonormal basis, since its three columns multiply their adjoint to $I$. At most one true triple contains both $x,y$, since two would have a third repeated direction. A **four-answer input** below means specifically an input consisting of $x,y$ and two ordinary directions. All other inputs larger than a true triple have at least three ordinary directions.

Retain every true triple. At the four-answer inputs retain the two ordinary directions and one repeat. Elsewhere start with three ordinary directions. Let $p,q$ count true triples containing $x,y$ respectively. The following choices cover every case, after exchanging $x,y$ where necessary.

* If $q\le1$, assign every four-answer input to $x$. If $q=0$ and such inputs exist, reassign one of them to $y$. If $q=0$ and no such input exists, include $y$ at any one of its inputs in place of an ordinary answer. Now $y$ occurs exactly once in the selection. Each selected input containing $x$ is a true triple or will be completed by the single extra copy of $y$.
* If $p,q\ge2$, there is at most one four-answer input by the multiplicity bound. If present it forces $p=q=2$, and we assign it to $x$. Otherwise order the repeats so $p\ge q$. The selected multiplicities $a,b$ and common input count $c$ give exactly the possible profiles $220,221,320,321,331$ as upper cases. Here $abc$ denotes the three digits, and $a+b-c\le5$. Only the two $32c$ profiles can require an omitted copy at a four-answer input. In either profile the search allows this possibility separately at each selected $x$ input not containing $y$.

The selected triples need only witness the combinatorial obstruction. **All quantum tests below use full measurements**, allowing sums of effects and null answers.

## No repetition retained

If the first choice retains $x$ at most once, the [chain argument](../../round46/sparse/PROOF.md#chain-argument) requires three exceptional cycles, each of length one modulo three in the degree-two graph. Each has at least five Alice vertices. All fifteen selected Alice positions are therefore saturated on three ten-cycles.

There is no extra direction absent from the selection. Replacing one selected slot at its own input by such a direction again forces fifteen saturated cycle vertices. Both Bob neighbours of the removed slot are adjacent to untouched positions. They need the replacing direction to recover degree two, contrary to uniqueness of the common perpendicular. Consequently both $x,y$ occur once in the selection and every extra slot is a copy.

Retain just the Bob inputs which block a selected word, still with all their answers. Every slot of these inputs must be a cycle slot, and the same chain bound requires all fifteen. The witnessing whole groups in the chain bound have zero excess above size three because three cycles are the maximum. Thus they supply five complete Bob triples. The [Round 46 enumeration](../../round46/repeated/CYCLES.md) gives five representatives. For each selected ray try one or two additional occurrences, checking the words with each added answer separately. There are 32 surviving lists of extra occurrences. Pair these for two different rays and check all simultaneous words. This gives 69 placements and 53 games after relabelling.

## Retained repetitions

The [chain bound with deleted copies](../../round46/sparse/PROOF.md#a-clause-for-denser-profiles) gives at least $3-D$ exceptional cycles when the excess occurrences removed total $D$. On either side the sizes of such cycles are $5,8,11,\ldots$. Pad each distinct selected Alice direction with fresh Bob leaves to degree two. Positions without selected neighbours cannot be in any group blocking a selected word. In the padded graph each component is a cycle or a path with Bob leaves at its ends.

### Just one retained repetition

Suppose $x$ occurs $r=2$ or $3$ times and $y$ just once. Deleting all but one selected $x$ requires at least $4-r$ exceptional cycles. Also choose $x$ on all its inputs, remove those inputs, and remove its at most two neighbours from Bob. Nonempty disjoint groups remain. They have no response, so an exceptional cycle must survive outside the selected $x$ inputs. [one.cpp](one.cpp) marks this cycle first and lists the remaining component sizes as a multiset. The $16-r$ distinct directions reach at most $2(16-r)-5(4-r)$ Bob positions, at most 21. Thus even seven whole Bob groups suffice as an upper bound in this search. Private-plane checks wait until the placement of $y$ is known.

### Both repetitions retained

There are $17-a-b$ distinct directions, hence at most 26 reached Bob positions. At least $5-a-b$ exceptional cycles are required. If $b-c\le1$, choosing $x$ at every selected occurrence leaves at most one $y$ and again forces an exceptional cycle outside the removed inputs. Apply the corresponding condition for $a-c\le1$. [search.cpp](search.cpp) checks these conditions.

The other two directions of each **true** triple containing $x$ are its private directions. With at least two such triples these directions are distinct and all lie in $x^\perp$. Two sharing a neighbour would force that neighbour perpendicular to the full plane and thus to at least four different directions. This is impossible. Moreover the forced $G$-orthogonality graph among these private directions must be a matching. Two neighbours of a private $p$ would span the plane and force $p^\dagger Gp=0$. Apply the same tests to the true triples containing $y$. If an $x$ input is to be completed by $y$, leave it out of the private tests.

### Whole Bob groups

Both searches colour Alice positions by input with one symbol for each retained repeat. Cycle rotation and reversal, path reversal, permuting equal unmarked components and renaming inputs preserving the repeat pattern are symmetries. Exchanging repeat symbols is allowed when the corresponding input sets are exchanged. For each component, retain a least word under the symmetries still preserving the preceding components, and order equal unmarked components. A lexicographically least representative satisfies these conditions.

One can restrict the two-repeat search to words selecting neither repeat, one throughout its occurrence set, or both throughout their union. Each repeat has an input without the other, so simultaneous choices can use both. Replacing redundant ordinary choices in an original word this way only shrinks its hit set. Hit sets containing other hit sets can be dropped.

Choose a smallest remaining hit set and try every subset of size at least three as an entire Bob group. Remove covered words, deleting the group's positions from all surviving sets. A remaining set of size below three fails. Following a real cover always gives a branch because a group blocking the pivot lies entirely within its hits. All retained groups along that branch are whole and disjoint. No dummy leaves are needed there. The two-repeat search also tests the forced inner products, single nonzero terms, rectangles and private matchings above.

| Profile | Colourings | After structural checks | Search nodes | Leaves | Records for extension |
|---|---:|---:|---:|---:|---:|
| $r=2$ | 21,825 | 21,825 | 4,172,310 | 11,423 | 11,423 |
| $r=3$ | 9,586 | 9,586 | 213,738 | 8,296 | 8,296 |
| 220 | 5,980,021 | 853,693 | 56,361,110 | 31,583 | 5,143 |
| 221 | 7,748,560 | 2,361 | 777,961 | 564 | 254 |
| 320 | 12,297,967 | 3,219,892 | 35,476,146 | 116,246 | 12,263 |
| 321 | 2,760,051 | 4,077 | 65,487 | 110 | 91 |
| 331 | 2,762,479 | 5,786 | 55,050 | 349 | 0 |

## Completing the selected Alice measurements

[classify.cpp](classify.cpp) tries each possible extra answer individually, testing all words on the other four selected inputs. For a copy, use the same padded hit list as its original. A distinct new direction can hit at most two old positions, both of degree one. Two old hits cannot share a selected neighbour. Append fresh positions to bring this direction to degree two.

If any word remains unblocked by the retained Bob groups, a new whole input must be contained in the remaining hits on unused positions. Run the same pivot procedure using **triples** here. This is a necessary test only. An actual additional cover can give a triple out of each group, which still blocks all its formerly blocked words. The test has no fixed limit on the original number of Bob settings.

The following finite facts are verified in [verify.py](verify.py).

1. Every surviving copy candidate is already covered by the retained groups. In the one-repeat search try each non-$x$ position as $y$, adding one or two surviving copies. Use the private-plane checks on the $x$ triples without added $y$. An extra $x$ may occur at the other inputs up to total multiplicity three. In the two-repeat search keep only the declared four-answer completion if one was required and allow other copies only outside the selected repeat inputs.
2. Outside the fixed triples and the declared four-answer inputs, there is at most **one** surviving mask of a new ordinary direction, counting all eligible inputs together. It too is already covered by the recorded Bob groups.
3. The same groups block **all simultaneous choices** among the added answers, checked by direct enumeration.

Keep the possible ordinary mask even if it is absent in the true strategy. Sum all real extra effects with that mask into its single answer, using zero if absent. This preserves the required zeros. The added copies have the same recorded zeros as their original direction. The absence of a need for any further Bob groups explains why the result holds for every finite Bob count.

| Profile | Placements without a fresh mask | With one fresh mask | Encodings | Games |
|---|---:|---:|---:|---:|
| $r=2$ | 11,777 | 112 | 9,463 | 1,880 |
| $r=3$ | 1,470 | 0 | 1,122 | 285 |
| 220 | 9,095 | 68 | 5,682 | 1,565 |
| 221 | 254 | 0 | 216 | 60 |
| 320 | 771 | 0 | 177 | 26 |
| 321 and 331 | 0 | 0 | 0 | 0 |

## Exact replay

Run `python3 -B verify.py --workers 7` with a C++17 compiler and Python 3.9 or later. It regenerates every case, uses [Round 47 labelling](../../round47/heavy/keys.py), checks exact equality against [the archive](loss.jsonl.gz), and verifies the [Round 44 integer certificates](../../round44/PHASES.md). The 3,816 games in the last table overlap the 53 three-cycle games in 12 keys. All **3,857** distinct auxiliary games have positive loss bounds, with 3,255 joint and 602 conditional certificates. The smallest certified sum is $13/62500$ for the auxiliary predicates. This excludes a perfect strategy of the claimed form.

For optional discovery, `--export FILE` also writes the sorted keys accepted by [the proposal script](../../round47/heavy/propose.py). Replay requires no floating-point solver.
