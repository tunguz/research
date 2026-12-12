# Two Alice directions of unrestricted degree

Let Alice have five inputs and Bob at most eight. Use a full finite rank-one refinement, merging parallel slots within each input. Assume no direction occurs at different inputs of the same party and, apart from two Alice directions $x,y$, every direction on either side has at most two perpendicular partners. We refer to $x,y$ as hubs. The search uses no upper bound on the number of POVM outcomes or any restriction on the shared qutrit state.

The [common-marginal reduction and singular case](../../round45/bounds/PROOF.md#reduction-to-a-finite-cover) let us work with vectors whose outer products sum to $I$ for every Alice input and $G>0$ for every Bob input. Join perpendicular pairs. The graph is free of four-cycles, since distinct rays in dimension three have a unique common perpendicular. Every input has at least three slots. A word selects one Alice slot per input. It hits every Bob slot joined to a selected slot. If there is no deterministic response on the support, each word must hit some whole Bob input, which we say blocks that word.

When $p,q$ hit a whole Bob input together, $p^\dagger Gq=0$ by expansion in that input. No other input can then have exactly one slot missed by both. Every Bob input has a slot missed by $p$. If only one is missed, it is proportional to $Gp$, so this can happen in at most one input for each $p$. If this singleton occurs, no other input can have just two slots missed by $p$ and both hit by one ordinary Alice direction $q$. That would imply $q^\dagger Gp=0$, requiring a third hit by $q$ at the singleton.

## Thirteen ordinary positions

Select three answers from each Alice input, including both hubs. The lists serve as a combinatorial restriction. Quantum tests below restore full measurements. Let $r$ be the number of inputs containing the hubs. They are at inputs $0,r-1$. Deleting the two hubs leaves ordinary lists of sizes $1,3,3,3,3$ or $2,2,3,3,3$. No deterministic response on the reduced lists is possible either. The [chain argument](../../round46/sparse/PROOF.md#paths-and-cycles) with total deficit two requires a cycle of length $1\bmod3$, hence at least one cycle with half-length $2\bmod3$.

[merge.cpp](merge.cpp) pads each ordinary position to degree two with fresh Bob leaves. Ignore all Bob positions without any ordinary neighbour for now. The components are paths with Bob leaves at both ends and cycles of half-length at least three. List all multisets of components satisfying the cycle bound and colour the ordinary positions by input. Path reversal, cycle rotation and reflection, reordering equal components and renaming like-sized inputs preserve the problem. At each component use only colour permutations preserving the earlier components up to their own symmetries. A lexicographically least encoding passes these tests.

First cover all words avoiding both hubs. In a smallest remaining hit set branch on every subset of at least three positions as a whole Bob group. Remove all words containing this subset and remove the group's positions from the remaining hit sets. Reject a remaining set of fewer than three positions or a need for more than eight groups. A true cover always supplies one branch at the pivot, using real hits. Write $B$ for the groups retained. Test the zero versus single nonzero term condition for pairs of ordinary slots.

Now cover words choosing $x$ alone. In each still-unblocked word either mark all missed positions of a group in $B$ as hits of $x$, or choose from unused ordinary hits the **entire** nonempty residual of a new group after removing hits of $x$. Denote the forced marks by $X$ and the list of residuals by $E$. The marks on $B$ must be on degree-one ordinary columns with distinct neighbours. The singleton and two-hit tests above apply throughout. A residual singleton cannot shrink further, and a forbidden two-hit residual cannot evade the test by shrinking to another singleton. Apply the same procedure independently to $y$ to get $Y,F$.

The two mark sets on $B$ must be disjoint. Overlapping members $e\in E,f\in F$ must come from the same Bob group. Require a partial matching with $e\setminus f$ hit by $y$ and $f\setminus e$ by $x$, satisfying both degree and four-cycle restrictions. Any further slot of such a group must be hit by both hubs. At most one such slot exists in total, and each group needs at least three slots. When $r=1$ the hubs can be exchanged, so order their two records.

[whole.cpp](whole.cpp) checks for a possible joint completion, discarding a record only if none exists. Match additional disjoint pairs of residuals or keep them separate, with at most eight groups overall. An unpaired $x$-residual can be supplemented by any free ordinary singleton columns hit by $x$ and by pure $x$ hits without ordinary neighbours. The same holds for $y$. Try the unique possible extra slot hit by both in any such new group, including matched ones, or nowhere. For pure hits of just one hub it suffices to retain 0, 1 or 2 per group. Beyond two, deletion down to two keeps the minimum group size because the residual is nonempty. Every count of simultaneous misses for the tested pairs stays in the same category 0, 1 or at least 2. Try further optional marks where the corresponding hub's residual is unspecified, with degree and rectangle checks. Test singleton uniqueness and the zero versus single nonzero condition for each hub paired with any selected slot. If a unique simultaneous miss forces $x^\dagger Gy\ne0$ and $r=2$, each word containing both hubs must be blocked by a retained measurement or have an unused ordinary hit available for a further group.

| $r$ | Colourings | Ordinary search nodes | Ordinary covers | Paired records | After completion check |
|---|---:|---:|---:|---:|---:|
| 1 | 205,535 | 462,913,779 | 7,100,111 | 23,948 | 19,055 |
| 2 | 525,120 | 795,554,953 | 11,781,498 | 167,580 | 94,692 |

## Three answers at each Alice input

[simple.py](simple.py) drops any record forcing one probe $Gp$ perpendicular to a whole selected Alice input, impossible by spanning in this branch. This leaves 13,091 and 68,997 records respectively.

A Bob test is specified by one mask per effect, listing Alice answers on which that effect must have zero probability. Keep $B$ with the mandatory marks. For each $e\in E$ use its ordinary columns and one effect labelled $x$, the sum of all omitted effects from that Bob input, possibly zero. Use the analogous tests for $F$. This remains valid when two tests are projections of the same measurement. It blocks all required words if $r=1$.

For $r=2$ also cover the 27 words selecting both hubs. If $x^\dagger Gy=0$, add a binary test on $x,y$. In whitened coordinates the probes $G^{1/2}x,G^{1/2}y$ are orthogonal, so projecting onto one and its complement suffices. A singleton intersection $e\cap f$ forces the inner product nonzero, ruling out this option.

If the inner product is nonzero, every simultaneous residual is nonempty. In particular, disjoint $e,f$ cannot be from the same group. Each overlapping pair gives the exact simultaneous residual $e\cap f$. Elsewhere the residual can be a subset of a group in $B$ after marks, or a subset of an unmatched member of $E,F$. Only positions with a single ordinary neighbour can disappear. In a previously unused group the residual must be chosen from free ordinary positions if it is to block a word. Use a pivot recursion on uncovered words, trying every such nonempty possibility, using a retained group at most once for a new projection and removing used positions from the free pool. An added test consists of the residual columns and two effects labelled $x,y$, obtained by assigning all other effects to a hub hitting them.

A Bob effect with a superset of another's required zeros can be merged into that other effect. Duplicate Bob tests can be omitted. The [canonical labelling](../../round47/heavy/keys.py) reorders measurements and their slots. This yields 1,665 and 16,682 auxiliary games, with 112 common to both cases.

## Additional Alice slots

When some Alice input has more answers, minimize the number of unordered pairs of selected **ordinary** positions with a shared Bob neighbour among all choices of triples retaining both hubs. This count excludes padded leaves. An omitted ordinary answer has up to two hits on old positions. They must be singleton ordinary positions and cannot share a neighbour. Its remaining capacity is padded with fresh positions. Replacing any selected ordinary answer at its input cannot decrease the count. Moreover the new graph must again occur among the paired records before the completion filter. [extend.cpp](extend.cpp) tests these replacements using the graph on ordinary positions joined when they share a Bob neighbour, with input membership. This graph determines the ordinary incidence graph up to the indistinguishable padded leaves. Its canonicalization refines colours by the slots of the same input and adjacent vertices, then branches within a tied colour class, omitting identical twins only.

[trials.cpp](trials.cpp) tries each surviving omitted answer separately. Its old hits cannot also be marked by a hub. To cover additional ordinary words, allow further disjoint triples on unused positions. Taking a triple from a larger group only weakens this test. For words with just one hub, extend that hub's marks and residuals by the same pivot procedure as before. The old hits of the extra answer cannot receive further marks.

| $r$ | Ordinary graph representatives | No extra input possible | One possible | Two possible |
|---|---:|---:|---:|---:|
| 1 | 860 | 8,162 | 4,329 | 6,564 |
| 2 | 4,360 | 42,623 | 24,285 | 27,784 |

There is no record allowing further inputs to grow. An input with candidates need not actually grow. [The hub-input check](HUB.md) treats every record with an actual enlargement of a hub input, including potential simultaneous enlargements.

## Both hubs together, enlarged inputs elsewhere

For $r=1$ and no enlargement at the hub input, [single.cpp](single.cpp) records all extensions of the two independent hub covers for one extra answer $v$ at a time. It applies the same matching and mark tests as the first search, counting incidences to $v$ as well. Use the same fresh column names in both searches for $v$. A true strategy induces one of the 98,912 output lines for each extra answer.

We may break ties in our choice of Alice triples by minimizing the sum, over inputs without a hub, of the larger of the two counts of selected slots perpendicular to $Gx$ and $Gy$ respectively. Suppose all three selected answers at one input are forced perpendicular to $Gx$. At most one is perpendicular to $Gy$ since $Gx,Gy$ are independent. Any extra $v$ with **no old hit** must be perpendicular to $Gx$ too. Otherwise replacing one of the three with $v$ cannot increase shared incidences, and in case of a tie reduces the secondary objective from three to at most two at this input. The same applies for $Gy$. Reject a forced triple of this kind if its input will not be enlarged.

### Tests shared by many extra answers

[regular.py](regular.py) assigns a possible answer type to each extension. A type retains some old hits and some additional test requirements. For each new $x$-residual in the extension, and each group in $B$ whose $x$ marks have changed, take the projected residual and remove all columns hit by $v$. Denote the remaining positions by $T$. They are old positions. The required test is indexed by $(x,T)$, and there is an analogous construction for $y$. A forced perpendicular from the tie rule can use $(x,\varnothing)$ or $(y,\varnothing)$ directly.

For each such test make one effect labelled by the hub, one labelled by **all** types requiring the test and one effect per position in $T$, with the recorded hits of those positions. To see why it works, assign each real extra answer one of its types. Sum effects of the same type on Alice and use null effects for absent types.

* If no answer requiring the test is present, the effect labelled by those types may be the whole Bob measurement, all other effects zero.
* For nonempty $T$, a single column in $T$ identifies a unique actual Bob measurement. Thus all answers requiring this test refer to the same measurement and annihilate every one of its slots outside $T$ that the hub misses. Retain the effects on $T$. Assign all other effects to the hub if it hits them, and to the effect labelled by the requiring types otherwise.
* For empty $T$, all requiring answers are perpendicular to the hub in the $G$ inner product. A single binary test in whitened coordinates suffices for all of them.

This argument does not require a bound on the number of real answers of one type. For a single enlarged input the computation may also enlarge $T$ by an old column certified in the same group and having the same sole ordinary neighbour as a member of $T$. It then retains that effect separately. The other fixed ordinary choices hit these two columns together.

Projected candidates may be separated into branches as follows. For a given hub, two exact residuals sharing an old column must coincide on **all** old positions. When two labels conflict, either omit every candidate imposing the first label, or keep only those consistent with it. This covers every true simultaneous assignment of candidate types.

### One enlarged input

Use the tests above, deleting individual hits or test requirements only while every affected word remains blocked. The replay checks the ordinary words directly against $B$. A less constrained type absorbs one requiring all its hits and tests. If an auxiliary input still has more than four answers, split by the conflicting labels as above and repeat the simplification on the resulting subsets. This yields 2,287 distinct encodings and 413 games after relabelling.

### Two enlarged inputs

Apply the residual-label split first. All ordinary words are already blocked by $B$ using only the three unaffected inputs, as checked in the replay. For each pair of candidate types at the two enlarged inputs, test the words choosing both answers and one hub. If these are already covered by the projected tests, the pair may be allowed.

For any remaining word both types have at least one old hit, checked explicitly. Two extras cannot have a common old hit, since the column already has a selected neighbour. Thus each of the two types can represent only one physical answer. The replay tries all pairs of their original extensions. Each can have at most one fresh position. If both have one, try distinct and identified positions. Test disjointness of unequal residuals for the same hub, the matching across hubs, all forced marks, the degree and rectangle bounds, and the minimum group size for a matched pair. For a word containing $x$, the possible sources of a blocker are exhausted by the following list.

1. An exact $x$-residual already hit, or a group in $B$ with legal additional $x$ marks.
2. An unmatched $y$-residual whose positions the word misses can all receive $x$ marks. At least one ordinary hit must be available there or outside the recorded groups.
3. An entirely new group, requiring a free ordinary hit and room in the eight-group budget.

Interchange the hubs for a word containing $y$. These are necessary conditions only. The replay finds **zero** surviving pairs requiring a further word test. Thus the separate projections already suffice on all pairs allowed by this check.

The surviving relation between the two lists contains the product of the actual type sets. Enumerate all nonempty intersections of neighbourhoods on one side and take every vertex on the other side adjacent to the full intersection. This includes a product containing any genuine simultaneous choice. The replay obtains 6,356 products, 1,082 distinct encodings and 415 games after partial relabelling. Finally weaken individual zero constraints while checking coverage of all affected words, then merge dominated answers and relabel. This gives 37 games.

### Exact replay and scope

A repeated simplification combines binary tests sharing a side labelled by $U$. Each probe in the whitened span of $U$ is orthogonal to every probe in the opposite labels by the binary measurement identity. Projecting onto this span and its complement gives one test with the union of those opposite labels. This applies to every summand of a merged answer.

Run `python3 -B verify.py --workers 7` with Python 3.9 or later and a C++17 compiler. The replay regenerates the keys, checks exact archive equality, and verifies multipliers using [integer loss checks](../../round44/PHASES.md) or the [combined feasibility check](../CONSISTENT.md). The reported loss sums are for the auxiliary predicates only.

| Archive | Joint | Conditional | Combined | Least joint or conditional loss sum |
|---|---:|---:|---:|---:|
| [Ternary](ternary.json.gz) | 4,021 | 14,214 | 0 | $17/500000$ |
| [Enlarged hub input](hub.json.gz) | 4 | 0 | 0 | $67261/1000000$ |
| [Hubs together, one other input enlarged](one.json.gz) | 234 | 179 | 0 | $1789/500000$ |
| [Hubs together, two other inputs enlarged](two.json.gz) | 15 | 1 | 21 | $3321/250000$ |

These checks exclude a perfect advantage with both hubs together. They also settle distinct hub inputs when every Alice input is ternary or a hub input has an extra answer. For distinct ternary hub inputs with enlargements elsewhere, the generated records are shared with the separate [one-input](../ordinary/) and [two-input](../double/) calculations.
