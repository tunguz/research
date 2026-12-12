# One high-degree direction on each side

**Claim.** At five Alice settings and any finite number of Bob settings,
a full-rank qutrit support with no same-party repetitions and at most one
direction of degree above two on each side admits a deterministic response.
Any dimension reduction needed for a general state is as in Round 43.
The two distinguished directions may be picked arbitrarily on a side where
none has degree above two.

Run `python3 -B verify.py --workers 6` in this directory. C++17 and
the Python standard library suffice. The optional `--quick` flag uses the
archived marked projections in place of the first enumeration.

## Coordinates and necessary conditions

Use the full rank-one refinement. On Alice's side the effects sum to $I$,
on Bob's side in the dual coordinates they sum to $G>0$ at each input.
Vectors absorb the positive weights. A hit means $a^\dagger b=0$. Distinct
rays on one side have at most one common hit. Denote the two distinguished
rays by $X,Y$ on Alice and Bob respectively. Call all other slots ordinary.
An Alice word takes one slot per input. If no deterministic response exists,
each word must hit all slots of some Bob input, called blocking that word.

For two Alice vectors $p,q$, a whole Bob input hit by their union gives
$p^\dagger Gq=0$. No Bob input can then have exactly one slot missed by
both, by expanding the same inner product. The dual statement uses $I$ on
Alice's side. If $X$ misses just one slot at an input, that slot is parallel
to $GX$ by completeness. This happens at most once. When it does, every
$p$ with $p^\dagger GX=0$ hits the slot.

Select $X$ and 14 ordinary Alice answers, completing triples. Among ordinary
answers give first preference to those missing $Y$, then within either status
to those with $p^\dagger GX\ne0$. Only the last stage will use that tie
break. At any input with a selected ordinary hit on $Y$, all answers missing
$Y$ are selected. They span $Y$ by completeness, and a sole such answer must
be parallel to $Y$. At most one input can have that property. Thus the
numbers of ordinary misses are $k_0=0,1,2$ at the input of $X$, and sorted
$1\le k_1\le\cdots\le k_4\le3$ elsewhere, with at most one among $k_0=0$
and $k_j=1$ for $j>0$. This gives 23 profiles. With a forced sole miss,
a pair of misses at another ordinary input cannot share an ordinary Bob
hit, since it would also have to hit the sole miss and have degree three.

## Enumeration with both marks removed

Delete $X,Y$ from the selected Alice triples and all Bob inputs.
An independent transversal would already be a response. Apply the
[Round 46 chain argument](../../round46/sparse/PROOF.md) to these groups.
A nonempty witness with $k$ groups of total size $3k+e$ must contain
at least $3+e$ entire exceptional cycles of the degree-two graph.
Such a cycle has $5,8,11,\ldots$ vertices of each color, using the
absence of four-cycles. Here $e\ge-2$. At least one such cycle remains.
If there is just one, both shortened inputs belong to the witness,
all witness groups were ternary and every Bob input containing a cycle
slot or $Y$ was ternary. When the selected ordinary degree of $Y$ is at
most two, one can instead delete $X$ alone. Then at least two cycles are
necessary, of which at most one can use $Y$, and that one requires two
selected neighbors.

First omit the ordinary hits on $Y$ too. This preserves all cycles of
the twice-deleted graph because those hits have degree at most one there.
Complete ordinary Alice degrees to two with distinct dummy Bob leaves.
These padded components are cycles and paths with Bob endpoints. There
are no new cycles. The C++ enumeration in search.cpp lists these components
as cyclic or linear words of Alice input names. Component orders, directions,
cyclic origins and permutations of equal-size ordinary inputs are reduced
by lexicographic order. For input permutations the stabilizer of the
preceding words acts at each successive word. In particular, the least
sorted representative of every orbit survives.

For each word of choices across inputs some whole Bob block must lie in
the union of its incident slots. The recursion picks one uncovered union,
tries every subset of size at least three obeying the forced size rules,
and deletes its slots from other unblocked unions. It checks the pair
test against preceding blocks. Reinsert each omitted Alice hit on $Y$
in turn. Its one further incidence is a path endpoint or a fresh slot,
possibly dummy. No two reinserted hits can share it. Cover all newly
available words before proceeding. The local filter on an uncovered word
with fewer than three unused slots requires that this further incidence
complete a recorded group or bring the unused count to three.
This ordering is exhaustive because every intermediate word still
requires a whole physical group.

Finally use the 81 words through $X$. Record more hits of $X$ on already
covered groups, respecting the common-hit restriction. Alternatively take
a new Bob input, recording its complete nonempty residue of slots missed
by $X$ as any subset of the word's unused incidences. Its remaining slots
all hit $X$ and are represented by a placeholder. Reject two one-slot
residues, or a one-slot residue together with a two-slot residue hit by a
single ordinary Alice answer, by the $GX$ test. No bound on the number
of physical Bob settings is used. With $r$ selected ordinary hits on $Y$,
there are at most $28-5-\max(0,r-1)\le23$ distinct occupied columns
among the ordinary Alice rows, since one cycle already saves five.
At most seven disjoint whole groups, or at most twelve groups including
residues of size at least two with one possible exception, can be needed.

The enumeration has 831,705 component colorings and 1,001,623 leaves,
giving 61,429 labelled projections. Two singleton tags for $Y$ and its
ordinary incidence set allow relabelling with the Round 47 routine.
It gives 16,579 marked projections. The visible slot at $X$ and the tag
for $Y$ can be decoded from the singleton tags after relabelling.

## Restoring complete groups and allowing every extra Alice answer

In cases.py, restore all remaining $X$ marks on recorded whole inputs.
At a placeholder, restore each $X$-hit slot also hit by a selected ordinary
answer, possibly including the unrecorded $Y$. An ordinary such column has
just one other hit, by the degree restriction. Use the available incidence
budgets and the common-hit restriction. The remaining pure $X$ slots can be
merged into one or two, retaining at least three slots overall and allowing
no pure slot when the other slots suffice. For the actual strategy a merged
slot is hit only when all its constituents are hit. Thus its recorded hits
still apply to the sum of the effects.

Check the $Y$ miss sets by completeness, including the dual pair test.
Check the $GX$ restrictions and all pair tests on complete inputs. A further
geometric test uses all known $G$-orthogonal partners of a row $p$.
If a Bob slot hits two such partners, its ray is $Gp$, hence it must
hit every partner and miss $p$. The code allows for the unknown $X$
incidence of an unrecorded $Y$ and for ambiguous single positive terms
on merged slots. A pure merged slot hits at most $X$ and one extra under
the one-extra test. If it hits both, it can only be a single physical
slot since two different rays cannot have two common hits.

For every possible extra Alice answer at input $i$, try every incidence
mask on the recorded groups. Its degree is at most two. A column with
two selected hits is unavailable unless it is $Y$. If the input has
selected ordinary hits on $Y$, the extra must hit $Y$. Require the
common-hit condition and the same geometric tests as above. Combine
this extra with every choice of four selected answers elsewhere.
For a word still unblocked, the missing input needs three new incidences
without $X$, and with $X$ it needs one, or two if a one-slot residue
already occurs. Each ordinary row can contribute at most its **spare**
count, two minus its recorded degree. When just the extra and $X$ can
contribute, their $G$-inner product vanishes. A recorded one-slot
residue would then already block the word. These are necessary conditions
even if some unrecorded incidences have already consumed the spare capacity.

An extra mask stands for the sum of the effects of all its realizations.
Absent labels can receive zero effects. A pair of families with mutually
$G$-orthogonal rays admits a binary Bob test. In coordinates after
$G^{1/2}$ the two spans are orthogonal, so project onto one span and its
complement and conjugate the effects back. In particular one test suffices
for $X$ against all forced $G$-orthogonal rows. If every word is blocked
after this enlargement, we have a complete projected game. A row or column
may be merged into another in its own input whose hit set is a subset,
retaining the latter set. This weakens only the prescribed zeros.

Of 81,502 restorations, 58,887 pass the initial checks. After the other
necessary conditions, including the dual pair test on Alice inputs with
no possible extras, 52,595 projections close directly and 4,411 need
the next step.

## Simultaneous extras

The local tests in constraints.py first consider a single extra $v$ in
a word without $X$ still requiring an unrecorded group.

* If only one selected row $p$ has spare capacity, $v$ and $p$ must
  be $G$-orthogonal. Two different such $p$ determine the ray of $v$,
  so two different extra labels forced by the same two $p$ cannot both
  occur. The code branches on compatible presences. If $p$ has spare
  one, $v$ needs both incidences at a common input and every other such
  partner must meet its same third slot. This limits the partners to
  two, with no common previously recorded hit. A hidden $Y$ is checked
  to have fewer than three selected hits here. Conversely if $v$ has
  spare one, two different sole partners would have to hit the same
  two slots, which is impossible.
* With $v,p,q$ of spare one each, all three are forced at the same
  unrecorded input. For fixed $v,p$ every such $q$ hits the same third
  slot, so again at most two distinct selected $q$ work.
* Within equal $Y$ status a selected $G$-orthogonal partner of $X$
  forces every extra at that input of the same status to be
  $G$-orthogonal to $X$, by the selection preference.

The remaining recursion in advanced.py seeks an unblocked word. For a
word using $X$, pure merged slots are already hit. For a word without
$X$ containing a single extra, only that extra could hit any pure slot.
For words without $X$ and with multiple extras the code would flag an
unresolved case if the pure slots could make a difference. None occur.

Call the ordinary participants with positive spare active. All others
are passive. For a passive extra the verifier branches on absence of its
label or availability in this word. It batches alternatives when they
leave a common missed slot in every recorded group, or individually leave
each group incomplete with all other choices fixed. In the availability
branch we need only one passive representative per input because none can
contribute to an unrecorded group. All combinations of the active labels
must now be blocked using only the active users and possibly $X$.

Without $X$, fewer than two active users cannot suffice. When two suffice
their families admit the binary test above. With $X$, no active user is
impossible, and one forces the binary $GX$ test. For larger sets split
participating labels into $G$-orthogonal and nonorthogonal parts relative
to $X$. The former already lose on the binary test. The following arguments
deal only with the latter parts. A label used in a test can be empty, in
which case the new Bob measurement may put its entire effect in the slot
of that label.

For fixed physical participants take the required blocking measurement.
Assign each of its slots to one participant hitting it and sum per
participant. This gives a complete test with one column per participant.
A selected ray or an extra determined by two partners is fixed. For two
active users the same construction works uniformly when a fixed user
has spare one. Its sole missing incidence determines the input, since
neither other user alone could block with $X$. Give $X$ and the fixed
user all their hits. Every realization of the other user must hit the
rest. When both have spare one, the input is common by fixing each in
turn. Exactly two columns remain after $X$, and all choices hit opposite
columns by the same Cartesian product argument.

Two more cases require splitting labels. Refining a label copies all
its previous test incidences.

* For three active users of spare one, or two with spares one and two,
  split any variable spare-one family into up to two labels. If it has
  at most two distinct rays, make them singletons. If it has more than
  two, it can be omitted from the blocking requirement, using zero
  effect in its column. Indeed fix the other users. Their combined
  spare is at most two, so at most two unrecorded inputs can use any
  of their incidences. The variable user cannot block with $X$ alone.
  If the others do not already block, each such input requires a
  particular remaining column. Combined with the variable user's
  existing hit, that determines at most one ray per input. This
  contradicts more than two rays. The argument also works if its
  existing hit is a merged column, by taking a physical constituent.
  Large families can be removed successively by this same argument.
  For each combination of labels the remaining users are fixed, or
  there is one spare-two family facing a fixed spare-one participant.
* With one variable user and fixed users of combined spare two, split
  the variable label according to which of the at most two inputs
  containing a missing fixed-user incidence supplies its block. Within
  each part a single test works by assigning all hits of the fixed
  users first.

An unresolved pattern, ambiguous use of a merged slot or recursion
limit would all fail verification. The 43,843 visited nodes leave none.
The 5,365 projected games are reduced by shrink.py. To merge several
Alice answers into a common submask, the verifier checks that every
word on the other four inputs remains blocked with that single submask.
It repeats the check after processing each input. This preserves zero
constraints by addition of effects. Relabelling and deduplication give
1,444 keys, 956 beyond the 13,157 direct keys. The final 14,113
complete games are tested by exact integer dual replay. A strictly
positive quantum loss in each contradicts the original strategy.
