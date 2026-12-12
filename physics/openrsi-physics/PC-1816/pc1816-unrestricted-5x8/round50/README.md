# Round 50 · Two repeated directions at degree at most two

At **five inputs against eight**, if a perfect two-qutrit advantage
has no high-degree directions and at most two repeated directions,
then **both repeats must be on the eight-input side, each with
exactly two distinct neighbours**. With at most four inputs on one
side against any finite number, no high degree requires **at least
three repeats**. The shared state and both parties' finite POVMs are
arbitrary. The unrestricted question remains open. No game below
question product 45 was found.

## What is being counted

Use a [full rank-one refinement](../round43/COARSE.md). Combine
parallel terms within each input. Count Alice's measured directions
and Bob's conditional directions on Alice as two separate lists.
A direction is repeated if it occurs at two or more inputs on its
own side. Its neighbours are the distinct opposite directions
perpendicular to it, corresponding to zero probabilities. High degree
means at least three neighbours. Let $R$ count repeats and $H$ count
high-degree directions. Swapping the parties preserves the incidences
and both counts. Singular marginals are covered by the
[small-rank reduction](../round45/bounds/PROOF.md#reduction-to-a-finite-cover).

The [Round 47 result](../round47/README.md) already handles $R\le1$
at $H=0$ in the stated range. This round addresses $R=2,H=0$.
The five-input conclusion holds against at most eight inputs.
At five against five one can choose either side as Alice, so two
repeats are impossible there too.

## Proof coverage

Call the side with five or fewer inputs Alice. A true triple means
that an input has exactly three directions in the full refinement.

| Placement of the two repeats | Range excluded at $H=0$ | Exact checks |
|---|---|---:|
| [All placements at four or fewer inputs](four/PROOF.md) | Any finite Bob count | 248 |
| [Both on Alice at five inputs](alice/PROOF.md) | Any finite Bob count | 3,857 |
| [Split, at most one true Alice triple through the repeat](mixedlight/PROOF.md) | At most eight Bob inputs | 2,988 |
| [Split, at least two true Alice triples through the repeat](mixed/PROOF.md) | Any finite Bob count | 20,839 |
| [Both on Bob with at most three incidences in total](bob/PROOF.md) | At most eight Bob inputs | 31,590 |

The key distinction is between selecting three directions for a
classical obstruction and having a complete quantum measurement.
A selected Alice word chooses an answer at each input. It rules out
a deterministic Bob response only if its neighbours include an entire
Bob input. The searches exploit the path and cycle structure of the
degree-two graph and the common plane of the other answers in true
triples sharing one ray. They then account for additional answers
before using a quantum contradiction. In the two-Bob search, changing
one selected Alice answer can change the contact pattern. The verifier
tests these replacements against the combined list of all profiles.

There are **59,522** auxiliary certificates across the five archives.
An [independent word check](words.py) finds 59,511 distinct encoded
predicates and verifies that every one of their 15,576,813 Alice
words blocks a whole Bob input. Of the certificates, 19,920 are
joint and 37,493 are
conditional [positive-loss certificates](../round44/PHASES.md).
The other 2,109 use the [simultaneous Gram obstruction](../round49/CONSISTENT.md).
All are verified with integer arithmetic. The positive bounds refer
to the auxiliary tests and give no claimed uniform gap for the original
games.

## Replay

From this directory use Python 3.9 or later and a C++17 compiler.

```sh
WORKERS=12 ./verify_all.sh
```

`--quick` starts from the saved Round 47 one-cycle projections in
the split case with at most one true Alice triple, the two saved
projections in the other split case, and the 50,424 saved incidence
graphs in the two-Bob case. It regenerates the subsequent searches
and checks every certificate. `--checksums` checks file integrity
only. The full search includes long first passes.
For the independent word count alone, run `python3 -B words.py`. Individual
commands and counts appear in each proof. The
[integer Cabello control](../round49/control.py) checks 2,822
equations on the known $5\times9$ construction.

[twocopies.py](twocopies.py) adds the new necessary conditions to the
[Round 49 fixed-profile solver](../round49/chain.py), including the
restrictions beyond eight Bob inputs. Apply them to complete profiles.
Set `obstruction=False` for a realization test. Optional
[regressions](test_solver.py) use the [Round 44 dependencies](../round44/requirements.txt)
and run with `python3 -B test_solver.py`. The optional
[certificate search](discovery/README.md) is separate from the proofs.

## What remains

At $5\times8$ with $R=2,H=0$ the unresolved placement has two
degree-two Bob directions $x,y$. An Alice contact can hit $x$ only
(`X`), $y$ only (`Y`), or both (`Z`). At most one `Z` is possible,
since two distinct rays have a unique common perpendicular. This
gives eleven contact distributions up to relabelling. Each space
separates Alice inputs. Inputs without a contact are suppressed.

| Distinct Alice contacts | Distributions still to test |
|---|---|
| Three | `XYZ`, `YZ X`, `Z XY`, `Z Y X` |
| Four | `XXYY`, `XYY X`, `YY XX`, `XY XY`, `YY X X`, `XY Y X`, `Y Y X X` |

These are combinatorial possibilities. Their realizability is unknown.
Start with the four distributions containing `Z`. Every contact still
fits in the three-answer selection, and the common neighbour has no
spare incidence. A replay must include the lower-contact graphs when
testing substitutions. In `XXYY` four contacts belong to one input,
so a triple selection necessarily omits a marked answer.

The other unresolved way to have $R+H=2$ in this range is one
repeated direction and a different high-degree direction. The
[Round 48](../round48/README.md) and [Round 49](../round49/README.md)
results cover coincident exceptional directions and the case without
repeats. The all-state $6\times7$ problem also remains open.
