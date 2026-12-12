# Round 47 · How many exceptional directions are necessary?

**At $5\times8$ and $4\times11$, a counterexample must satisfy
$R+H\ge2$.** This is an all-state result for arbitrary finite POVMs.
A second necessary condition applies at **every** question product
below 45, including $6\times7$. The unrestricted minimum remains open.
No smaller game was found.

## The two numbers

Use the [full rank-one refinement](../round43/COARSE.md). Merge
parallel terms within each input and put one vertex per distinct
direction on each side. For Alice these are measured rays, for Bob
the conditional rays on Alice. Join perpendicular pairs.

* $R$ counts directions occurring at more than one input on their
  own side, counting a direction once however many times it occurs.
* $H$ counts directions with at least three **distinct** perpendicular
  directions on the other side. Such a direction witnesses a coplanar
  triple.

Both counts include the two sides. A direction can contribute to both.
In particular the theorem still allows one repeated direction which
itself has three perpendicular neighbours. The counts refer to full
measurements, with no coordinate library or marginal chosen in advance.

| Hypotheses excluding a perfect advantage | Input range | Proof |
|---|---|---|
| $R=H=0$ | At most six on one side | [Round 46](../round46/sparse/PROOF.md) |
| $R=0,\ H\le1$ | At most five on one side, any finite number opposite | [Two cycles and a free fifth input](heavy/PROOF.md) |
| $R\le1,\ H=0$ | At most four on one side, any finite number opposite | [Repeated-direction argument](copies/PROOF.md) |
| $R\le1,\ H=0$ | Five against at most eight | [Repetition on the five-input side](copies/five/PROOF.md) · [Opposite orientation and extra outcomes](copies/eight/PROOF.md) |
| $R=0,\ H\le1$ with maximally entangled rank-one triples | Any product below 45 | [Common axes](geometry/PROOF.md#maximally-entangled-ternary-measurements) |

The one-high-degree proof deletes that answer in the combinatorial
argument. It forces two long cycles on complete ternary inputs. If
the fifth measurement is still free, the proof reconstructs possible
outcomes by covering the words on the other four. The final quantum
test uses complete measurements throughout.

For a repeated Bob direction, the last branch has 140 projected graphs.
Replacing each selected Alice answer in turn by a possible extra answer
must always give a graph on this list. Enforcing that consistency
leaves 147 candidate extra answers across 30 search leaves. Enumerating
their simultaneous extensions and restoring omitted Bob groups gives
184 further games, all excluded.

The two arguments use **2,008 new integer loss certificates**. There
are 291 direct and 850 auxiliary games in the first, and 160, 347,
176 and 184 games in the repetition proof. The positive lower bounds
refer to the particular games checked, including auxiliary games.
The geometric and combinatorial reductions are in the linked proofs.

## A condition that also applies at six by seven

**Every selection of one spanning triple per input must contain at
least two different input pairs with at least two zeros each.** This
allows any number of repetitions and coplanar triples. The
[underlying classical theorem](blocks/PROOF.md) needs only three
allowed cells in different rows and columns at the one potentially
exceptional block. The prover checks 22,711,517 arrays for $5\times8$
and 40,443,131 for $6\times7$. For arbitrary triples with at most
one forbidden cell per block, a [separate proof](geometry/PROOF.md)
does not require a matching.

## The Cabello five-input test is complete

For rank-one ternary Alice with free bases, **all 126 choices of five
retained Cabello inputs exclude $5\times8$**. The hypotheses are the
40 specified grouped zeros, arbitrary finite Bob measurements and
any shared two-qutrit state. [Round 45](../round45/anchors/README.md)
and [Round 46](../round46/anchors/README.md) covered 117.
[The last nine](anchors/PROOF.md) reduce to one real family. Throughout
that chart except at one point an Alice word survives every Bob input.
At the exceptional point fourteen Bob inputs are necessary and
sufficient. A clique of fourteen words and a matching exact
$5\times14$ construction prove sharpness. That construction has
product 70.

## Replay

From this directory run

```sh
./verify_all.sh
```

This requires Python 3.9 or later and a C++17 compiler such as Clang
or GCC. The verifier uses standard-library Python and temporary
executables. Set `WORKERS` to adjust parallelism. The long single-cycle
enumeration can take several minutes. `./verify_all.sh --quick` reads
the 140 archived projections in place of regenerating that enumeration.
Both modes repeat the whole-measurement checks and integer loss proofs.
`./verify_all.sh --checksums` checks file integrity alone.

[solver.py](solver.py) extends the [Round 46 model](../round46/exceptional.py)
for reduced profiles of three to five slots. It counts repeated roots
and distinct opposite neighbours, and enforces the two-block rule on
full inputs. For selected triples the extra condition is guarded by
an explicit matching. Call `Structural.triples(A,B)` to add another
selection. Set `obstruction=False` for realization-only controls.
The optional `python -B test_solver.py` uses the
[Round 44 dependencies](../round44/requirements.txt). It checks both
orientations, the scope restrictions, mixed sizes and Cabello's
$5\times9$ positive control. No SAT status is used in the theorems.

## Next experiment

At $5\times8$, investigate $R=H=1$ first when the repeated direction
is the high-degree direction. Deleting that direction once per
affected input leaves binary or larger groups. The shared plane of
its companions and the requirement of two blocks with multiple zeros
can now be used together. The other next cases are two different
high-degree directions without repetitions and two repeated directions
without a high-degree direction. At $6\times7$ the all-state
single-direction cases are still open.
