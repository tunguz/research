# Round 49 · Without repetitions, at least three directions must have high degree

**At five inputs against eight, no repeated direction implies at least
three high-degree directions in every perfect two-qutrit advantage.**
The same implication holds at four inputs against any finite number.
The proof allows all shared states and finite POVMs. The unrestricted
minimum remains open. No game below 45 was found.

## Scope

Use a [full rank-one refinement](../round43/COARSE.md), with parallel
terms at the same input combined. Work with Alice's measured directions
and Bob's conditional directions on Alice. Keep the two lists separate.
Let $R$ count directions appearing at more than one input of their own
party, and $H$ count directions perpendicular to at least three **distinct**
opposite directions. Directions in both categories count toward both.

The [previous result](../round48/README.md) required at least two
distinct directions in the union of these categories. It allowed
$R=0,H=2$ for general states. This round excludes exactly that outstanding
case in the stated range. Equivalently, a perfect advantage requires

$$ R\ge1\quad\text{or}\quad H\ge3. $$

* With at most four inputs on one side the conclusion is independent
  of the number of inputs opposite.
* With five inputs on one side it holds against at most eight opposite.
  Against nine or more, if $R=0,H=2$ then **both** high-degree
  directions must be on the five-input side.
* The all-state $6\times7$ case with one high-degree direction remains
  open. The stronger bound for maximally entangled ternary bases in
  [Round 48](../round48/analytic/PROOF.md) has additional hypotheses.

These counts are properties of a complete refinement. The arguments
do use selected triples for the classical search, but recover the other
outcomes before applying the quantum obstructions. Singular marginals
are covered by the [small-rank reduction](../round45/bounds/PROOF.md#reduction-to-a-finite-cover).

## Proofs

Call the side with five inputs Alice. Each direction has a vertex.
Edges are the zero probabilities, given by orthogonality. Two distinct
rays in dimension three have just one common perpendicular, so there is
no four-cycle. In the absence of repeats, vertices are individual
input–answer slots. After deleting the two high-degree vertices the
graph consists of paths and even cycles. If there is no classical
response, the [chain argument](../round46/sparse/PROOF.md#chain-argument)
forces at least one cycle of length one modulo three. Its length is at
least ten. A witness with just one such cycle must contain both deleted
slots before deletion, and all its other components after deletion
have order divisible by three.

| Placement or branch | Bob inputs | Certificates |
|---|---:|---:|
| [At most four Alice inputs, all placements](four/PROOF.md) | Any finite | 8 |
| [Both directions on Bob](bob/PROOF.md) | Any finite | 3,066 |
| [One on each side](mixed/PROOF.md) | Any finite | 14,113 |
| [Both on Alice, ternary, enlarged hub inputs or both hubs together](alice/PROOF.md) | At most 8 | 18,689 |
| [Separate Alice inputs, one other input enlarged](ordinary/PROOF.md) | At most 8 | 4,844 |
| [Separate Alice inputs, two other inputs enlarged](double/PROOF.md) | At most 8 | 162 |

A **hub** in the proof notes is one of the two designated directions
allowed unrestricted degree. The two-Alice search checks replacements
of selected answers. It finds no projected graph on which three inputs
could all have additional answers. The last two rows exhaust the
remaining placements. With fewer than two hubs the earlier
[one-direction proof](../round47/heavy/PROOF.md) also applies.

One useful way to avoid a large enumeration is to give an auxiliary
game a label for every possible extra answer at one input. Some of
these labels are mutually exclusive in the physical configuration.
A new Bob test required just for a family of labels can use a zero
effect on Alice for absent labels. If the whole family is absent,
Bob can assign the entire measurement to the outcome forbidden on
that family alone. When several labels occur, a shared old column
can identify the same physical Bob measurement for all of them.
The [one-input argument](ordinary/PROOF.md) specifies the conditions
under which this is valid. For two enlarged inputs joint choices
must be checked too.

## Certificate and solver changes

There are **40,882 archive entries**. These are auxiliary tests,
potentially repeated across archives. Of these, 15,312 are joint and
25,359 are conditional [positive-loss bounds](../round44/loss.py).
Another **211** use a [new simultaneous Gram test](CONSISTENT.md).
It requires matrices conditioned on either party's outcomes to agree
with the same joint matrix, and removes forbidden vectors exactly.
An integer linear combination gives a positive definite matrix in
every block, contradicting feasibility. This is a test of perfect play
and does not provide a quantitative loss bound.

[chain.py](chain.py) extends the fixed-profile SAT generator with the
new direction count and a stronger test applicable also at six by
seven. Keep one occurrence per low-degree direction, deleting the
others and all high-degree directions. A classical response in this
restriction would also work on the original support. Thus if no
response exists, some nonempty subset of whole input groups in the
restriction satisfies the Round 46 chain condition. A group emptied
by deletion may itself witness it.

The encoding chooses the groups and orients all induced edges with
in-degree and out-degree at most one. It assigns a consecutive
zero-based position along each path or cycle. An incoming arc must
increment the position unless it returns to zero. A source starts
at zero, and a common start index propagated along every arc allows
only one zero per component. A finite cycle must have a start since
positions cannot overflow. Count every position divisible by three
except a predecessor of the cycle start. A path ending at a multiple
of three is forbidden. This gives precisely the allowed component
weights in the chain argument. Their sum must equal the number of
chosen groups minus one. For example, three ten-cycles and five
six-cycles each have 30 vertices on cycles, but only the first has
the required total weight for ten groups.

Use `obstruction=False` when asking only for a realization.
`witness=False` disables the extra chain encoding. No SAT answer
is used as an exclusion certificate.

## Replay

Run from this directory with Python 3.9+ and a C++17 compiler.

```sh
WORKERS=12 ./verify_all.sh
```

`--quick` uses the saved first-pass projections for the Bob and
split cases. It still regenerates the subsequent cases and checks
all certificates. `--checksums` checks file integrity only. The
[Cabello control](control.py) tests the new formulation on all 43
Gram matrices of the $5\times9$ strategy. All 2,822 equations hold
in exact arithmetic.

Optional [SAT regressions](test_solver.py) use the [Round 44
dependencies](../round44/requirements.txt). They check the new
counts, both cycle examples, small retained graphs against direct
weight enumeration, and the Cabello and mixed-outcome controls.
Numerical [dual discovery](discover.py) uses NumPy and SciPy.
Only the standard library and the compiler are needed for the proof.

## Next question

At $5\times8$ the two remaining ways to have $R+H=2$ are two
repeated directions of low degree, or a repeated direction and a
different high-degree direction. Try $R=2,H=0$ first. Keep one
occurrence of each repeated ray in the degree-two graph. Branch on
which groups contain the other occurrences, exploiting that all
copies have the same two possible neighbours. The new chain test
can reject entire incidence patterns before any spectral parameters
enter the problem.

