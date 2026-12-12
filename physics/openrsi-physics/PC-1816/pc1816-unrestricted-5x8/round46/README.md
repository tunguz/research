# Round 46 · Repeated rays and coplanar triples

**A game below 45 must have a repeated direction or a witnessed
coplanar triple in any full rank-one refinement.** This round rules
out the complementary case in one argument, independent of outcome
counts and shared state. The unrestricted minimum remains open.
No smaller game was found.

## 1. A dimension-independent theorem

Make one vertex per answer at each input. Join opposite vertices for
forbidden pairs. Assume at least three answers per input and at most
six inputs on one side. If each answer has at most two forbidden
partners in total and there is no all-forbidden $2\times2$ rectangle,
**a perfect quantum strategy implies a perfect classical strategy**.
This holds in arbitrary finite dimension, with any finite number of
inputs on the other side. It also holds if we take the forbidden pairs
to be exactly the zero-probability cells.

The [proof](sparse/PROOF.md) reduces a possible failure of a classical
response to six graphs on whole ternary inputs. The essential feature
is three disjoint long cycles. Classical failures really occur for
some partitions. The quantum part uses 4,198 integer positive-loss
certificates and an exhaustive partition search. The smallest certified
lower bound on the sum of the specified forbidden probabilities is
$43/250000$. This is a minimum over the certificate archive, with no
averaging over questions. It is not a bound for every unrestricted game.

* [Chain argument and exhaustive graph list](sparse/structure.py)
* [Five and six inputs per side, including the path deletions](repeated/CYCLES.md)
* [Long-cycle and three-path enumeration](sparse/verify.py)
* [Separate linear proof for the five ten-cycle partitions](certificate/README.md)

**Qutrit consequence.** A question product below 45 forces the
smaller input count to be at most six. Use the
[full common-marginal refinement](../round43/COARSE.md). A singular
marginal already admits a classical response. In the remaining case
each measurement spans dimension three. Without repetitions, two
distinct rays cannot have two distinct common perpendiculars. Hence
one ray has at least three opposite zero neighbours, which must lie
in its perpendicular plane. Equivalently, when every three slot
vectors on each side are independent, the theorem excludes **all
3,123** profiles with three to five active slots considered in
[Round 45](../round45/bounds/GRAPHS.md), up from 1,760, and also
covers larger full profiles. This conclusion uses all outcomes of
each refinement. The earlier theorem also provides tests on selected
sublists, where deleting outcomes need not preserve completeness.

## 2. Five retained Cabello measurements

[The new proof](anchors/README.md) excludes another **99 of 126**
choices at $5\times8$. Together with [Round 45's 18](../round45/anchors/README.md),
the all-state count is **117**. Alice's measurements are active
rank-one triples with bases free. The five retained Bob measurements
can have any finite number of outcomes grouped into the prescribed
three blocks. Only 40 grouped zeros are imposed. Bob's other three
measurements are arbitrary.

| Frequencies of the three Fourier labels | Choices | All-state result |
|---|---:|---|
| 3, 2, 0 | 18 | Round 45 |
| 2, 2, 1 | 81 | Excluded |
| 3, 1, 1 with different omitted coordinates at the singletons | 18 | Excluded |
| 3, 1, 1 with the same omitted coordinate | 9 | Reduced to real bases and two equal marginal entries |

The last nine are equivalent under relabelling. Unequal entries on
the common coordinate pair and the nonreal part of the equal-entry
family are excluded. A real two-parameter family and its boundary
remain. [Exact verifier](anchors/verify.py)

## 3. Repeated directions and common marginal

* [Correlated word counting](repeated/PROOF.md) handles five selected
  rays per Alice input at $5\times8$ and $6\times7$ with arbitrary Bob
  measurements when every three **distinct** selected rays are independent
  and at most one ray per input occurs elsewhere. It also covers all
  patterns with at most two extra occurrences among such lists, and
  some mixed lengths. Here a repeated direction counts only once in
  the independence test.
* [Alternating matrix products](local/README.md) use the same unknown
  marginal at several measurements. They propagate both zeros and
  nonzeros even when recorded effects have arbitrary ranks. The new
  check independently rules out 2,097 of the 2,251 Round 45 masks,
  including all three missed by the earlier arbitrary-rank phase
  argument. A [five-step example](local/README.md#a-five-step-example)
  shows how the extra equations strengthen the earlier filters.

## 4. Exceptional search

[exceptional.py](exceptional.py) extends the fixed-profile SAT model.
A repeated slot copies both the crossed support and its same-side Gram
row. Every Gram row must have a positive entry in each setting by
spanning. If an opposing probe is positive only on one element of a
ternary frame, it is parallel to that axis. Its ordinary Gram row
must equal the axis's support row. In the other orientation apply the
same rule after whitening by the common marginal. The solver also
uses the [degree and cycle condition](sparse/PROOF.md#a-clause-for-denser-profiles)
on the quotient by repeated directions. The new sparse theorem removes
the branch with no repetition and no degree-three vertex from the free
search.

The [search](hunt.py) treats each party's inputs as triples except
for optionally one four and optionally one five. This gives 16 profiles
per shape. A *plane* in the table means that one representative
annihilates at least three distinct opposite representatives. *Copies*
means that at least two slots represent the same ray. These are the
generator's hypotheses. A proposed assignment need not have a quantum
realization.

| Inputs | Planes without copies | Copies without planes | Both | Total |
|---|---:|---:|---:|---:|
| 4×11 | 384 | 196 | 364 | 944 |
| 5×8 | 384 | 331 | 384 | 1,099 |
| 6×7 | 380 | 305 | 384 | 1,069 |
| Total | 1,148 | 832 | 1,132 | 3,112 |

Each of 144 searches had ten seconds and a target of 24 masks.
As in Round 45, we restricted this sampling to supports with a zero
on every row and column. Of these searches 122 hit the target, 12
timed out and 10 stopped at a candidate needing further checks. Three
timed searches returned no mask. No timeout or individual rejection
closes a profile.

All **3,112 distinct labelled supports** have exact exclusions, including
the ten initially undecided. None equals a labelled Round 45 sample.
The [replay](verify46.py) checks every mask for absence of classical
responses, the incidence quotient, Gram witnesses, the proposed
exceptional features and all learned conflicts. First-pass arbitrary-rank
certificates consisted of 1,727 matrix-product contradictions and
1,256 [phase proofs](../round45/README.md#why-the-phase-test-can-handle-higher-ranks).
The remaining 119 reduced-only proofs and ten pending masks were all
upgraded by [a second pass](complete.py) to 66 higher-order proofs and
63 [positive-loss certificates](../round44/PHASES.md). The latter
include 12 joint and 51 conditional certificates after merging dominated
answers. The proof of every lower bound is by exact integer arithmetic.

## Replay and further work

Run `./verify_all.sh` from this directory with Python 3.9 or later and
a C++17 compiler such as Clang or GCC. Set `WORKERS` to adjust parallelism.
The full run regenerates the graph partitions. It uses the Python
standard library and temporary compiled executables. The continuous
reductions are in the linked proofs. `./verify_all.sh --checksums` only
checks archive integrity.

Optional discovery uses the [Round 44 dependencies](../round44/requirements.txt).
Run in a scratch copy if preserving the pinned samples. Solver order,
timing and proposed multipliers can vary.

```sh
python -B test_solver.py
python -B hunt.py --workers 18 --log /tmp/r46-run.jsonl
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 python -B complete.py
```

**Next step.** Move beyond a yes/no test for one plane. Bound how
few slots can account for all witnessed triple incidences or repeated
rays. Delete those exceptional slots for the combinatorial part, keep
track of the affected input sizes, and use the full measurements in
the quantum obstruction. The real two-parameter family above is a
separate tractable target for finishing the five-anchor theorem.
