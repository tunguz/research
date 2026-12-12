# Round 45 · Mixed measurements and shared-state constraints

**The unrestricted minimum remains open.** There is a new all-state
$5\times8$ exclusion with five Cabello inputs retained. A separate
counting theorem rules out entire classes of mixed measurements. The
search below produced 2,251 distinct labelled supports and exact
exclusions for every one. It found no game below 45.

## Results that hold across whole families

* **[Five retained inputs](anchors/README.md).** Index Cabello's nine
  Bob measurements by a coordinate and a Fourier label. Of the 126
  ways to retain five, all **18** with label frequencies $3,2,0$ exclude
  $5\times8$. Prescribe only the 40 grouped zeros. Alice has five
  rank-one ternary measurements, with bases free. Every Bob input can
  have any finite number of outcomes, with the retained outcomes grouped
  into the three specified blocks. The three other inputs are arbitrary.
  The proof bounds off-diagonal cancellation over a continuous range
  and checks 75 surviving words against three free measurements.
  All 84 six-input choices now admit grouped Bob outcomes for this
  Alice profile. The 27 choices of frequencies $2,2,2$ also allow
  arbitrary ranks on Alice's nonzero ternary effects.
* **[Word-count theorem](bounds/GRAPHS.md).** At $5\times8$ or
  $6\times7$, selecting five rays per Alice input with every three
  selected rays independent already gives a classical response for
  any state and Bob POVMs. A conditional Bob ray then annihilates at
  most two selected rays. A spanning triple excludes at most $3/25$
  of the words. The full result only needs a two-target condition on
  selected slots and handles mixed sizes. Under independence of every
  three selected rays globally on each side, it excludes **1,760 of
  3,123** sorted count profiles with 3–5 slots. This is a conditional
  count, unrelated to how many SAT searches timed out.
* **[Necessary multiple incidences](bounds/PROOF.md).** With disjoint
  spanning triples selected from Alice's refinements at $5\times8$ or
  $6\times7$, at least three conditional Bob slots must each annihilate
  two or more selected directions. Either some input consists entirely
  of such slots or at least three distinct inputs have one. This raises
  [Round 44's](../round44/bounds/PROOF.md) bound from two. The proof
  includes longer lists and $4\times11$.
* **[Complete criterion for one input pair](local/README.md).** With
  3–5 reduced slots per side and a freely chosen full-rank state, a
  block is realizable exactly when each row and column has a positive
  entry and there is no all-zero $2\times2$ rectangle. Exact complex
  constructions cover 791 representatives up to row and column
  permutations in six orientations, with transposition giving the rest.
  The state is allowed to vary between blocks. New restrictions in
  this range must use information shared across settings.

## Search with a fixed outcome profile

A 1 denotes a positive probability and a 0 denotes a zero. A classical
response picks one label at every setting, with every crossing entry
positive. We seek supports having no such response. As in
[Round 43](../round43/README.md#model-and-scope), the search for a game
can use a rank-one refinement with linearly independent Hermitian effects
within each setting. It suffices to allow 3–9 slots. The computations
here address 3–5. Arbitrary ranks on **recorded** labels are addressed
separately below.

[profile_sat.py](profile_sat.py) builds one fixed unpadded profile at
a time, retaining the [quotient incidence constraints](../round44/README.md)
including aliases for repeated rays across settings. Each setting has
distinct active directions. There is no ordering of slots in these runs.
We required at least one zero per slot as a search preference imposed
as a hard clause. A slot positive everywhere makes that input unnecessary
for preventing a classical response. Removing it changes the profile.
There is no claim of exhaustiveness even at one fixed profile.

[sweep.py](sweep.py) scheduled every sorted profile at each of the three
shapes. For each party with $m$ inputs the number is $\binom{m+2}2$.
The first pass used two seconds per profile including initialization,
up to 100 proposals, up to 64 classical word cuts per proposal and a
target of one support. A timeout gives no mathematical exclusion.

| Shape | Profiles | First supports | Timed out | Extra supports | Distinct profiles sampled across both passes |
|---|---:|---:|---:|---:|---:|
| 4×11 | 1,170 | 364 | 806 | 360 | 372 |
| 5×8 | 945 | 415 | 530 | 336 | 416 |
| 6×7 | 1,008 | 416 | 592 | 360 | 418 |
| Total | 3,123 | 1,195 | 1,928 | 1,056 | 1,206 |

Every one of the 88 profiles with both 3 and 4 on **each** side and
no 5 yielded a first support. [refine.py](refine.py) promoted one four
to five, separately on either side, for 176 searches of six seconds
each with a target of six supports. All hit the target. This added 11
profiles missed in the first pass. Of the 2,251 distinct labelled
supports, 2,025 use all three sizes somewhere. Permutation-equivalent
supports can count separately. These totals count this round alone.

### Which constraints can be reused?

[transport.py](transport.py) embeds the old labels in the enlarged
settings. A [phase proof](../round44/PHASES.md) pins specified positive
and zero cells. Distinctions between old rays, common zeros and the
chosen amplitude variables remain valid under these pins. A singleton
or two-term sum can change. For every `match` equation, inspect both
summed settings. For `cancel`, inspect the setting containing the two
terms and the particular setting witnessing an empty sum. Require each
new slot there to be zero on at least one of the two endpoints. These
conditions preserve every contributing term and every integer equation.
An extension is forbidden only if all old pins and all these conditions
hold. The SAT clause allows a mismatch on any pin or a pair of new
simultaneous positives. The verifier reconstructs the lifted conditions.

Of the 176 lifted proofs, 42 needed at least one extra condition.
[controls.py](controls.py) gives an explicit counterexample to omitting
it in each orientation. Deleting the last axis from a five-element
frame produces an impossible smaller pattern. Restoring the axis
preserves 17 old pins and breaks the one required absence of a common
term. A valid quantum realization then exists.

The extension solver also guesses which same-side Gram entries vanish.
For $K_{ij}=a_i^\dagger b_j$ the row Gram sum over any opposite
setting is $a_i^\dagger G a_h$, and the column Gram sum has the
corresponding ordinary inner product. A missing common positive forces
zero, and exactly one forces nonzero. The zero graph between distinct
representatives on one side cannot have a four-cycle because the form
is positive definite in dimension three. A row of these Gram bits
is itself the result of probing a measurement with a vector, for
example $G a_i$. Its support and all physical probes must fit the same
[Naimark family](local/README.md). These are necessary tests. The
saved flags are Boolean witnesses to these tests only.

## Exact exclusions of the sampled supports

1. **Reduced supports.** The first pass gave 1,194 phase contradictions
   and one undecided phase test. That support, sweep index 2627,
   fails the [shared-axis test](local/README.md) on just eleven entries.
   The extension pass produced another 705 phase and 351 axis proofs.
   The replay also verifies all preceding feedback cuts in each run.
2. **Arbitrary-rank qutrit effects with exactly the recorded support.**
   [ranks.py](ranks.py) proves 2,248 exclusions by the argument below.
   The remaining three have positive loss certificates. Thus all 2,251
   exact supports fail even with arbitrary ranks.
3. **Any dimension, zeros alone.** [Positive loss](../round44/PHASES.md)
   holds for 1,149 first-pass supports and one additional extension,
   including all three just mentioned. There are 73 joint and 1,077
   conditional Gram certificates. The smallest verified lower bound on
   the **sum** of forbidden probabilities is $425/33554432$. At index
   2627 the bound is $9049/131072$. These certificates permit additional
   zeros. The SDP searches gave no verified bound on 46 first-pass
   supports. Extra SDP runs were restricted to extensions missing the
   arbitrary-rank phase proof. The proof counts overlap.

### Why the phase test can handle higher ranks

Let $A_i$ be the positive Alice effects and $B_j$ the conditional
positive matrices on Alice. Their ranges are orthogonal precisely
at zero cells. On either side, two labels with different supports
have different ranges. Any label annihilating both of them has rank
at most one, since together their nonzero ranges span at least a plane.
Every label has a positive cell, so these ranks are exactly one.

For a rank-one label use its actual vector factor. For higher ranks
choose one generic vector in the range of each matrix. The vectors
can simultaneously preserve every positive cell since each unwanted
vanishing is a proper polynomial condition and there are finitely many.
This gives a single amplitude table $K$ with the recorded support.
The parallel and triple equations use only this vector representation.
For a Gram equation on rows $i,h$ we use the identity
$$
 \sum_{j\in y} a_i^\dagger B_j a_h = a_i^\dagger G a_h .
$$
An absent summand is zero on the full ranges. Every contributing
middle matrix used in a `match` or `cancel` equation must have been
forced to rank one, so its term really equals
$K_{ij}\overline{K_{hj}}$. The identical reasoning applies on the
transpose using Alice completeness. The integer phase cancellation
therefore remains valid. This argument needs the recorded positive
entries, including those distinguishing the ranges.

### Coarsening before a loss test

[compress.py](compress.py) merges an answer into another answer at
the same input if its positive support is contained in the latter.
It alternates the parties until stable. [replay.py](replay.py) checks
the two surjective answer maps and recomputes each merged cell by OR
over the entire preimage. A strategy maps to a strategy by summing
effects on each fibre. Every forbidden merged probability is the sum
of original forbidden probabilities, with disjoint fibres. A verified
lower bound downstairs therefore bounds the original loss from below.
Floating-point optimization only proposes multipliers. The replay
uses integer positive-definiteness tests and exact rational arithmetic.

## Reproduction and next step

Run `./verify_all.sh` here with Python 3.9 or later. No solver is needed
for replay. It checks the archives, finite proofs, controls, manifest and
the Round 44 signed computation used in the anchor proof. The continuous
steps appear in the linked proofs. Checksums protect the recorded data.
The SAT timeouts are observations only.

Optional discovery uses [Round 44's requirements](../round44/requirements.txt).
The following commands regenerate the archives in a scratch copy of
this directory with the same sibling directories. Times and solver
order can change the samples. Use fresh log paths.

```sh
python -m pip install -r ../round44/requirements.txt
python -B test_solver.py
python -B sweep.py --workers 22 --log /tmp/r45-first.log --save runs/sweep.json.gz
python -B refine.py --workers 18 --log /tmp/r45-extensions.log
python -B ranks.py
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python -B strengthen.py --workers 21 --log /tmp/r45-duals.log
python -B strengthen.py --extra
```

**Next experiment.** Search the exceptional geometries directly. In
profiles covered by the graph theorem, a survivor must violate a
selection hypothesis, for example through a repeated direction or a
coplanar triple. Express those alternatives using incidence witnesses
shared across inputs, then run the phase and arbitrary-rank checks inside
the search. The two remaining five-anchor frequency profiles $3,1,1$
and $2,2,1$ provide small test families for these constraints.
