# Round 43 — Searching zero patterns across all states

**The unrestricted minimum is still open.** This round replaces a choice of
spectrum and basis family with a search over binary supports. It also proves
two exclusion results from partial supports. Neither requires a prescribed
state, Alice geometry or spectral interval.

## New results

An **anchor** here is a three-outcome Bob input with a few prescribed
joint zeros and positive entries against Alice's five ternary settings.
Its physical effects and all of Alice's effects may have arbitrary ranks.
The nine reference inputs are the three phases for each of three coordinate
pairs. The coordinate names specify labels.

| Anchors held to partial support | Zeros | Positives | Exact conclusion for the remaining Bob inputs |
|---|---:|---:|---|
| Two complete groups of three | 48 | 12 | No two additional finite POVMs can complete a nonclassical 5×8 game. |
| Any seven of nine | 56 | 28 | No single additional finite POVM can complete one. |

* [Six-input proof](controls/RIGIDITY.md) and [finite checks](controls/rigidity.py).
  For an invertible marginal the 60 entries force Alice's projectors to
  be the signed Fourier construction up to equivalence and force the
  marginal to be scalar. This reduces the conclusion to the earlier
  fixed-Alice minimum of nine, replayed here. Of 270 entries in the six
  inputs, 210 are unconstrained.
* [Seven-input proof](SEVEN.md) and [plane verifier](seven.py). Of the
  36 subsets, nine contain two complete groups. The other 27 are new
  cases beyond that rule. Outside branches giving a classical strategy
  directly, the proof recovers the sign relations among four bases.
  The verifier enumerates 183 possible supersets of the zeros of a
  new conditional ray. In 27 cases none meets every surviving word.
  In nine cases all eligible rays are confined to one line.
* [Active triples](SPLITS.md) and [split enumeration](splits.py).
  With rank-one active triples on Alice and the retained conditional
  inputs, the 48 or 56 zeros **alone** suffice. The finite calculation
  covers 80,919 assignments of coordinate-plane supports. In particular
  all nine groups of eight prescribed zeros determine the entire 5×9
  support in that model.

The remaining inputs in these statements can have any finite number of
outcomes. No result requires that an attempted 5×8 game contain any of
these patterns. Strategies avoiding the partial supports remain open.

## Exact replay

From this directory, with the sibling kits and earlier rounds in place,
run the following command using standard-library Python 3.9 or later.

```sh
./verify_all.sh
```

The script checks file digests, exact control geometry, a reconstructed
witness, all finite steps of the new proofs, the fixed-Alice lower
bound and four archived negative controls. It also runs the discrete
tests, including direct comparisons on all 65,536 binary 4×4 matrices
and 4,096 two-row Gram examples. The continuous arguments appear in
the proof files. The scripts do not formally verify those arguments.

## Model and scope

For any state, let $A_i$ be Alice's effect and $B_j$ Bob's unnormalized
conditional matrix **on Alice**. Both indices include the input.
For every input separately,
$$
 \sum_{i\in x} A_i=I,\qquad \sum_{j\in y} B_j=G,\qquad
 G\succeq0,\quad \operatorname{tr}G=1,\quad p_{ij}=\operatorname{tr}(A_i B_j).
$$
These constraints are exact, including for mixed states. A purification
of $G$ realizes the converse by inverting on its support. See
[the grouped model](COARSE.md) for the explicit construction. An
all-positive rectangle consisting of one answer per input on both sides
is a deterministic winning strategy. The absence of such a rectangle
makes the positive support itself a candidate game.

Two interfaces use this equivalence.

1. **Original outcome labels.** [coarse.py](coarse.py) factors each
   matrix as a sum of up to three rank-one matrices, permitting zero
   columns. It tests an arbitrary exact or partial support with any
   finite number of outcomes, any ranks, and singular or nonsingular
   $G$. It can also impose the game condition by adding a clause for
   each classical strategy it finds. All real polynomial atoms have
   degree at most two. `solve.py --coarse` calls the game version
   after checking applicable exact rules. Use `coarse.py` directly
   for feasibility without the game condition or for SMT-LIB export.
2. **Finding any game at a given shape.** A marginal of dimension one
   or two always admits a classical response by the
   [hemisphere argument](controls/RIGIDITY.md#proof). At full rank,
   refine all effects and conditional matrices to rank-one columns.
   Any deterministic response would coarse-grain to one before
   refinement. In each setting, linearly dependent Hermitian summands
   admit a real relation with both signs by taking traces. Subtract a
   multiple of that relation until the first coefficient reaches zero.
   The sum is preserved. Surviving probabilities retain their zero
   pattern. Repeat to get at most nine active slots, the real dimension
   of Hermitian 3×3 matrices. At least three are needed to span.
   Thus `solve.py --shape M N` covers every finite strategy for the
   **existence** question via profiles with 3 through 9 active slots.
   It allows all these profiles together, ordering settings only by
   slot count. The reduction can change a prescribed coarse support.

For a fixed *refined* profile, `solve.py --mask` permits dependent
rank-one slots and requires all slots active. A three-slot active
measurement necessarily consists of independent columns. Use
[realize.py](REALIZE.md) to test refined feasibility by itself.

## How the search works

[The SAT search](support.py) uses positive-entry and slot-activity bits.
Inactive slots have no positive pairs. Every active row or column has a
positive partner in every opposite input, since each input spans.
A SAT proposal decodes to a support. The following checks either derive
clauses or pass the support to the real solver.

* **Classical responses.** Enumerate words on the side with fewer
  assignments. Intersect their positive neighbourhoods using bit sets.
  If there is an answer at every opposite setting, add a clause
  requiring at least one setting to exclude the word, unless a chosen
  slot becomes inactive. This eliminates a whole family of classical
  rectangles at once.
* **Local dimension.** In reduced frames, two distinct rays on either
  side cannot both be perpendicular to two distinct rays on the other
  side. At most four independent rank-one Hermitian summands lie in
  any fixed complex plane. The corresponding forbidden patterns are
  guarded by slot activity. For a prescribed, possibly dependent
  profile the implementation uses these checks only between triples.
* **Common marginal.** Write $A_i=a_i a_i^*$, $B_j=b_j b_j^*$ and
  $K_{ij}=a_i^* b_j$. For any two rows, the sum of
  $K_{ij}\overline{K_{hj}}$ over a Bob setting is $a_i^*G a_h$,
  independent of the setting. Zero common neighbours in one setting
  and exactly one in another are inconsistent. The transposed rule
  follows from Alice's completeness.
* **Rank.** The full complex amplitude matrix $K$ has rank at most
  three. A 4×4 submatrix with two invertible diagonal 2×2 blocks and
  a zero off-diagonal block contradicts this. The checker needs only
  four nonzeros and six zeros to force a triangular determinant.
  The learned clause negates that conjunction. With `--pair-cuts` the
  solver instead learns that any active zero 2×2 rectangle forces
  the two row rays or the two column rays to be parallel. If neither
  pair is parallel, two orthogonal two-planes would fit in dimension
  three. Parallelism implies equality of the full support rows or
  columns. The converse is never assumed.
* **Exact rules.** The two new anchor tests and
  [previous loss certificates](bench/README.md) can reject partial
  inputs or proposals. They recognize specified label conventions,
  with arbitrary Bob reordering for the new rules. The finite-field
  matcher includes all 5,939 stored Round 17 representatives in their
  archived labelling and two Round 16 twists. A miss has no meaning.
* **Realization.** A surviving refined pattern is tested with
  [complex frame equations](REALIZE.md), leaving the spectrum and
  eigenvectors free. An `unsat` answer blocks only that support.
  An undecided realization stops the search and preserves the candidate.
  For supplied directions the equations reduce to rational linear
  constraints on the weights. In that mode all support bits are fixed
  by exact inner products before SAT proposes an assignment.

With no resource limits and a deciding real-feasibility procedure this
is a finite decision procedure. In practice the number of patterns
is enormous. The solver does not currently produce independently
checkable proofs of arbitrary SAT or nonlinear-real unsatisfiability.

## Running the solver

The search dependencies are optional for the exact replay. The pinned
versions in [requirements.txt](requirements.txt) reproduce the tested
Python 3.9 environment. From this directory run

```sh
python3 -m venv /tmp/pc1816-r43env
source /tmp/pc1816-r43env/bin/activate
python -m pip install -r requirements.txt
python -B -m unittest test_support test_realize test_coarse

python -B solve.py --mask controls/cabello.json --zeros-only --save /tmp/r43-witness.json
python -B reconstruct.py --check controls/cabello.json /tmp/r43-witness.json
python -B solve.py --mask controls/cabello.json --directions controls/cabello_rays.json
python -B solve.py --mask bench/f25.json --zeros-only --coarse
python -B solve.py --mask examples/six.json --coarse
python -B solve.py --mask examples/seven.json --zeros-only
python -B solve.py --shape 5 8 --steps 500 --seconds 60
```

A [mask](examples/seven.json) is a JSON object. `alice` and `bob` list
the outcome counts of successive settings. `rows` contains one string
per Alice slot, with one character per Bob slot, concatenated in setting
order. A `0` requires zero probability, `1` requires strict positivity
and `?` leaves the probability free. `--zeros-only` changes every `1` to
`?`. For a given winning predicate, an allowed pair need not be positive.
The game search tests the resulting quantum support. Classical feasibility
of the original predicate, if needed, is a separate check.

`--screen` stops before real feasibility. `--no-rules` disables both the
signed Fourier construction and the registered vetoes. The default
`--cap 9` for `--shape` covers all reduced profiles. A smaller cap narrows
the search. The refined search uses `--steps` and `--seconds` for proposal
and soft total limits, with `--theory-ms` per real check. Grouped mode
uses `--theory-ms` alone. Zero removes the respective limit.
`--save` writes a JSON report including any returned candidate.

| Status | Interpretation |
|---|---|
| `certified-witness` | An explicit exact strategy checked against the pins and all words. |
| `forced-classical` | The prescribed positives already contain the returned rectangle, in flattened zero-based slot indices. |
| `certified-veto` | An analytic exclusion or archived loss certificate applies. Check whether the rule requires active triples. |
| `screen-survivor` | Passes the enabled discrete checks. Quantum realization is undecided. |
| `solver-sat`, `solver-unsat` | Solver decisions under the selected assumptions. Separate exact checks are required to claim a theorem. |
| `unknown` | The budget ended or real feasibility was undecided. |

## Benchmarks

* **Cabello 5×9.** [Exact controls](controls/README.md) reproduce
  the pinned labelling, 33 distinct rays, 50 exclusions and eight
  private words per Bob input. All 243 words are covered. Every deletion
  admits eight classical Alice words. [Reconstruction](reconstruct.py)
  starts with 72 labelled zeros and the signed Fourier form for Alice,
  obtains Bob's 27 rays by intersecting perpendicular planes, and recovers
  all 405 entries. It also succeeds with Bob inputs and answers reordered.
  This is a structured construction. The separate free-direction Z3
  check on the exact support returned `unknown` in three seconds.
  With directions fixed, the solver recovered rational weights checked
  independently. Even with the analytic rules off, the SAT search plus
  fixed-direction solver recovered the full table from the zeros.
* **Nonprojective control.** A genuinely complex 2×2 example uses
  four-outcome tetrahedral POVMs on both sides and a nonscalar marginal
  with determinant $1/64$. It passes exact realization and has a classical
  strategy, as it should. Grouped tests additionally cover a singular
  marginal, an inactive effect and an effect of rank three.
* **Known exclusions.** All four [5×6 controls](bench/README.md)
  defeat classical responses. Three pass the elementary support checks,
  illustrating the need for positivity. The archived integer certificates
  reject all four even with further zeros allowed. The
  [prior variable-state verifier](../../pc1816-variable-state/verify_short.py)
  separately recovers the fixed-Alice lower bound of nine.

## Unrestricted search log

These runs use `--shape M N --steps 500 --seconds 60` with cap nine,
batch size 64 and default theory limit. The counts are clauses added
over many proposals. They are not a measure of parameter space covered.

| Shape | SAT proposals | Alice and Bob word cuts | Gram cuts | Rank cuts | Result |
|---|---:|---:|---:|---:|---|
| [4×11](runs/4x11.json) | 500 | 6,274 | 50,448 | 31,936 | unknown |
| [5×8](runs/5x8.json) | 500 | 25,436 | 48,198 | 31,936 | unknown |
| [6×7](runs/6x7.json) | 500 | 28,314 | 31,106 | 31,936 | unknown |

The `--pair-cuts` experiment repeated the three budgets using the
stronger parallelism clauses ([4×11](runs/4x11-pairs.json),
[5×8](runs/5x8-pairs.json), [6×7](runs/6x7-pairs.json)). Each run again
stopped after 500 proposals with 31,936 rank conflicts. Each encoding
used 99.8% of the maximum 32,000 rank cuts. No proposal reached the
real solver in any of these six runs. The extra clauses have no
demonstrated advantage here, so individual minor cuts remain the default.

The bottleneck is generating supports compatible with rank three.
A next experiment would generate incidences by assigning each new
ray either a single perpendicular neighbour or the line determined by
two independent neighbours, explicitly including the no-incidence
case. That would enforce much of the geometry during generation.
