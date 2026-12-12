# Round 44 — Generating qutrit incidence patterns

**Cabello's nine measurements are uniquely optimal for his five Alice
bases.** This round reconstructed them from Alice alone and proved
the equality case over all shared two-qutrit states and finite Bob
POVMs. The unrestricted PC-1816 minimum remains open.

## Exact results

1. **[Fixed Alice, uniqueness at nine](fixed/README.md).**
   A support with no deterministic response at nine Bob inputs forces
   a pure maximally entangled state. Up to a common Bob unitary, input
   and answer relabelling, proportional splits and null outcomes, Bob
   must use the nine Cabello bases. The generator identified 85 possible
   individual zero sets and constructed a library of 158 bases from
   Alice's 15 rays. It recovered the nine useful bases without any
   Bob data or target zeros. The separate all-state proof uses 22 new
   seed mixtures. They reduce 4,212 candidate eight-private-word blocks
   to 27. Only four partitions remain, all forcing $G=I/3$, and exactly
   one partition survives there.
2. **[Any six retained inputs exclude 5×8](signed/README.md).**
   Keep the 48 prescribed zeros of any six of Cabello's nine inputs.
   Alice's five measurements and the six retained conditional
   measurements must be active rank-one triples. Alice's bases and
   the state are variables, and the other two Bob inputs may use
   arbitrary finite POVMs. There is always a classical response.
   This covers **84 of 84** choices, up from three in Round 43.
   The proof handles 61,236 split assignments and 255 cases of the
   remaining incidence geometry. Its final test allows any number
   of vectors on either extra input.
3. **[Necessary multiple incidences](bounds/PROOF.md).**
   For every projective Alice profile at 5×8 and 6×7, at least one
   conditional Bob ray must annihilate two distinct Alice directions.
   For arbitrary Alice POVMs, choose a spanning triple at each input.
   When the chosen triples have no repeated ray between inputs, at
   least two such Bob slots are necessary for 5×8 and 6×7, and one
   for 4×11. The slots may belong to one setting. The proof also
   handles four of nine projective repetition profiles for 4×11.
4. **[Complex phase and loss obstructions](PHASES.md).**
   Exact replay ruled out **1,532 distinct labelled support tables**
   generated here. There are 1,502 phase exclusions and 70
   dimension-independent positive-loss certificates with 40 tables
   in common. The count distinguishes labels and is not an isomorphism
   census. A phase exclusion applies to the indicated rank-one support.
   A loss certificate applies even if arbitrary additional probabilities
   vanish and the answer effects are of arbitrary ranks.

### A consequence for 5×9 with Alice allowed to vary

Suppose a nonclassical support satisfies the [Round 43 six-input
hypotheses](../round43/controls/RIGIDITY.md) on two complete groups
of three Bob settings, with three more arbitrary inputs. The proof
there through the identification of Alice and $G$ is independent of
the number of free Bob inputs. A marginal of smaller rank admits a
classical response. At full rank those 48 zeros and 12 positives force
Alice's signed Fourier geometry. The new equality theorem then identifies
the state and **all nine** Bob measurements. For active triples on
the retained part, the [split proof](../round43/SPLITS.md) removes
the 12 positive assumptions. This consequence concerns those two
complete groups. The six-of-nine **exclusion at eight** above has the
wider range of anchor choices.

## What changed in the solver

[Round 43](../round43/README.md) guessed supports and blocked forced
rank-four minors afterwards. None of the unrestricted proposals passed
its discrete checks in the first 500 steps at any target shape.
[incidence.py](incidence.py) now builds a graph on distinct directions
inside the SAT problem. The state is never sampled. See the
[common-marginal reduction](../round43/COARSE.md) and
[profile bound](../round43/README.md#model-and-scope) for why three
through nine active rank-one slots per setting suffice when seeking
any game. Grouped feasibility with prescribed higher-rank labels
remains available via [coarse.py](../round43/coarse.py).

The following constraints apply before a proposal can be returned.

* **Repeated directions.** An active slot is either the first copy
  of a direction or names a previous first copy. An alias must copy
  that representative's entire row or column of support bits. It
  cannot occur twice within a reduced setting. Two equal support
  rows need not be the same ray. The fixed-mask interface permits
  proportional slots inside a prescribed setting of size greater
  than three.
* **Lines.** A zero between representatives is an incidence. Two
  distinct representatives on one side can have at most one common
  neighbouring representative on the other. Otherwise the two
  independent rays would have two independent common perpendiculars
  in dimension three. Each representative therefore has either
  no neighbour, one neighbour, or a direction fixed by any two of
  its neighbours in a realization. A sequential Boolean counter per
  pair enforces this for all columns simultaneously. This excludes
  every forced triangular 4×4 minor from Round 43. Two independent
  rows and two independent columns on opposite sides of its zero
  block would form a forbidden rectangle.
* **Spanning and local dimension.** Every active slot pairs positively
  somewhere in every opposite input. Reduced slots are independent as
  Hermitian effects, so at most four members of one setting can be
  annihilated by a nonzero opposite vector. These tests ignore padding.
* **Common Gram sums.** For a row pair, some opposite setting with no
  common positive answer precludes a setting with just one. Encode
  either at least one everywhere or no singleton anywhere. The same
  test applies to columns.
* **Free-shape simplifications.** Order the slot counts and sort the
  active rows and columns within each setting. A lexicographically
  minimal table under these permutations satisfies both sorts.
  We can also assume every slot has at least one zero. If it has
  none, delete its input because this slot could extend any classical
  response to the smaller instance. Repeat until all slots have
  an incidence, then duplicate surviving inputs to reach the requested
  counts. An empty side cannot be classically impossible. These
  simplifications are disabled for prescribed masks.

Any actual strategy supplies an assignment by taking its true
proportionality classes. The encoded graph conditions are necessary.
They do not imply a complex projective realization. For example,
they do not impose all projective incidence identities.

After each proposal the solver independently checks the local, rank
and Gram conditions, then derives word clauses against classical
responses as in Round 43. [collect.py](collect.py) records survivors
and blocks just those exact supports for sampling. [hunt.py](hunt.py)
learns partial clauses from integer phase contradictions, recognizes
known exclusions, and optionally tries positive-loss certificates
before asking the real solver. A real-solver timeout preserves the
candidate and stops that run. No unchecked real-solver decision is
used in the reported exclusion count.

## Benchmarks

There were two experiments with three shapes and three slot caps.
A cap of three or four is a restricted search. A cap of nine allows
the entire reduced profile range. All runs used 500 proposals and a
soft 60-second limit, stopping earlier at a requested sample size or
an unresolved realization. Times include SAT construction and can
overrun while an individual check completes.

**Collect eight classically impossible patterns per profile range.**
The table shows SAT proposals needed to reach eight survivors.
At cap nine it shows proposals before timeout, all still classically
solvable. The three- and four-slot results are new restricted-profile
benchmarks. They are not a direct speed comparison with Round 43's
unrestricted runs.

| Inputs | Cap 3 | Cap 4 | Cap 9 |
|---|---:|---:|---:|
| 4×11 | [16](runs/4x11-c3.json) | [21](runs/4x11-c4.json) | [5](runs/4x11-c9.json) |
| 5×8 | [19](runs/5x8-c3.json) | [37](runs/5x8-c4.json) | [7](runs/5x8-c9.json) |
| 6×7 | [26](runs/6x7-c3.json) | [42](runs/6x7-c4.json) | [14](runs/6x7-c9.json) |

All 48 initial survivors pass the full discrete checks. All 48 have
integer phase contradictions. The [joint Gram](certificates.json.gz)
and [conditional](conditional.json.gz) archives also exclude 9 and 31
respectively using just the forbidden pairs. The eight 5×8 cap-four
tables have only the refined phase exclusion. Their grouped realizability
is undecided by these certificates.

**Learn from contradictions.** The table uses the run with loss cuts
enabled for the two cases where phase cuts alone met a Z3 timeout.
Those two timeouts were subsequently resolved by exact conditional
certificates. Each number in the last column is a checked exclusion.

| Inputs | Cap | Proposals | Phase | Conditional loss |
|---|---:|---:|---:|---:|
| 4×11 | 3 | 500 | 482 | 0 |
| 4×11 | 4 | 92 | 48 | 28 |
| 5×8 | 3 | 500 | 436 | 2 |
| 5×8 | 4 | 182 | 98 | 0 |
| 6×7 | 3 | 500 | 361 | 0 |
| 6×7 | 4 | 145 | 35 | 0 |

The 1,490 distinct feedback exclusions overlap the initial sample in
six tables. The [logs](runs) contain every checked survivor, including
the duplicated prefixes of the two reruns. The JSON files use flattened
setting order, `0` for zero probability and `1` for strict positivity.
The gzip files contain the mask, representative maps and proofs for
each survivor. Two further cap-nine trials disabled within-setting
sorting or preferred positive SAT entries. Neither produced a survivor
in one minute per shape.

**Current bottleneck.** Rank and Gram conflicts at proposal time dropped
to zero. The unrestricted SAT model now spends most of its budget
finding tables satisfying the word clauses. The next experiment should
separate profile selection from the incidence search. Start with mixed
three- and four-slot profiles, extend individual inputs to five, and
reuse only clauses whose premises are preserved by the new slots.
A timeout gives no exclusion of a profile, shape or spectrum.

## Reproduction

Run `./verify_all.sh` from this directory with Python 3.9 or later.
The replay uses the standard library, the checked-in archives and
Round 43 controls. It checks the finite parts of the proofs,
certificates and exact witness construction. The analytic reductions
are set out in the linked proof files. Neither the search logs nor
their SHA-256 hashes certify exhaustiveness of the SAT search.

The following commands reproduce the optional discovery environment
and typical searches.

```sh
python3 -m venv /tmp/pc1816-r44env
source /tmp/pc1816-r44env/bin/activate
python -m pip install -r requirements.txt
python -B -m unittest test_incidence
python -B fixed/generate.py --witness /tmp/r44-directions.json
python -B collect.py --shape 5 8 --cap 4 --save /tmp/r44-sample.json
python -B hunt.py --shape 5 8 --cap 3 --duals --save /tmp/r44-hunt.json.gz
python -B hunt.py --shape 5 8 --save /tmp/r44-free.json.gz
```

For a fixed refined profile use `--mask FILE` with the
[Round 43 input format](../round43/README.md#running-the-solver).
Unspecified cells use `?`. To repeat the collection use caps 3, 4 and
9 at each shape, plus `--no-lex` at nine. The `hunt-` files used
`hunt.py` with the indicated cap and `--prefer-positive` at nine only.
The `duals-` files add `--duals`. SAT order, times and floating-point
discovery can vary. To repropose loss certificates for the initial
sample, run

```sh
python -B dual.py /tmp/r44-first.gz runs/*-c[34].json
python -B conditional.py /tmp/r44-first.gz /tmp/r44-second.gz runs/*-c[34].json
```

The independently replayable files are the archived integer records.
The optional dependencies are pinned in [requirements.txt](requirements.txt).
