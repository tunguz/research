# Negative controls and exact predicate cuts

Run `python3 -B round43/bench/verify.py` from the project directory. The replay uses only Python's standard library and existing files from Rounds 16 and 17. It regenerates the three finite-field incidence matrices, checks the archived core and the four JSON masks, exhausts all 243 Alice words in each case and checks integer certificates. It also tests a split-outcome predicate and an incomplete split.

Each file has five Alice and six Bob inputs, all ternary. Rows are in Alice setting and outcome order, columns in Bob setting and outcome order. A `0` denotes a forbidden pair. In exact support mode a `1` demands a positive probability. The certified lower bounds below apply even when every `1` is replaced by `?` and further zeros are allowed.

| File | Zeros | Origin | Certified sum of forbidden probabilities |
|---|---:|---|---:|
| [f25.json](f25.json) | 66 | [Round 16 finite plane](../../round16/lift/PROOF.md), displayed basis order | ≥ 3,225/65,536 |
| [core.json](core.json) | 46 | [Round 17](../../round17/cores/PROOF.md), optional-bit mask 115206298083 | ≥ 3,225/65,536 |
| [f9_unit.json](f9_unit.json) | 45 | [Round 16 norm-one twist](../../round16/finite9/twist/README.md) | ≥ 52,199,523/10⁹ |
| [f9_null.json](f9_null.json) | 41 | [Round 16 norm-zero twist](../../round16/finite9/twist/README.md) | ≥ 87,955,751/10⁹ |

The field examples encode algebraic nonvanishing by `1`. The norm-zero example in particular has no probabilistic normalization in its field. The core keeps 46 of the 66 forbidden pairs and marks the other 20 as allowed. Every single deletion from this core permits a classical strategy. The displayed bound for the full template uses the included core and can be weaker than a direct bound.

## Using the cut

From the Round 43 directory, `from bench.verify import veto` exposes `veto(mask)`. A match returns the certificate name and a positive `Fraction`. A miss returns `None` and leaves the predicate undecided. The check uses only forced zeros. It considers the first five Alice and six Bob settings in order when these inputs are ternary. It can recognize either twist or a literal subset match of any of the 5,939 archived core representatives. It does not automatically try all relabellings. Each match reconstructs and verifies its dual on demand using the [Round 16 moment inequality](../../round16/bell/PROOF.md) or [Round 17 conditional inequality](../../round17/conditional/PROOF.md). These arguments apply in arbitrary complex dimension for every state and finite POVMs.

Explicit relabellings and arbitrary local outcome coarse-grainings are supported by `veto(mask, alice, bob)`. Each argument lists one pair `(source_input, target_labels)` per respective benchmark input in benchmark order. The source inputs must be distinct within each party. Labels are zero-based, with one value in `{0,1,2}` per source outcome. For instance `(2, [0, 0, 1, 2])` uses source input 2 and merges its first two answers. A coarse pair is forbidden only when all fine pairs in its preimage are forced zero. Empty preimages correspond to zero effects.

To see why a match is decisive, sum the effects giving each coarse output and use these POVMs on the chosen inputs. Each forbidden target probability becomes the sum of its preimage probabilities. Distinct target entries have disjoint preimages by injectivity of the input maps and the deterministic output maps. Thus the archived lower bound transfers to the sum over the source forbidden pairs, including when additional inputs or zeros are present. Dividing this sum by the number of source input pairs gives a uniform-input loss floor.

These fixtures exercise known exclusions. This replay does not count them again as new mathematical results.
