# Round 64 · Amplitude ratios across overlapping blocks

**The four-outcome 4×4 problem remains open.** The new tests give exact contradictions on partial supports, tighter bounds when no answer forces a reply, and five remaining profiles when every measurement has a unit effect. No smaller game was found. The unrestricted minimum remains between **16 and 45** question pairs.

## What is being ruled out?

A counterexample would be a two-qutrit strategy with no deterministic response in its positive joint support. By the [previous reductions](../round63/README.md), at 4×4 the state would be pure with full Schmidt rank and the original nonzero effects would have rank one. Here each input retains four distinct directions after removing zero effects and merging parallel ones. The weights are the positive physical effect traces. They may vary, with sum three per input.

A block contains the sixteen joint probabilities for one input pair. A **hit** is a zero probability. A row with two hits leaves two compatible answers. A **forced reply** means a row or column has three hits, leaving a single compatible answer.

## How a phase contradiction travels

For weighted physical rays in the [common amplitude matrix](../round63/joint/PROOF.md), the four columns of a measurement have a one-dimensional kernel. After fixing answer phases its coordinates are nonnegative. If a row has two hits, the two surviving amplitudes have opposite phases, and the ratio of their magnitudes is fixed by the same kernel at all four opposing inputs. Inner products of two rows must also agree when computed on each of the four column groups. Apply both rules in reverse for columns.

The [worked example](ratios/PROOF.md#a-contradiction-around-four-blocks) combines seven of these ratios and four inner-product equations. Every phase variable cancels. The right side is nine half-turns, which cannot be zero modulo a full turn. This contradiction allows arbitrary positive weights, arbitrary shared states in the reduction, and unspecified probabilities outside the displayed pattern. Removing the kernel equations leaves the other implemented phase tests inconclusive on this example.

The [propagator](ratios/propagate.py) also follows ratios from three dependent answers into other blocks. It tracks signs and moduli by integer elimination, without floating-point phase comparisons. The [controls](ratios/verify.py) include a realizable complex table with 14 kernel ratios.

## Exact restrictions without forced replies

The following results apply in particular whenever all physical effect traces are strictly below one. A forced reply can only point to a unit-trace effect.

| Necessary condition | Details |
|---|---|
| At least **12 of 16 blocks** contain a nonreal ratio of amplitudes | In any simultaneous choice of answer phases, blocks whose nonzero entries share one phase modulo sign cannot share an input. All traces below one allow independent rephasing of each block as well. [Proof](strips/PROOF.md) |
| At most **12 hits out of 32** for one input against two | At 13 hits the common Gram equations would make those three inputs real in a common basis with the marginal. All 72 profiles for such a real family fail. [Real-input argument](strips/PROOF.md) |
| At most **21 hits out of 64** for any two inputs against two | Of 6,899 candidate squares with 22 or more hits, 5,055 fail phase and ratio tests, 1,832 force a forbidden common real basis, and the last 12 cannot extend to a full cover. [Enumeration and proof](overlap/PROOF.md) |
| At least three blocks contain both a double hit and a nonreal amplitude ratio | At least seven blocks have double hits by [Round 63](../round63/moment/PROOF.md). At most four blocks can have a single phase modulo sign. |

**What the double-hit rule added.** Among the 6,899 dense squares, adding double-hit ratios to two-term Gram equations raises the exclusion count from 1,848 to 1,869. Once the checker also uses relations among three answers sharing a hit and cancellations in longer sums, it excludes [the same 5,055 squares](overlap/PROOF.md#how-much-did-the-double-hit-rule-contribute) with or without the kernel equations. Their clearest independent benefit is on partially specified supports such as the worked example.

A further [coordinate exclusion](geometry/PROOF.md) concerns measurements obtained from real frames by applying an independent diagonal unitary at each input, all in one Schmidt basis. A deterministic response exists if each of the eight three-by-four frames has at most one vanishing entry. Repeated Schmidt coefficients are allowed.

## When every measurement has a unit effect

A unit effect supplies an axis. The other three directions lie in its perpendicular plane. Count only forced replies from these plane directions to opposite axes. The [unit-effect search](unit/PROOF.md) refuted **509 of the 514 profiles** left by Round 63, up to relabeling. Each of the five remaining profiles requires at least two disjoint input pairs with a plane-to-axis arrow in each direction. All but at most one of the plane arrows must be paired this way. The two arrows in a paired block use four different answers.

These five are profiles of the locations of arrows. Each represents many possible supports and continuously varying measurements. Exploratory searches reached limits on all five. None has a certified realization. Strategies mixing inputs with and without a unit effect remain open as well.

## Replay

Run the following from the project directory with Python 3, assertions enabled, and a C++17 compiler. The first command replays the prerequisites and every new exact exclusion. It takes several minutes. Use `--new-only` to skip the Round 63 replay if already checked.

```sh
sh round64/verify_all.sh
(cd round64 && shasum -a 256 -c SHA256SUMS)
python3 -B round64/ratios/propagate.py round64/ratios/loop.json
```

For a different partial support use the [same JSON format](ratios/loop.json) with `rows` in consecutive groups of four, and the same grouping on the columns. Use `0` for a required zero, `1` for a required positive probability and `?` for unspecified cells. The checker assumes distinct same-party directions as required in a counterexample. An `undecided` answer gives no existence claim.

The first target for another round is the smallest unresolved [paired profile](unit/PROOF.md), 01/01. Its two paired blocks have rank-one three-by-three plane submatrices. Their two surviving rows and columns have fixed amplitude ratios. A useful test is to impose the resulting vanishing minors and shared moduli on the two intervening blocks together.
