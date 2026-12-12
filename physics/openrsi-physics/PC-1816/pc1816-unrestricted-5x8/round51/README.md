# Round 51 · Lower bounds from complete measurement searches

**The unrestricted minimum is still between 16 and 45.** The [review after Round 50](../review/progress50/README.md) explains why we changed direction. A bound on how many directions have high degree leaves the dense support patterns untouched. Here the two main exclusions allow arbitrary incidence counts within their stated measurement models.

## What changed

| Model | Conclusion | Proof |
|---|---|---|
| Both sides projective, maximally entangled qutrit pair | At least **30** input pairs. With four inputs on Alice, Bob needs at least nine. | [4×8](frames/PROJECTIVE.md) and [5×5](five/PROOF.md) |
| Same model, four Alice bases with no perpendicularity between different bases | At least ten Bob inputs | [4×9](frames/NOEDGE.md) |
| Four inputs each, one side projective with marginal $I/3$, other side arbitrary finite POVMs | Classical response always exists | [4×4](cover/PROOF.md) |
| Four inputs each, three Alice bases with marginal $I/3$ and an arbitrary fourth POVM | Same result when fourth-input rays nonorthogonal to all nine basis directions span the qutrit | [Fourth input](fourth/PROOF.md) |

To see the bound of 30, order the input counts $m\le n$. The [three-input argument](../RESULTS.md#1-facts-valid-for-every-strategy) gives $m\ge4$ in every model. For product below 30, $m=4$ gives $n\le7$ and $m=5$ gives $n\le5$. The two exclusions cover these cases by padding with repeated inputs. They also exclude product 32 at 4×8. The smallest product still open in this restricted model is 5×6. This reasoning uses the actual measurement hypotheses on both parties. In particular the steered rays of a projective measurement need not be orthogonal at a general state.

Each proof passes to a rank-one refinement. An Alice word picks one answer at each input. A Bob input blocks a word if every Bob answer has zero probability with at least one of the picked answers. If no collection of Bob inputs blocks all words, some word has a compatible Bob answer at every input, giving a deterministic classical response. A response on a sublist of any refinement lifts to the original strategy.

* At 4×8, all 62 possible Alice graph classes are searched. Through seven Bob inputs there are 117 minimal covers. The eight-input search adds 210,702 covers, reduced by permutations to 43,209 predicates. The replay checks a strictly positive quantum loss for each retained predicate by integer arithmetic. The reduction to this finite list uses the restricted model, even though the loss certificates themselves allow arbitrary strategies.
* At 5×5, there are 7,042 Alice graph classes including repetitions. No five Bob bases cover all 243 words even in the enlarged combinatorial search. As a positive control the same candidate generator admits Cabello's nine bases, each blocking 50 words, with full joint coverage.
* With arbitrary Bob POVMs at 4×4, the first proof needs only a selection of four orthonormal triples of **steered** rays on Alice. It tests possible Bob measurements with three to nine slots, checking simultaneous compatibility with Alice and earlier Bob measurements. There are 387,177 surviving prefixes of length three and no completion. The fourth-input extension has seven graph cases. It leaves exceptional alignments open. Both proofs give more general sufficient hypotheses in terms of steered sublists.

## Tests that allow arbitrary states and finite POVMs

These results give restrictions on a counterexample. None excludes a whole input shape without further assumptions.

* [Four-input rigidity](geometry/PROOF.md). Let $L,U$ be the extremes of squared overlaps of normalized steered rays from different Alice inputs. If $4U-3L\le1$ or $U\le31/90$, blocking every word forces the four mutually unbiased bases at $G=I/3$, with twelve specific Bob measurements required. At $G=I/3$ the same conclusion holds whenever $U\le1/2$.
* [Nearly parallel rays](pair/PROOF.md). Fix all but two inputs in a sufficiently small cap. A bound on the marginal in the cap direction forces a classical completion. Combined with rigidity, at $G=I/3$ a 4×11 counterexample requires $1/2<U<24/25$.
* [Hit directions](lower/PROOF.md). At 4×4, for every fixed pair of Alice answers at distinct inputs, the span of projectors of the Bob slots they hit must capture at least $16/25$ of the squared Hilbert–Schmidt norm of the marginal. With four Alice inputs and $\|G-I/3\|_{\rm op}\le 1/74$ some Alice answer must hit at least three Bob slots, even without a Bob input budget. Occurrences on different inputs count separately.
* [Selected triples](frames/PROOF.md). At 6×7 every selection of triples has a block containing at least two zeros. At 5×8 and 4×11 every selection of independent triples has at least two such blocks. At 4×4 mark blocks with two zeros in one row or column. Independent triples require at least three marks or two marks with no input in common.

## Replay and limits

From this directory run

```sh
shasum -a 256 -c SHA256SUMS
sh verify_all.sh
```

Use Python 3.9 or later with assertions enabled and a C++17 compiler with 128-bit integer and thread support. No numerical solver is required. The driver runs the arithmetic and enumeration checks. The accompanying proofs supply the analytic reductions, geometric arguments and search completeness arguments. The fourth-input search is the slowest step.

The first unrestricted case is **4×4**. Excluding it would raise the global lower bound to 20. To prove 45 optimal by padding and party exchange one still needs full exclusions at 4×11, 5×8 and 6×7. A smaller explicit game could instead lower the upper bound. No such game was found here.
