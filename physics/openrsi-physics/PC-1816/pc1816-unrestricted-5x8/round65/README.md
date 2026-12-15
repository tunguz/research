# Round 65 · Restrictions on four-input strategies

**The unrestricted minimum remains between 16 and 45.** This round excludes two classes of 4×4 strategies and strengthens the conditions for every strategy with a four-input player. The general 4×4 case is open.

We ask whether the joint positive support admits a deterministic response, meaning one answer per input on each side with all selected joint probabilities positive. The necessary conditions below concern strategies with no such response. A hit is a zero joint probability. A forced reply occurs when an answer has just one compatible answer on some opposite input. We count directions after dropping zeros and merging parallel effects within each input. At 4×4 every nonzero effect in a counterexample must already have rank one by [Round 61](../round61/slots/FILTER.md).

## What is excluded at 4×4

* [Four directions on every input, with a unit-trace effect on every input](paired/PROOF.md). The five profiles left by Round 64 all fail. More generally, on some input all four traces must be below one, and the pairs hit by single opposite answers hitting exactly twice there must contain two disjoint pairs or all three edges of a triangle.
* [At least four directions on each input of one player and at least five on each input of the other](general/PROOF.md). A forced reply requires every other opposing input to be the sole blocker of some word containing its source. This separates sources for long lists. Exact counts exclude the remaining three cases. Thus a counterexample must have a three-direction input somewhere or a four-direction input on each side.

With four directions everywhere and **no forced reply**, at least [56 witnessed collinear triples](unforced/PROOF.md) are required across the twelve same-party input pairs. Each pair accounts for at most nine. The argument leaves open whether the triples can coexist in one complex configuration.

## What holds with arbitrary finite outcome counts

Whenever one party has four inputs the [six moment certificates](purity/PROOF.md) give
$$
 3\operatorname{tr}(G^2)-1 < 0.003041,
$$
where $G$ is the trace-one marginal. The previous upper bound was $0.017625$. In any rank-one refinement the four-input player's physical projectors span at least eight real Hermitian dimensions. At 4×4 the joint probability matrix has rank at least seven. The [three-input filtering argument](purity/FILTER.md) also shows that every answer of a four-input player must hit answers at two or more different opposing inputs. These restrictions allow all shared states and arbitrary finite measurements on the other side.

## Exact checks

Run from the directory containing `round65`. Use Python with assertions enabled and a C++17 compiler. The five final profiles use PySAT to regenerate proofs. A separate C++ program reconstructs the formulas and checks every added clause by reverse unit propagation. The [installation instructions](paired/PROOF.md) use Python 3.12 with `python-sat==1.9.dev27`. Activate that environment or set `PYTHON` to its absolute interpreter path for the proof generator.

```sh
(cd round65 && shasum -a 256 -c SHA256SUMS)
sh round65/verify_all.sh
```

The default replay includes the required earlier calculations. Use `sh round65/verify_all.sh --new-only` for just the following checks and the midpoint lemma they reuse.

| Command | What it checks |
|---|---|
| `python3 -B round65/purity/verify.py` | 2,136 squares, exact residual bounds, span and singular-value comparisons |
| `python3 -B round65/purity/filter.py` | Strict projection and weight inequalities |
| `sh round65/general/verify.sh` | 675 midpoint boxes, 14 conditional profiles and three counts after deleting forced sources |
| `sh round65/unforced/verify.sh` | Local tables and impossibility of fewer than 56 witnessed triples |
| `sh round65/paired/verify.sh` | Five contradictions and two negative controls |

The five proof streams took 8,585,258 lines in the recorded run. They are regenerated during replay. The comparison certificates are included in compressed form and require no optimizer. The mathematical reductions in the linked proofs require separate review.
