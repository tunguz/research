# Round 62 · Four four-outcome measurements on each side

**The complex case with arbitrary weights remains open.** The main exclusions hold for every shared two-qutrit state. One rules out an entire class of real measurements, even beyond 4×4. Another covers complex measurements in a continuous interval around equal effect weights. No smaller game was found. The unrestricted minimum remains between **16 and 45** question pairs.

## What must a counterexample do?

A deterministic response chooses one answer per input on both sides so that all the resulting joint probabilities are positive. Such a response would win any game won perfectly by the quantum strategy. A **word** makes just one player's choices. It is **blocked** at an opposite input if every answer there has probability zero with at least one choice in the word. An unblocked word extends to a deterministic response by choosing the other player's answers independently. Consequently a counterexample must block every word, in both directions.

The [state reduction](geometry/MOMENT.md) forces the shared state itself to be pure with full Schmidt rank. [Round 61](../round61/slots/FILTER.md) forces every original nonzero effect at 4×4 to have rank one. Remove zero effects and merge parallel effects within each input. The four-outcome counts below concern four distinct remaining directions per input, giving 16 answers on each side and 256 words per player. If a nominal four-answer input reduces to fewer directions, the general four-input results still apply, but the counts for 16 answers need not.

For each input the positive effects $t_i a_i a_i^*$ sum to $I$, with unit vectors $a_i$. The weight $t_i$ is the trace of the effect. It need not equal the answer's probability. The four weights sum to three. With Alice conjugated in Schmidt coordinates, the [joint amplitudes](../round61/joint/PROOF.md) are
$$
 K_{ij}=\sqrt{t_i s_j}\,a_i^*G^{1/2} b_j .
$$
The same trace-one marginal $G$ occurs at all sixteen input pairs. A **hit** is a zero of this table. A **block** consists of the sixteen entries for one input pair. A **forced reply** occurs when an answer has just one compatible answer at an opposite input.

## Exclusions

* **Real measurements on either side.** If all effects of a four-input player are real in one common orthonormal basis, a deterministic response exists. The other player may use any finite number of inputs and arbitrary finite complex POVMs. In fact the normalized rank-one projectors of the four-input player must span at least seven real dimensions in any counterexample. Their root mean square Frobenius distance from every six-dimensional real subspace containing $I$ must exceed $1/15$, using uniform inputs and Born answer probabilities. A different real basis for each measurement does not suffice to invoke this exclusion. [Moment proof and certificates](geometry/MOMENT.md)
* **Real measurements in pairs.** For four directions per input it is enough that each pair of measurements on one side can be made real together, even with different bases for different pairs. A counterexample requires a product of three projectors from just two inputs with nonreal trace on **each** side. If all weights on that side are below one, at least three of its six input pairs must exhibit this. [Proof and pair counts](geometry/PAIRS.md)
* **Nearly equal weights on both sides.** For four directions per input, if all 32 effect traces lie in $[0.742,0.758]$, there is a deterministic response. This includes weights exactly $3/4$ and allows complex directions. The [weight proof](coupled/BALANCED.md) uses the shared purity bound to constrain which zeros can coexist in one block. The [word enumeration](coupled/PROOF.md) shows that these blocks cannot cover all 256 words, even though the sum of four separate coverage bounds can exceed 256.
* **Too few orthogonal pairs.** At least two distinct unordered pairs of answers on the same side must have disjoint sets of compatible replies at some opposite input. The two pairs can be on different sides or on the same side. There must be at least three occurrences in total when counting each witnessing input separately. Such a pair gives exactly orthogonal conditional rays after applying $G^{1/2}$ and normalizing. This excludes every strategy with fewer than two such orthogonal pairs across the two players. [Two-sided proof](coupled/PROOF.md)

## Additional checks on the remaining case

| Necessary condition | Why it matters |
|---|---|
| [At least 45 zero entries out of 256, or at least 57 if there are no forced replies](count/PROOF.md) | Both word covers must use the same sixteen blocks. The final step at 56 zeros tests the completions of pairs of choices. |
| [Some block has at least five zeros, a triple hit in a row or column, or two double hits in distinct rows or distinct columns](coupled/PROOF.md#the-second-exclusion-by-actual-word-sets) | Having enough zeros in total does not ensure they occur in useful positions. |
| [Any four answers against two opposing inputs give at most 13 zeros out of 32](gram/PROOF.md) | Blocks with seven or more zeros cannot share a row input or a column input. |
| [At most seven answers each hit three or more slots across two opposing inputs](gram/PROOF.md#seven-or-eight-answers-with-at-least-three-hits) | Equality forces a common real basis for those two measurements and exactly one of them has a unit-trace effect and receives a forced reply. The [sum over the six pairs](geometry/PAIRS.md) is at most 39. |
| [On each side some measurement has all four traces above $9/4003$](gram/PROOF.md#a-lower-bound-on-the-fourth-effect) | There is a quantitative restriction on approaching three outcomes. A [phase test](geometry/PROOF.md) also applies when each measurement has a unit or near-unit effect. |
| [The fifth singular value of the normalized joint table exceeds $1/36$](geometry/MOMENT.md#the-two-sided-test) | This applies to arbitrary answer counts at 4×4. Divide each joint probability by the square root of the product of its two marginals, omitting zero effects. |

## What remains

The proof still allows complex measurements with unequal traces and sufficiently many zeros. The lower bounds on the number of zeros do not imply that a support meeting them exists. Nor does a combinatorial cover by itself supply a rank-three amplitude matrix with positive weights and common marginal.

A next test is to take a block violating the sparse conditions and propagate its forced Gram entries into the other three blocks in the same row and column. For instance, a pair with no compatible reply in common at one input can never have exactly one at another. Where there are exactly two, the corresponding complex amplitude products must cancel with equal moduli. The present cover count does not yet enforce all of these equalities simultaneously.

## Reproduction

From the project directory run

```sh
sh round62/verify_all.sh
(cd round62 && shasum -a 256 -c SHA256SUMS)
```

Use Python 3.10 or newer with assertions enabled and a C++17 compiler. The [combined replay](verify_all.sh) includes the earlier purity, slot, selection and triple checks. The new checks use integer enumeration, rational bounds and archived polynomial certificates. They do not call a numerical optimizer. The linked proofs supply the analytic reductions. The checksum list covers the Round 62 files only.
