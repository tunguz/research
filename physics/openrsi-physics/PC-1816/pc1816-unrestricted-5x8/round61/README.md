# Round 61 · Unrestricted 4×4 with one shared state

**The unrestricted minimum remains between 16 and 45.** This round rules out all 4×4 counterexamples containing a nonzero effect of rank two or three. It also excludes whole classes of rank-one supports. It leaves open, among others, four four-outcome measurements on each side. No smaller game was found.

## What the constraints force

A *counterexample* here means a two-qutrit strategy whose joint support contains no deterministic classical response. A response picks one answer at each input of each player, with positive joint probability on every input pair. A *hit* is a pair with probability zero. All statements start with arbitrary finite POVMs and any shared state. For list counts, omit zero effects and merge parallel rank-one effects within an input.

* **Every original nonzero effect has rank one.** Every answer must hit at least two distinct opposite answers. If an original effect had rank at least two, a generic direction in its range could be split off, and that direction could hit at most one opposite ray. The proof uses positive weights and the absence of repetitions on both sides. [Filtered triples and rank](slots/FILTER.md)
* **Forced replies form disjoint pairs.** Write $a\to b$ when $b$ is the only compatible reply at its input. Each target has weight one. If $a\to b\to c$, then $c=a$ and the shared axis is a marginal eigenvector. This follows by applying the same Schmidt map twice and using a quantitative version of the Round 60 plane argument. [Matching proof](slots/PROOF.md)
* **At least six words per side require all four positions.** For a word choosing one answer at each input, a blocker is an opposite measurement with every answer hit. A word is hard if it is blocked but dropping any position leaves a reply at every opposite input. Under independent draws from the four actual marginals, hard words have probability greater than **8.6%**. Their sum of products of physical effect traces exceeds **5**. In fact six hard words must fit inside a selection of three answers per input, testing hardness on the full lists. If the other player has only one input with four or more directions, these words must vary on at least three inputs. [Probability proof](selection/PROOF.md) · [Eliminating the unknown weights](joint/PROOF.md)
* **The hits of simultaneous replies carry weight.** Fix an answer and choose one compatible reply at each opposite input where it has a hit. Among the remaining three inputs of the first player, answers hitting at least one of these replies have combined effect trace strictly greater than $17/10$. This condition holds for every such selection, with the same physical weights. [Weight inequalities](slots/FILTER.md#arbitrary-answer-and-simultaneous-choices-across-bob-inputs)

## Two classes excluded by finite counts

| Input sizes after merging | Necessary in any counterexample |
|---|---|
| Each player has three ternary inputs | At least **two directed forced replies into ternary inputs** in total. A reciprocal pair counts twice. The fourth measurements have arbitrary finite sizes. |
| Alice has at least four directions per input, Bob at least five | At least **two different Bob inputs** must receive a forced reply. Each must have one unit-weight direction and all its other directions in the perpendicular plane. The same holds with the players exchanged. |
| One ternary input and the other seven inputs have at least five directions | At least one of those seven must receive a forced reply. |

The [ternary search](ternary/PROOF.md) combines the four-cycle restriction of [Round 52](../round52/count/PROOF.md), the four-position obstruction of [Round 53](../round53/triple/STATES.md), and the [Round 60 state bound](../round60/stronger/PROOF.md) with the new [three-zero theorem](axes/PROOF.md). It checks 145,360,511 labeled cores after symmetry reductions, with residual duplicates. Of these, 375,160 require the final simultaneous extension check. None survives under the stated restriction on forced replies. Three disjoint ternary pairs with a permutation of three zeros apiece are impossible.

The [unequal-size count](count/PROOF.md) proves a stronger deletion test for the second row. After removing every Alice source of a forced reply into Bob, one cannot select three remaining answers at one input and four spanning answers at each other input. It also gives direct exclusions for selected lists of sizes 4444 against 5555 and 3555 against 5555 when the lists span and no answer hits four opposing slots at an input.

## How much this resolves

[One complex amplitude table](joint/PROOF.md) encodes both players, positive weights, and the common state exactly. Its two families of Gram identities must hold simultaneously. This round derives necessary tests and proves the exclusions above. It does **not** decide feasibility of that matrix for every surviving Boolean support. Rank-one POVMs can still be nonprojective. The old all-projective exclusion therefore does not complete this case.

The [positive no-signalling control](joint/example.txt) blocks all 108 words in either direction, has the matching property and passes the qualitative hard-word test. Only two words per side are hard, so the new weighted bound rejects the entire zero pattern. Separately, the [prescribed-answer example](selection/pin_example.py) shows why requiring a hard completion through every answer would be unjustified by the purity cap alone.

Exploratory Boolean searches at 3334 against 3334 and 4444 against 4444 reached their conflict budgets without deciding those cases. These runs contribute no exclusion. The important unresolved step is to use the simultaneous Gram identities on the remaining short lists, especially 4444 against 4444, or produce an exact feasible amplitude table. Counting the cores above gives no percentage of the unrestricted problem solved.

## Reproduction

From this folder, with Python 3.9 or newer, assertions enabled, and a C++17 compiler, run

```sh
shasum -a 256 -c SHA256SUMS
sh verify_all.sh
```

The [replay](verify_all.sh) includes the earlier five-slot count, the all-state triple comparison, and the stronger purity bound with its phase and C2 prerequisites. The new integer certificates, interval checks, and finite enumerations need no external solver. Set `WORKERS` to adjust parallelism in the new counts. The proof notes explain the analytic inequalities and completeness arguments that the arithmetic checks use.
