# Round 17 — Quantum loss for the finite-field candidate and six shared-ray exclusions

The unrestricted sub-45 problem remains open. This round resolves two questions left by the finite-field and shared-ray searches. The 66 forbidden events of the cyclic finite-field 5×6 candidate cannot supply a classically impossible, quantum-perfect game, even after any deletions and in arbitrary dimension. In the complex qutrit census, **42 of 68 shared-ray types remain open at maximal entanglement**, down from 48. [Round 16 baseline](../round16/README.md)

## All weakenings of the finite-field 5×6 candidate

Deleting a forbidden event can remove an obstruction to a quantum strategy while preserving the obstruction to a classical strategy. To test all such deletions, the replay reconstructs the 66 forbidden joint outcomes from the 25-element field, enumerates every inclusion-minimal subset hitting every deterministic strategy, and groups the resulting games by input and outcome relabelling.

| Calculation | Exact result |
|---|---:|
| Minimal forbidden subsets | 23,705 |
| Classes under local relabellings | 5,939 |
| Integer positive-definiteness checks | 106,308 |
| Lower bound on the sum of forbidden probabilities | 1,311/131,072 |
| Lower bound on loss probability for uniform questions | 437/1,310,720 |

Each certificate conditions the Gram matrix of one party on an outcome of the other. The normalization and consistency equations force the displayed lower bound. Every subset of the original 66 zeros that blocks all classical strategies contains at least one certified minimal subset. The conclusion covers arbitrary shared states, arbitrary local POVMs and commuting-operator strategies. The search for other 5×6 forbidden-event patterns remains open. [Class enumeration](cores/PROOF.md) · [Loss proof and verifier](conditional/PROOF.md)

## Complex shared-ray configurations

A viable Alice marginal permits every deterministic Alice word to be excluded by some Bob measurement. To disprove viability it suffices to select one word and separate the marginal from every positive decomposition that would exclude that word. The results below allow arbitrary complex rotations of the Alice projective bases and any finite collection of Bob POVMs.

| Shape and Alice type | Marginal covered | Archived projective skeletons |
|---|---|---:|
| 6×7 type 39 | Every shared state | 141,107 |
| 5×8 type 11 and 6×7 types 30, 32, 41 | Closed Frobenius ball of radius 1/47 about $I/3$ | 3,630,655 |
| 6×7 types 27, 31 | $I/3$ and a uniform neighbourhood of positive radius established by compactness | 1,912,961 |

For type 39, Round 16 constrained the singly repeated axis to have marginal weight between 2/5 and 1/2. Controlling the two pairs of rotating bases gives mutually inconsistent necessary inequalities throughout that entire interval. This upgrades a previously counted type to an all-state theorem. [Type 39 proof](type39/PROOF.md)

For four new types, an orientation of the rays in a shared plane covers all but one additional basis. The exact trace margin gives the radius 1/47 uniformly over the configurations. For the two other types, two additional bases can remain uncovered. Interpolating two real constraints on a complex vector supplies the missing outcomes. The proof includes the boundary where a direct average gives zero margin. The compactness argument for these two types gives no numerical radius. [Four-type proof](forced_planes/PROOF.md) · [Two-type proof](two_children/PROOF.md)

Together the six new exclusions at maximal entanglement account for **5,543,616** archived projective skeletons. Ten types remain at 5×8 (IDs 1–8, 13, 19), and 32 at 6×7 (IDs 1–22, 24, 28, 29, 34–37, 47–49). None of these 42 has a listed ray whose known orthogonal neighbours meet every Alice basis. Further geometric relations could still force a coplanar word. The remaining obstacle for the six types excluded near $I/3$ is a marginal farther from $I/3$. [Census screen](forced_planes/verify.py)

## Replay

From the project directory run `bash round17/verify_all.sh`. This checks file hashes, reconstructs the census and all 5,939 classes, checks the integer loss certificates and replays the geometric proofs' incidence and algebraic checks. The universal geometric arguments are in the linked proofs. Replay requires Python 3.9+ and a C++17 compiler with 64-bit population count and trailing-zero intrinsics. The optional floating-point discovery step can be omitted. [Replay script](verify_all.sh)
