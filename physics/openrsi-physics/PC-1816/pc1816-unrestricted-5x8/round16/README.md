# Round 16 — finite-field candidates and complex shared-ray exclusions

A search over the 25-element field produced a **$5\times6$ projective zero pattern**. Its five Alice bases form a cyclic orbit, all 243 Alice words are covered, and six is the exact minimum number of Bob bases for that orbit. Over the complex numbers, the same forbidden events have a strictly positive total probability in every quantum strategy. The unrestricted complex record remains **$5\times9=45$**. [Finite witness](symmetry25/covers.json) · [Quantum loss certificates](bell/PROOF.md)

The shared-ray track produced **two exclusions for arbitrary shared states** and **three new exclusions at maximal entanglement**. The latter reduce the outstanding shared-ray incidence types from 51 to **48**. [Shared-ray proof and census IDs](planes/PROOF.md)

## Finite searches

In these models a ray has nonzero Hermitian norm, a projective setting is an unordered orthogonal basis, and the zero amplitudes determine the game. Each Alice word chooses one outcome per setting. A Bob basis covers the word if every one of its outcomes has zero amplitude with at least one chosen Alice outcome.

| Search | Exact result |
|---|---|
| $\mathbb F_9$, identity pairing, all bases on both sides | Every set of up to eight Alice bases has a word surviving all 63 Bob bases. At nine, 21,546 Alice sets admit a cover. One exhibited Alice nine needs exactly 48 Bob bases. |
| $\mathbb F_{25}$, Cabello control and replacements | Cabello needs exactly nine of the 1,750 available Bob bases. Eight fail for all 8,725 single and 15,216,400 double replacements of Alice bases. Appending any sixth basis leaves the minimum at nine. |
| $\mathbb F_{25}$, pure cyclic orbits of orders 5, 6 and 7 | Exactly one of 24 five-basis classes admits a $5\times8$ cover. It admits a $5\times6$ cover. None of the 78 six-basis classes admits $6\times7$, and none of the 34 seven-basis classes admits $7\times6$. |
| $\mathbb F_9$, two explicit invertible state twists | Both give $5\times6$ covers. One tensor has field squared norm one. The two full predicates both have strict complex quantum loss bounds. |

The $\mathbb F_9$ identity result excludes every sub-45 shape in that finite pairing, by exchanging Alice and Bob. Its identity tensor has squared norm zero in characteristic three, so the result concerns homogeneous zero incidences. It transfers to complex identity-pairing projective configurations whose rays have nondegenerate reduction there. The Cabello replacement bounds likewise apply at arbitrary Eisenstein coordinate height under good reduction at five on both sides. Neither search enumerates all complex projective configurations. [Nine-element census](finite9/README.md) · [State twists](finite9/twist/README.md) · [Cabello replacements](control25/PROOF.md) · [Cyclic census](symmetry25/PROOF.md)

## What survives lifting

For the winning cyclic Alice representative, there are exactly 9,155 inclusion-minimal Bob covers of size at most eight. They fall into 245 symmetry classes. For each class, an integer dual certificate bounds the sum of all prescribed zero-event probabilities away from zero for any complex quantum state and measurements, in any dimension. For the five minimum six-basis covers, the bound is at least **0.24486957** over the 30 input pairs. Every larger cover through size eight contains a minimal subcover. [Loss proof and exact bounds](bell/PROOF.md)

Deleting some prescribed zeros gives a different lifting question. The six-setting example has **23,705** inclusion-minimal ways to keep the classical obstruction. An orthogonality argument with a positivity identity rules out **all** of them for projective qutrits at maximal entanglement. One 46-zero weakening even passes the ordinary first-level quantum moment test exactly. A stronger test, conditioning on individual outcomes, proves total forbidden probability at least **0.0566173** for that weakening in arbitrary dimension. The other weakened predicates still require separate tests for general shared states and measurements. [Projective lifting obstruction](lift/PROOF.md) · [46-zero example and conditional certificate](weak_games/PROOF.md)

## Complex shared-ray types

The arbitrary-state plane criterion is exact for an individual coplanar word. Applying it to the incidence census gives the following conclusions for all complex realizations, with finite Bob POVMs of any ranks.

| Alice incidence type | Result |
|---|---|
| $5\times8$ type 12 | No viable marginal at any state. |
| $6\times7$ type 33 | No viable marginal at any state. |
| $6\times7$ type 39 | Viability requires a diagonal marginal with weight between $2/5$ and $1/2$ on the singly repeated axis. Maximal entanglement is excluded. |
| Six types previously counted by the degree rule | The exclusion extends from maximal entanglement to every state. These six are already accounted for in the earlier counts. |

For the two all-state exclusions, one choice of word gives an upper bound on the population of the repeatedly used axis. A second word gives a contradiction throughout the range left by that bound. The argument uses the spherical zone theorem to select a direction that works for all the rotating bases. Viability for type 39 within the displayed interval remains open. [Derivation, exact checks and type counts](planes/PROOF.md)

## Replay

From the project directory run `bash round16/verify_all.sh`. The script checks file digests, rebuilds the finite geometries and censuses, verifies the finite covers, replays the exact quantum inequalities and weakening proofs, and checks the structural census against its archived input. Replay needs Python 3.9+ and a C++17 compiler with 64-bit population count and trailing-zero operations. Optional Bell-dual discovery uses CVXPY, Clarabel, NumPy and SciPy. [Replay script](verify_all.sh)
