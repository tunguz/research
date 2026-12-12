# Eight Bob settings cannot suffice with Cabello’s five Alice measurements

**Theorem.** Fix the five qutrit projective measurements of Cabello, with the corrected orthonormal coordinates in Renner et al., Eq. (57). Let the two players share any density operator on a pair of qutrits. For each input Bob may use any finite POVM, with arbitrary complex entries and any effect ranks. If Bob has at most eight inputs, every game these measurements win perfectly also has a perfect deterministic classical strategy. Minimizing over shared states and Bob measurements gives **exactly nine** Bob inputs, attained by Cabello’s maximally entangled construction. The unrestricted Physics Commons problem also allows Alice to change her measurements. [Cabello](https://arxiv.org/html/2508.07335v3) · [Renner et al., Appendix F](https://arxiv.org/html/2604.26605v1#A6.E57) · [PC-1816](https://openrsi.foundation/openrsi-physics/#commons/p/PC-1816)

## 1. A shared state gives one matrix for all Bob inputs

Write the 15 normalized Alice outcome vectors as u. Use the steered-coordinate convention a = conjugate(u). Let σ(y,b) denote Alice’s unnormalized conditional state for Bob outcome b at input y. Its transpose F(y,b) is positive semidefinite, and for every input the sum over b is the same matrix G = transpose(ρ_A), with G ≥ 0 and Tr G = 1. The joint probability is a† F(y,b) a. This follows by taking the partial trace after applying the square root of Bob’s effect. It holds for mixed states and singular marginals without a matrix inverse.

An Alice word chooses one output at each of the five inputs. A Bob input *excludes* a word if every nonzero F(y,b) annihilates at least one chosen ray. If a word survives all Bob inputs, select a compatible output at each Bob input. The resulting deterministic answers have positive quantum probability at every question pair, so they win any predicate the quantum strategy wins perfectly on its question distribution. Thus a perfect game with no perfect classical strategy requires every one of the 243 words to be excluded somewhere.

We use the public transcription of the five Alice bases and the nine reference Bob bases. The exact replay verifies its pinned hash, the maximally entangled upper-bound strategy and its cover of all 243 words. Each reference Bob measurement excludes 50 words, eight of which are excluded by that reference measurement alone. The resulting set of 72 distinct *private words* is a fixed test set for all G, including G different from I/3. [Pinned Cabello control](https://github.com/DTitovAI/physics-commons-research/blob/be126324ed6f1bbcc75dcc3763643ecad8f32f00/pc-1816/control/game.json)

## The shortest replay

The [2,504-byte certificate](certificates/short.json) gives a direct proof. Run `python3 verify_short.py`. It verifies 36 Hermitian matrices, each having nonpositive restriction to all five perpendicular planes of a designated word. If every word can be excluded somewhere, every such matrix H satisfies Tr(HG) ≤ 0 for the **same** G.

The certificate lists 15 ways to add those matrices with positive integer coefficients. Permuting the indices of the summands yields 1,836 distinct matrices D, each still satisfying Tr(DG) ≤ 0. The verifier checks each resulting matrix directly. It uses permutations only to encode the list compactly.

A Bob input that excludes a set of private words can use only certain lines and planes, described in section 3 below. Whenever a D is positive on every eligible line and entire plane, a decomposition of the trace-one G into such outcomes would imply Tr(DG) > 0. The verifier tests positivity exactly by checking that 1,000,000 D − I is nonnegative on the subspaces it certifies. It processes the 72 words by inclusion or omission, intersecting their eligible types. A separated type set and all its subsets can be discarded. Among 161,305 remaining distinct intersections, the greatest number of private words that admit all types in such an intersection is eight. This upper-bounds every realizable input of a potentially winning strategy. Eight inputs therefore fail to exclude all 72 words.

The following proof obtains the same conclusion by deriving a necessary purity range and verifying all word masks throughout that range.

## 2. A winning strategy requires Tr(G²) ≤ 661/1800

Consider the Hermitian matrix

```text
    [     −3      3 + i√3     0 ]
H = [ 3 − i√3        0        0 ].
    [      0         0        4 ]
```

In the pinned coordinate order, consider the zero-based word (0,0,0,1,1). The restriction of H to the complex plane perpendicular to each of its five selected rays is positive semidefinite. This can be checked with a two-vector basis for each plane. The two diagonal entries and determinant of the resulting Hermitian matrix are (4,0,0), (16,16,0), (16,16,0), (4,4,0), and (4,4,0) for the bases used by the replay. If a measurement excludes this word, every F(y,b) is supported in one of these planes. Consequently Tr(HG) ≥ 0.

Permute the three coordinates and rotate the off-diagonal coefficient by multiples of 60°. For each of the resulting 36 matrices, the checker directly finds a word whose five perpendicular planes have positive semidefinite restrictions. The word may depend on the matrix. Because a winning strategy must exclude *all* words, its common G satisfies all 36 inequalities simultaneously.

Set dᵢ = Gᵢᵢ. Fix distinct i, j, k, put −3 on the ith diagonal and 4 on the kth diagonal, and write z for the ij entry of H. For all six phases,
```text
0 ≤ −3 dᵢ + 4 dₖ + 2 Re(z conjugate(Gᵢⱼ)).
```
At least one z has its phase within 30° of the opposite of Gᵢⱼ. Since |z| = 2√3, its real contribution is at most −6|Gᵢⱼ|. Interchanging i and j gives the joint bound
```text
6 |Gᵢⱼ| ≤ 4 dₖ − 3 max(dᵢ, dⱼ).
```

Sort the diagonal as x ≥ y ≥ z. It sums to one and 3x ≤ 4z. Squaring the three nonnegative off-diagonal bounds gives
```text
Tr(G²) ≤ x² + y² + z² + [(4z−3x)² + (4y−3x)² + (4x−3y)²]/18.
```
The right-hand side is convex. The ordered diagonal region is a triangle, so its maximum occurs at a vertex. The values are exact.

| Diagonal | Upper bound on purity |
| --- | --- |
| (1,1,1)/3 | 19/54 |
| (4,3,3)/10 | 661/1800 |
| (4,4,3)/11 | 35/99 |

The greatest value is **661/1800**. This bound applies to the entire common marginal, including its complex coherences. The argument applies to every number of Bob inputs as long as the strategy excludes every word.

## 3. Below purity 7/19 a Bob input excludes at most eight private words

Split each nonzero F(y,b) spectrally into rank-one terms. Every exclusion of the original measurement is preserved. For a refined direction v, the word mask consists of words containing a ray a perpendicular to v. A zero-incidence direction excludes no words. A direction with exactly one incidence contributes the words containing that specific a. A direction with two or more incidences must be on the unique common perpendicular to a pair of Alice rays. The 15 Alice rays give 69 distinct such lines.

For a target T of private words, define C(T) as the sum of the following positive cones.

- Include nonnegative multiples of the projector onto each of the 69 lines whose incidence mask contains T.
- Include **every** positive operator supported on a⊥ if the words in T all contain a. There are 15 possible whole-plane cones. An eligible plane includes continuously variable complex directions.

If an input excludes T then G belongs to C(T). In particular, if nine or more private words are excluded after refinement, their exact set is an intersection of the 84 masks. Starting with all 72 words, intersect with each mask in turn, retaining the existing sets and their new intersections whenever they still have at least nine members. This exhausts all 1,026,802 relevant intersections. The procedure allows an arbitrary number of rank-one terms.

The [certificate](certificates/purity-separators.json) supplies 7,199 integer Hermitian matrices K. For every one of the 1,026,802 targets, at least one K simultaneously has nonnegative expectation on every eligible line and a positive semidefinite restriction to every eligible plane. The plane check includes both diagonal entries and the determinant, so it holds on the entire complex plane. Such a K obeys Tr(KG) ≥ 0 if G belongs to C(T).

The same matrices have negative trace and a verified uniform margin. With K₀ = K − Tr(K)I/3, the exact checks establish
```text
(Tr K)² ≥ (6/19) ‖K₀‖²_F,     Tr K < 0.
```
For Tr G = 1, the identity ‖3G−I‖²_F = 9 Tr(G²)−3 shows that Tr(G²) < 7/19 implies ‖3G−I‖_F < √(6/19). Cauchy–Schwarz then gives
```text
3 Tr(KG) = Tr K + Tr[K₀(3G−I)] < 0.
```
A scalar K with K₀=0 satisfies the same strict conclusion directly. Thus no G below the stated purity can belong to a target cone that would exclude nine private words. [Exact verifier](check_ball.py)

## 4. Combine the bounds

The two thresholds have a strict overlap. Their difference is **7/19 − 661/1800 = 41/34200**. Every potentially winning marginal therefore lies in the range checked in step 3. Eight Bob settings can exclude at most 8×8 = 64 of the 72 private words in that range. At least eight private words then survive, supplying deterministic classical strategies. For a higher-purity marginal step 2 already supplies a surviving word. This proves the theorem, including all mixed states, arbitrary Schmidt orientations and singular marginals.

## A separate certificate by direct separation

The kit includes a separate [common-state certificate](certificates/common-state.json) and [verifier](independent/verify_common_state.py). It bypasses the purity inequalities. Each of 48 Hermitian forms is nonpositive on all five perpendicular planes of a designated word, which implies Tr(HG) ≤ 0 for any marginal that permits every word to be excluded. For every required target the certificate constructs a positive combination of these inequalities, up to the verified symmetries of the measurement families, whose matrix is strictly positive on every eligible line and plane. A positive decomposition of the trace-one G in that target cone would imply strictly positive trace pairing, a contradiction.

The verifier checks 1,554 representative cases. The 144 symmetries give all 219,000 inclusion-minimal word intersections with at least nine private words. Every larger relevant intersection contains a minimal one, so excluding it would also exclude a certified minimal target. The verifier recomputes the eligible generators and tests coverage from the input. The two proofs share the exact control and its incidence geometry. Their marginal inequalities and obstruction certificates are different.

## Scope and attribution

Cabello supplied the nine-setting construction. Renner et al. studied the same five Alice measurements with partially entangled states using state exclusion. Their result is compatible with the lower bound here because their construction permits more Bob settings. Kernaghan’s pinned §7.4, Table 11 treats a finite library of 14 bases. This kit concerns arbitrary finite POVMs at Bob, with Alice’s five inputs fixed. Its results are local, exact computer-assisted proofs. The Commons construction checker evaluates positive game submissions; this impossibility result has not been adjudicated by the Commons. [Cabello](https://doi.org/10.1103/fx9d-488z) · [Renner et al., §III and Appendix F](https://arxiv.org/html/2604.26605v1#A6) · [Kernaghan, §7.4](https://arxiv.org/html/2603.16988v1#S7.SS4)
