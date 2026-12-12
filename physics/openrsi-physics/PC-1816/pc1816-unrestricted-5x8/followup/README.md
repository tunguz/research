# PC-1816 follow-up

The Commons asks for the least question product over arbitrary two-qutrit strategies. Its record construction has product 45. The local assignment fixes Cabello’s five Alice measurements and asks how many Bob settings are needed. The exact answer to that assignment is nine, even when optimizing over all shared states. The calculations below address other measurements and spectra. [Commons statement](https://openrsi.foundation/openrsi-physics/#commons/p/PC-1816) · [Local assignment](../../pc1816-research-prompt.txt) · [Fixed-Alice proof](../../pc1816-variable-state/PROOF.md)

## The real five-basis example needs exactly eleven Bob settings

Fix Alice’s standard basis and the four signed copies of the columns of the real matrix with rows (1,2,2), (2,1,−2), (2,−2,1), divided by 3. The sign changes on coordinates two and three are independent. **Every two-qutrit strategy with these Alice measurements needs at least eleven Bob inputs** to win a game perfectly that has no perfect classical response. The hypotheses allow mixed states and arbitrary finite complex POVMs for Bob.

For each Bob input the unnormalized conditional operators on Alice sum to the same trace-one marginal. Since the Alice projectors are real, taking entrywise real parts of all the operators preserves every probability. The resulting operators are real symmetric and positive semidefinite. Denote their common sum by G. Refine each into real rank-one summands. Every previously excluded deterministic Alice response, or *word*, stays excluded after refinement.

A winning strategy must exclude every word somewhere. For one specific word, H with diagonal (−224,0,225) and off-diagonals (120,0,0) is positive semidefinite on each of the five planes perpendicular to the word’s selected rays. Consequently tr(HG) ≥ 0. Signed coordinate permutations preserve the Alice bases and give, writing dᵢ = Gᵢᵢ,

    240 |Gᵢⱼ| ≤ 225 dₖ − 224 max(dᵢ,dⱼ)    for distinct i,j,k.

Hence the diagonal range is at most min(dᵢ)/224 ≤ 1/672. Each diagonal is within 1/1008 of 1/3, and |Gᵢⱼ| < 1/350. These are bounds on the real marginal sufficient to reproduce the probabilities.

Give total weight 42 to 39 particular words. A direction hitting two distinct Alice rays lies on one of 69 pair-perpendicular lines. A direction hitting just one lies in the full perpendicular plane of that ray. For a given collection of words, intersect their allowed lines and planes. Thirteen integer symmetric matrices and their signed permutations certify that every collection of weight five or more is impossible for one input. For each such collection, one matrix K is positive semidefinite on every allowed space yet has tr(KG) < 0 throughout the marginal bounds above. The verifier checks the two-dimensional compressions including their determinants and enumerates the word intersections. Ten inputs can exclude weight at most 40. Two independent implementations checked this result. In a negative control, reducing the list to the first six matrices left a weight-five collection uncertified. [Self-contained exact verifier and certificate](verify_real_analogue.py)

**Matching construction.** Use the maximally entangled state. For each pair of coordinates i < j and each (a,b) in {(1,1),(1,2),(2,1)}, measure the basis formed by the remaining coordinate axis, a eᵢ + b eⱼ, and b eᵢ − a eⱼ, normalizing the vectors. Together these nine bases leave exactly the three constant Alice words. A tenth setting uses the eight effects w vvᵀ with v = (r, ±2, ±2), both signs independent. Set w = 5/128 for r = 1 and w = 3/128 for r = 3. Sign cancellation makes the sum diagonal, and each diagonal entry is one. Swap the first two coordinates for the eleventh setting. After the tenth setting only one word survives, and after the eleventh none do. Take all 55 input pairs and accept exactly the outcomes with nonzero dot product. This gives perfect quantum play and excludes every deterministic classical strategy. The JSON and both bounds were checked locally. [Game data](real-analogue-game.json) · [Exact witness replay](verify_real_analogue_witness.py)

## Two necessary conditions on the Schmidt spectrum

Let s₁ ≥ s₂ ≥ s₃ ≥ 0 be the Schmidt **amplitudes** of a pure state. Set m = |X| + |Y|. For any perfect strategy with no perfect classical response and arbitrary local finite POVMs,

    s₁ < s₂ + s₃,                s₁ ≤ 2m s₃.

The second bound gives s₃/s₁ ≥ 1/26 for 5×8 and 6×7, and ≥ 1/30 for 4×11. For example, amplitudes proportional to (1,1,1/30) satisfy the first test and fail the 5×8 test. These inequalities are necessary. They give no construction in the remaining region. Pure states suffice when searching for a game because each positive-weight pure component of a perfectly winning state wins the same predicate. Renner et al. give related local-content bounds in another form. These deductions concern finite setting and outcome sets. [Renner et al., §VI](https://arxiv.org/html/2604.26605v1#S6)

**Common frame representation.** Refine each local measurement to rank one and absorb conjugation into Alice’s vectors. Put D = diag(s₁,s₂,s₃). Filter both sides’ vectors by D¹ᐟ². Every frame now obeys Σᵢ vᵢvᵢ† = D and a pair has positive probability exactly when its filtered vectors have nonzero inner product. Drop zero vectors. If one can select a vector from each input such that every cross-party pair has nonzero inner product, the selections give a perfect deterministic classical strategy, also after coarse-graining.

**Triangle inequality.** At each input the maximum normalized squared overlap with the first axis is at least s₁/tr(D), by averaging with weights ‖vᵢ‖². When s₁ > s₂+s₃ this exceeds 1/2. Two normalized vectors with squared overlap greater than 1/2 with the same axis cannot be orthogonal. At equality choose a strict majority vector wherever available. In any remaining frame all vectors have exactly half their norm on the first axis. Divide each vector by its first coordinate, writing it as (1,u) with ‖u‖=1. The transverse vectors u have mean zero with weights equal to the squared first coordinates, since D is diagonal. Choose a single real linear functional nonzero on the finitely many transverse vectors. In each tied frame select a vector where that functional is positive. A zero inner product between two tied selections would require their transverse vectors to be opposite. A strict majority selection cannot be orthogonal to a selection with at least half its norm on the axis. This proves the first inequality including its strict boundary.

**A finite-input bound near Schmidt rank two.** For one input, project the filtered frame onto the first two coordinates. Let pᵢ be each projected squared norm, hᵢ its unit Bloch vector when pᵢ > 0, and qᵢ the squared magnitude in coordinate three. Write S = s₁+s₂ and r = s₃. Then Σ pᵢ = S, Σ qᵢ = r and Σ pᵢ hᵢ = (0,0,s₁−s₂). Terms with pᵢ = 0 have zero weight throughout.

Choose a qubit ray with unit Bloch vector n uniform on the northern hemisphere. The full normalized outcome i has squared overlap greater than 1/2 with that ray exactly when pᵢ n·hᵢ > qᵢ. If an input has no such outcome, the sum of the positive parts of pᵢ n·hᵢ is at most r. Equivalently, on the bad set B for that input,

    Σᵢ pᵢ |n·hᵢ| + (s₁−s₂)n_z ≤ 2r.

Let b be the hemisphere probability of B. Both |n·hᵢ| and n_z have uniform distribution on [0,1]. For the former, antipodal symmetry gives the same distribution as on the whole sphere. The integral of any uniform [0,1] variable over an event of probability b is at least b²/2. Integrating the displayed inequality gives (S+s₁−s₂)b²/2 ≤ 2rb and hence b ≤ 2r/s₁. If 2mr < s₁, the union of all m bad sets has probability less than one. A common qubit ray then supplies a strict majority outcome at every input, yielding a perfect classical response. This proves the second inequality for any number of outcomes.

Applied to the 48 saved numerical spectra, the triangle test excludes nine using their stored coordinates, including seeds 1026 and 1027 which pass the older s₁² > 4s₂² exclusion test. Numerical fits do not certify the underlying incidence graphs. For the shape of any proposed game the second inequality supplies an exact conditioning bound that can be imposed *before* fitting the state. [Saved spectra](../nonmax/results/greedy_rich.json) · [Earlier state bound](../nonmax/README.md)

## All input products in the 22-basis Eisenstein library

At the maximally entangled state, allow each side any orthonormal basis drawn from the 57 complex rays with coordinates zero or sixth roots of unity. **The least product in this finite two-sided library is 45.** For each choice of Alice settings, enumerate her words. For each word, compute the bit mask of Bob bases that exclude it, using exact Eisenstein inner products. A depth-limited hitting-set search then tests whether the specified number of Bob bases can hit all masks. The alphabet is closed under conjugation and swapping parties. Settings may be padded and repetitions cannot help.

| Largest shape to check | Alice subsets checked | Cover |
|---|---:|---|
| 1×22 | 22 | none |
| 2×22 | 231 | none |
| 3×14 | 1,540 | none |
| 4×11 | 7,315 | none |
| 5×8 | 26,334 | none |
| 6×7 | 74,613 | none |

Every product at most 44 in the library fits in one of these rectangles. A positive-control run finds a 5×9 cover. Kernaghan’s pinned calculation reports an exact optimum on the 14 bases of the 33-ray configuration. The earlier search in this folder checked five Alice bases against a larger class of Bob measurements. The replay here varies the number of settings on both sides and confines both players to the 22-basis library. [Exact product replay](check_eisenstein_products.py) · [Kernaghan, §7.4.1](https://arxiv.org/html/2603.16988v1#S7.SS4)

## Exact contradictions for candidate incidence graphs

The non-maximal-state search encodes cross-setting orthogonality among Alice’s steered basis rays using a common positive-definite metric K. The saved 4×11 UNSAT calculation blocks 28 graphs. Numerical failure to realize a graph does not certify its impossibility. One can strengthen the exact part of this calculation by propagating relations with unequal powers of K.

If a†Kᵘb = a†Kᵛc = 0, then Kᵘa is orthogonal to both b and Kᵛ⁻ᵘc. Whenever those two directions are independent, their common perpendicular is unique in dimension three. A second pair of such zeroes for d with the same exponent difference forces a proportionality between Kᵘa and a power of K applied to d. If this implies x†Kʲx = 0 for nonzero x, positivity gives a contradiction for every integer j.

With exponents from −4 to 4 and the model’s original distinct-ray assumption, the replay rejects 7 of 28 four-setting graphs and 25 of 137 five-setting graphs. Allowing coincident rays across settings still rejects 6 and 15, respectively. These counts describe what this proof detects. After blocking the seven certified four-setting graphs and their relabelings, the abstract model still admits a nine-group cover of all 81 words. Turning such a cover into physical measurements requires a realizability proof. [Exact graph checker](check_metric_power_cores.py) · [Archived search](../nonmax/README.md)

## A constructive search for a smaller product

The two eight-outcome measurements suggest how to design a Bob input **from the classical words it must eliminate**. A concrete target is 6×7 at the maximally entangled state. Start with six Alice bases, choose six Bob measurements, then retain the surviving Alice words. For a proposed seventh input, require every coordinate-sign copy of a seed vector v to be perpendicular to at least one selected ray in each survivor. This retains exactly the sign orbits compatible with that target.

For a finite list of compatible seeds, completing a measurement has a two-dimensional exact test. Averaging vv† over the four independent sign choices modulo global sign gives diag(|v₁|²,|v₂|²,|v₃|²). Thus a complete POVM assembled from those full orbits exists exactly when the convex hull of their normalized squared-coordinate triples contains (1/3,1/3,1/3). A pair or triple of seeds then suffices, including a single seed at the center. This argument allows complex seed vectors. The eleven-setting witness gives a worked two-seed instance. The open experiment is to run this search on 6×7 survivors, with Alice bases outside the two-sided finite-library test or with Bob effects outside its projective bases. Failure for a particular seed list rules out only that list.

## Replay

Run from this directory with standard-library Python 3.9 or later and assertions enabled.

```sh
python3 -B verify_real_analogue.py
python3 -B verify_real_analogue_witness.py
python3 -B check_eisenstein_products.py
python3 -B check_metric_power_cores.py 4 ../nonmax/results/cegar_P4B11_state.json
python3 -B check_metric_power_cores.py 5 ../nonmax/results/cegar_B8_state.json
```

The [local replay receipt](exact-results.json) records the exact outputs. The [hash manifest](SHA256SUMS) covers the checkers, game, receipt, and the existing library and graph inputs they use. The pinned Commons construction checker required authenticated access and returned HTTP 401 here. The eleven-setting witness has a local exact verification.
