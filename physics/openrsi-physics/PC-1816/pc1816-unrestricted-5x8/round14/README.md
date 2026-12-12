# Round 14 · The remaining complex chart of the second order-five family

**All-state exclusion for the six-by-seven game now covers 87.265838% of the complex chart, up from 51.707125%.** This closes 73.631385% of the region left by the Round 13 global subdivision. This partition leaves 12.734162% outside its all-state certificates. The full family remains open. These are fractions of the two-sheet CKM half-angle chart, weighted uniformly in its four coordinates. Both sheets and their boundaries enter the verification. Volumes are computed after removing overlaps. [Exact coverage receipt](coverage.json) · [Round 13 baseline](../round13/README.md)

Alice uses the coordinate basis and the five bases $D^k U$, with $D=\operatorname{diag}(1,\zeta_5,\zeta_5^2)$ and $0\le k<5$. All exclusions below allow arbitrary shared two-qutrit states and finite complex Bob POVMs. A word selects one outcome from each of Alice's six bases. A marginal is viable if each of the 729 words can be excluded individually. For a perfect game with seven Bob settings, a common list of seven measurements must exclude all the words at the same marginal.

## Added word constraints

The nine constant-column word inequalities from Round 13 gave a useful benchmark. Whenever they hold at some $q_i=\sqrt{p_i}$, three explicit cyclic measurements at the diagonal marginal $\operatorname{diag}(p)$ cover those nine words. This makes extra words essential for testing the rest of the family. At $(1/4,3/10,1/4,3/4)$ on the positive sheet, the constant words remain coverable at $I/3$ throughout a half-width $1/30$ box. Three **mixed-column word orbits** exclude every state throughout the concentric half-width $1/150$ box. [Construction and integer proof](mixed_example/PROOF.md)

For the global test, a Hermitian form gives a lower bound on its expectation against a viable marginal if each of the six bases contains a ray on whose perpendicular plane the form has that lower bound. The choices of ray define the word. The order-five average of a viable marginal is diagonal and still viable, so these necessary conditions cut out a polygon in the two-dimensional simplex of diagonal marginals. An empty outer polygon excludes all shared states. Applying the average here only uses single-word viability. The proofs about seven *common* settings use the original shared marginal. [Single-word proof](words/PROOF.md)

The first pass verifies 1,530,058 dyadic cells at a maximum depth of 26. It uses 493,219 integer Hermitian directions, selected by tile. The supplemental pass targets 30,553 tiles left partly open, tries directions from neighbouring cells, ranks all 153 cyclic word representatives, and verifies its selected constraints through depth 28. Together with the triangle refinement, the word tests exclude **87.262796%** of the chart for any number of Bob settings. [Supplemental proof](supplement/PROOF.md) · [Triangle refinement](refinement/PROOF.md)

## Clique and weighted exclusions for seven Bob settings

- **Eight-word cliques.** On 1,491 boxes in the previous all-state residual, each edge of an eight-word clique is certified by a dual inequality valid throughout its box. The 41,748 pair checks allow all shared states, including nondiagonal marginals. The boxes have disjoint interiors. After the global word exclusions, they add $7961/268435456$ of the full chart. [Certificates and replay](obstructions/PROOF.md)
- **Weighted word sets.** On both phase sheets, seven settings fail throughout the chart-clipped box of half-width **$1/100$** about the historical rational Fourier centre. This is eleven times the Round 13 half-width. Eight additional depth-24 cells also pass. Across the Fourier subdivision and those cells the verifier checks 12,051 integer certificates and 60,255 rotated forbidden subsets. [Weighted proof and coordinates](structure/PROOF.md)

| Contribution, in order of accounting | Additional percentage points of full chart |
|---|---:|
| Round 13 all-state subdivision | 51.707125 |
| Refined nine-word subdivision | 3.970204 |
| First bank of mixed-word constraints | 29.044267 |
| Targeted word constraints | 2.541200 |
| Eight-word clique boxes | 0.002966 |
| Weighted boxes | 0.000076 |
| Eight-word clique at a newly tested rational centre | 0.000001 |
| **Total excluded** | **87.265838** |

The three-orbit example is already included in the global word exclusion. The [exact fractions](coverage.json) determine the total before rounding. An independent verifier paints the global cells into depth-28 bitmaps and integrates the remaining portions of the local rectangles by exact rational endpoint sweeps. [Independent coverage calculation](structure/audit_volume.py)

## A viable centre closed for all shared states

At the previously unsampled positive-sheet centre $(2/7,3/10,1/3,1/16)$, all 729 single words have constructive positive decompositions at $I/3$ throughout a half-width $1/50000$ box. A newly fitted eight-word clique excludes seven settings on the **larger half-width $1/400$ box at every shared state**. Its word IDs are 306, 268, 318, 434, 617, 642, 251 and 697. The 153 single-word cuts and 28 pair certificates hold throughout that box. Its entire volume, $27/5000000000$ of the chart, is additional to the preceding union. [Uniform viability](residual_witness/PROOF.md) · [All-state clique proof](anchor_clique/PROOF.md)

## What remains

A different positive-sheet point, $(9/25,11/50,8/25,1/32)$, remains in the final all-state residual and is exactly viable at $I/3$. Even a complete test of individual words would therefore retain this point. The next target is the region of viable shared marginals at that point. Subdividing the state region would allow a different eight-word clique or weighted obstruction on each part. [Residual witness and verifier](residual_witness/PROOF.md)

The reference 48.29% and the current residual both use the Round 13 global subdivision as their starting point. The earlier separately reported local neighbourhoods still apply wherever they intersect this residual. The second witness is outside those neighbourhoods.

The [residual export](residual.json.gz) covers both chart sheets after the global word tests and names every local rectangle to subtract. Each sheet has a sequence of alternating gap lengths and run lengths in depth-28 cell units, starting from cell zero. The path bits cycle through coordinates $t_1,t_2,t_3,t_4$. There are 2,448,396 runs before subtracting the local boxes. A point on a shared face is excluded if any incident closed certificate contains it. Query an exact rational coordinate using the command below. [Point lookup](residual.py)

```sh
python3 -B round14/residual.py 1 9/25 11/50 8/25 1/32
```

## Replay

From the project directory run `bash round14/verify_all.sh` with Python 3.9+ and Clang or GCC supporting C++17 and 128-bit integers. The launcher rebuilds both global word passes, verifies the local proofs and compares the exact union and the residual export with the archived results. NumPy, SciPy and numerical optimization are used in optional witness discovery. [Full replay](verify_all.sh)
