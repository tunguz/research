# Round 15 — the positive-sheet point of the second order-five family

At the positive-sheet half-angle point $t=(9/25,11/50,8/25,1/32)$ in $H_{5,1}$, **every perfect cover requires at least 20 finite complex Bob settings**. This excludes $6\times7$ for every shared state at the point. A second certificate excludes $6\times7$ throughout the closed four-parameter box of half-width $1/3000$ about $t$. [State subdivision](cells/PROOF.md) · [Parameter-box proof](global/PROOF.md)

Alice's settings are the coordinate basis and $D^k U(t)$ for $k=0,\dots,4$, with $D=\operatorname{diag}(1,\zeta_5,\zeta_5^2)$. A word chooses one outcome in each basis. Call a marginal $G$ viable if each of the 729 words can be covered individually. A perfect game must cover them all with a single list of Bob settings at the same $G$. For a mixed shared state, Bob's effects still give positive conditional operators on Alice summing to $G$. A zero joint probability puts the conditional operator's range in the corresponding perpendicular plane. This justifies using the same word and pair cones for arbitrary shared states. [Word and pair cones](../round14/obstructions/PROOF.md)

## Viable marginals

At $t$, 1,892 single-word inequalities give a bounded polytope in the eight real coordinates of a trace-one Hermitian $G$. Every viable marginal satisfies $\|G-I/3\|_F<0.118$ and $\|G-I/3\|_{\rm op}<0.09632$, hence has full rank. Exact rational certificates give both endpoints for each diagonal, real and imaginary coordinate of the outer polytope. Attainability of those endpoints by viable marginals is open. [Coordinate table and certificates](marginals/PROOF.md)

There is a full-dimensional viable region around $I/3$. In coordinates $(G_{00}-1/3,G_{11}-1/3,\operatorname{Re}G_{01},\operatorname{Im}G_{01},\operatorname{Re}G_{02},\operatorname{Im}G_{02},\operatorname{Re}G_{12},\operatorname{Im}G_{12})$, the largest centered cube contained in that region has half-width in **$[0.0017561,0.0017562)$**. For the centered ball in the sum-of-absolute-values norm, the radius lies in **$[0.0071410,0.0071411)$**. The lower endpoints follow by convexity from 198,288 individual word–vertex tests. At each upper endpoint an explicit vertex fails a word inequality. [Inner and outer witnesses](interior/README.md)

## State subdivision and clique bounds

An adaptive subdivision of the outer coordinate box yields **240 closed cells**. Each has its own clique of 20–27 words. For every pair in a leaf's clique, an integer certificate proves the words incompatible throughout the viable part of the cell. There are 50,474 such pair checks, and every common boundary is covered. The bound 20 is a lower bound on the number of Bob settings. At $G=I/3$ the word-incompatibility clique number itself is **exactly 46**, by a 46-word witness and a matching exhaustive upper bound. The minimum size of a full measurement cover at that marginal is still undetermined. [Cell proof](cells/PROOF.md) · [Exact maximum at the center](pairs/README.md)

## Parameter neighbourhood and chart coverage

For every viable marginal throughout the four-parameter box, the fixed eight words with ternary IDs **166, 325, 718, 353, 137, 700, 369, 441** are pairwise incompatible. Their 28 pair inequalities follow from 145 certified single-word forms. The proof holds on the faces and corners of the parameter box as well. The stronger 20-setting bound was established at its center. [Uniform clique proof](global/PROOF.md)

The entire new box lay in the round-fourteen residual. It adds exactly $1/585937500000$ to the excluded fraction of the two-sheet chart, with uniform measure in the four half-angle coordinates. The cumulative excluded share is **87.26583755821%**. **12.73416244179%** remains unresolved, so the family-wide $6\times7$ case is still open. The exact fractions and new closed rectangle are recorded in the coverage receipt. [Updated coverage](coverage.json) · [Archived baseline](../round14/coverage.json)

## Replay

From the project directory, run `bash round15/verify_all.sh`. The replay requires Python 3.9+ and a C++17 compiler supporting 128-bit integers. It checks the file digests, the marginal bounds and viable interior, the state cells, the exact fixed-state clique number, the parameter neighbourhood and the coverage increment. The optional discovery programs use numerical solvers. [Replay script](verify_all.sh)
