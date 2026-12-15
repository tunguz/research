# Round 66 · Four qutrit inputs require twelve on the other side

**The unrestricted lower bound rises from 16 to 25.** For every two-qutrit state and arbitrary finite POVMs, if one player has four inputs and the joint positive support contains no deterministic response, the other player has **at least twelve inputs**. Twelve suffice. The four-input measurements must be the four mutually unbiased bases up to unitary equivalence, relabeling and splitting effects into parallel parts. The state must be pure and maximally entangled.

This settles every four-input case below the record of 45, including unrestricted 4×4. The minimum remains open in **[25, 45]**. Up to exchanging players, the remaining products below 45 are $25,30,35,36,40,42$, corresponding to $5\times5$ through $5\times8$, $6\times6$ and $6\times7$. To establish 45 it suffices to exclude **5×8 and 6×7**. Either player may duplicate an input without changing the existence of a deterministic response.

## From an arbitrary strategy to four lists

A deterministic response chooses one answer per input on both sides, with every chosen joint probability positive. Its existence rules out perfect quantum advantage for any game won perfectly by that strategy. Conversely, a quantum support with no such response defines a game by accepting precisely the positive entries, with all input pairs queried.

Take any unit vector in the support of the shared state. Every zero joint probability remains zero for that vector, since the joint effect is positive semidefinite. Refine the four-input player's effects into rank-one terms. Any deterministic response after refinement would descend to one for the original strategy. Omit terms of zero Born probability. These reductions preserve the absence of a deterministic response.

The normalized conditional states on the opposite qutrit are four finite lists of unit rays. Each list, sampled with its Born probabilities, has mean projector $G$ equal to the same reduced state. A word chooses one ray from each list. Every word must be blocked at some opposing input, meaning every effect there annihilates at least one chosen ray. Otherwise choose a compatible answer independently at each opposing input to complete a deterministic response.

## The equality step

For independent draws from the four lists define $u=3\operatorname{tr}(G^2)-1$ and let $v$ be the mean of $(3\operatorname{tr}(P_iP_j)-1)^2$ over all pairs of different lists and the draws. Earlier comparisons showed that $u$ is small. The new result is the exact identity
$$
 u+v=0.
$$

1. The [conditional Gram inequality](spectral/PROOF.md) constrains the sum of the two overlap products obtained by holding two draws fixed and integrating each other list. A quadratic form depending on the common marginal bounds the terms that would require a second draw from the same list.
2. The [integer proof](moments/PROOF.md) uses this inequality in a comparison with 611 squares. It bounds the error by a multiple of $u+v$ itself. After the entire error is included, the result is $0\le -c(u+v)$ with $c>66/10^9$. Both terms are nonnegative. A second derivation first bounds $v$ by $0.001645$ and then uses a separate 184-square equality certificate.

Thus $G=I/3$, and the positive sampling weights make every individual cross-list squared overlap exactly $1/3$. There is no restriction on the number of outcomes, phases or weights in this argument.

## Recovering the physical strategy

Every vector in the shared state's support has maximal Schmidt rank and equal Schmidt coefficients. A subspace of dimension at least two cannot have this property. For two independent vectors with invertible coefficient matrices $A,B$ the cubic $\det(A+zB)$ has a complex root giving a nonzero vector of smaller rank. The shared state is therefore pure. In Schmidt coordinates its steering map takes physical rays to their conjugates, preserving squared overlaps.

The four real spans of $P-I/3$ are mutually orthogonal in the eight-dimensional traceless Hermitian space. Each has dimension at least two because the list spans the qutrit and its projectors span $I$. Consequently each has dimension exactly two. Three independent vectors with column matrix $A$ have projectors spanning the whole three-dimensional projector span of that list. The fact that $A^{-1}I A^{-*}$ is diagonal makes the three directions orthogonal. Every other projector lies on an axis of that basis. This proves the basis classification after merging parallel effects.

The argument applies to **every** refinement. An original effect of rank at least two could be refined to include four distinct directions selected from its range. Subtract a small positive multiple of their projector sum, smaller in operator norm than the least positive eigenvalue on that range, and decompose the positive remainder. All four directions have positive mass at full Schmidt rank, a contradiction. Thus the original nonzero effects too are rank one.

## Why twelve are necessary and sufficient

The [basis and kernel calculation](../round51/geometry/PROOF.md#recovering-the-measurements) reduces the complete set of bases to the standard qutrit set. For each of its 81 words put $K=\sum_i P_i-2I$. For 72 words $K$ has positive determinant, one positive and two negative eigenvalues. We have $\operatorname{tr}K=-2$, $\operatorname{tr}K^2=4$ and $\operatorname{tr}(P_iK)=0$. Hence $-K^{-1}$ has trace zero and positive semidefinite compressions to the four orthogonal planes. Each compression has a positive eigenvalue by interlacing and annihilates $Kp_i$ for $P_i=p_i p_i^*$. Thus its kernel is precisely that line.

A blocking POVM resolves $I$. Its effects give nonnegative trace pairings with $-K^{-1}$ that sum to zero, forcing each effect onto one of the four lines. The [Eisenstein integer check](../round51/geometry/verify.py) finds twelve distinct line sets, each required by six words. Each set consists of one axis and three planar directions with mutual squared overlap $1/4$. The three planar projectors sum to $3/2$ times the plane projector by comparing trace and squared norm. The unique resolution weights are one on the axis and $2/3$ on each planar line, since their projector Gram matrix is invertible. Two distinct line sets therefore require distinct inputs. Together they cover all 81 words, including the remaining nine, proving sharpness.

With three or fewer inputs, duplicate one input until there are four. Duplicating a measurement preserves absence of a response, but the duplicate lists have a cross overlap of one. This contradicts the equality step. Four inputs require product at least 48. All remaining strategies use at least five inputs on both sides, proving the stated bound of 25.

## Implications for five and six inputs

After removing duplicate direction sets, at least four of the five four-input subsets at 5×8 and fourteen of the fifteen at 6×7 must contain a word that no opposing POVM could block. Each such word requires at least two opposing inputs to cover its completions. When only two contribute, their surviving replies satisfy an orthogonality condition involving the common marginal. The [proof and Cabello check](remaining/PROOF.md) also give a necessary condition for every pair of inputs at 5×8 and every triple at 6×7. These cases remain open.

## Checks and scope

Run from the directory containing `round66` with standard-library Python 3.9 or later and assertions enabled.

```sh
(cd round66 && shasum -a 256 -c SHA256SUMS)
sh round66/verify_all.sh
python3 -B round66/moments/crosscheck.py
```

The shell script rechecks the earlier phase identities, C2, the purity comparisons, the new formulas, both equality derivations, the 81 words and the separate Cabello example. The last command expands the three new archives by a second method using ordered products and explicit permutations. It shares the inherited factor definitions with the first checker. Both require the analytic reductions in the linked proofs. No optimizer, C++ compiler, SAT solver or large proof restoration is needed for the theorem.

Two [support counts](unforced/PROOF.md) and an [argument for one ternary input](ternary/PROOF.md) were also obtained during this round. They are superseded by the unrestricted result. Their separate scripts retain the narrower computations for comparison. Neither is used in the theorem.
