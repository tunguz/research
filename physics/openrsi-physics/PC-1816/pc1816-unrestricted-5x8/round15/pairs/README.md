# Incompatibility at the maximally mixed marginal

At the positive-sheet half-angle parameters `(9/25, 11/50, 8/25, 1/32)`, the 729-word incompatibility graph at `G = I/3` has **clique number 46**. All 729 individual words are viable there.

## Exact maximum

Run `python3 maximal/verify.py` from this directory with stock Python and a C++17 compiler. The verifier regenerates the fixed geometry. It checks a 46-word clique by proving separation for each of its 1,035 unordered pairs, using 512 representatives under the order-five symmetry. For the upper bound, it begins with every pair eligible for a compatibility check. It removes an edge only after verifying a compatible decomposition of the identity marginal on its common supports. Eleven additional conic decompositions from `maximal/witnesses.json.gz` tighten the resulting graph. An exhaustive clique search proves that this upper graph has maximum size 46. The same replay also checks all 729 individual word cones.

## Pair halfspaces for subdividing states

Run `python3 verify.py` from this directory. The standard-library replay checks **4,945** integer pair separators for distinct pairs and all edges of **15** stored cliques. Their largest has size 40.

Each `pairs` row of `bank.json.gz` has the form `[a,b,H]`. Word IDs are zero-based lexicographic ternary indices of length six. The nine integers in `H` are its three diagonal entries followed by the real and imaginary components of the upper-triangular entries in order 01, 02, 12. The checker proves nonnegativity on the whole common support for the two words, including the full orthogonal plane at a shared ray. The pair is incompatible at every marginal satisfying `Tr(HG) < 0`. In this coordinate order the trace pairing has a factor of two for the six off-diagonal components.

As a direct bound for nearby marginals, the words `135, 441, 353, 265, 331, 698, 700, 309` form a clique on the closed Frobenius ball of radius **0.08422** about `I/3` in the trace-one hyperplane. For each of the 28 separators the replay checks, by squaring and clearing rational denominators, that `-Tr(H)/3 > 0.08422 ||H - Tr(H) I/3||_F`. Cauchy–Schwarz then gives strict separation throughout the ball.

The optional `discover.py` uses NumPy, SciPy, and Clarabel. It proposes separators by projecting the negative identity marginal onto the dual cones of pairs drawn from three nearby round-thirteen clique lists and their cyclic shifts. All stored forms are checked at the exact round-fifteen point.
