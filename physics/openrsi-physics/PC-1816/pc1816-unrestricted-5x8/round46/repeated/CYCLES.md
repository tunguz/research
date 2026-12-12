# Sparse zero graphs on five and six ternary inputs per side

For every partition into whole ternary inputs on each side, a forbidden
graph of any of the following shapes admits a classical response or has
strictly positive quantum loss in arbitrary finite dimension.

| Shape | Graph |
|---|---|
| $5\times5$ | $3C_{10}$ |
| $6\times6$ | $3C_{10}+C_6$, $3C_{10}+P_6$, $3C_{10}+2P_3$ |

Here $P_i$ is the path on $i$ vertices. The components can cut across
inputs in every way. Edges are the forbidden pairs and omitted pairs
are free. The theorem uses the whole inputs indicated. It does not
justify deleting arbitrary inputs from a larger game with edges to the
remaining inputs.

## Exhaustion

The C++ search and Python replay use the same convention. A component
with $2k$ vertices is a cycle of $k$ Alice positions and $k$ Bob
positions, with Alice $i$ adjacent to Bob $i$ and $i+1$ modulo $k$.
For $P_6$ one can add the missing edge. For two $P_3$ components the
centres must be on opposite sides by balance. Add two opposite edges
to make a six-cycle. An independent transversal of the completed graph
survives deletion. The replay revisits all survivors with all six
single-edge deletions and all three opposite pairs.

Alice positions are coloured by input, using each colour three times.
On each ten-cycle the replay enumerates all five-letter words respecting
the remaining colour counts, modulo dihedral actions on its positions.
For the first component it also identifies words under all permutations
of input names. For later components it keeps the subgroup of colour
permutations preserving the previous words up to their separate dihedral
actions. Every such stabilizer preserves the remaining counts and
extends to an action on all completions. The three remaining positions
of any six-cycle can be freely permuted. The three ten-cycles can be
ordered by a local invariant, namely the least word under dihedral
action and renaming colours in order of first appearance. The replay
keeps every tie.

For a fixed Alice colouring, each of $3^m$ Alice words blocks a set of
Bob positions, namely the union of its neighbours. A partition of Bob
positions into triples has no classical response precisely when each
blocked set contains a whole triple. At every step choose a smallest
remaining blocked set. Branch on all triples inside it. Drop every set
containing that triple and remove its positions from all other sets.
A set with fewer than three positions makes completion impossible.
This covers every partition with the required property, allowing
duplicate search paths. When no sets remain, the search checks there
are at most three unused positions and completes the last triple if
needed.

Each surviving pair of colourings is encoded by the least alternating
word over permutations of the three ten-cycles, rotations and reflections
preserving the sides, and independent renaming of each side's colours in
order of first appearance. The encoding explicitly interleaves Bob $i$
with Alice $i$. Reflection sending Alice $i$ to $j-i$ sends Bob $i$
to $j+1-i$. Equal encodings thus preserve the forbidden graph and the
input partitions, including the family of allowed deletions on $C_6$.

| Inputs per side | Alice colourings | Search nodes | Leaves | Representatives |
|---:|---:|---:|---:|---:|
| 5 | 552 | 214,293 | 26 | 5 |
| 6 | 15,684 | 143,362,256 | 6,695 | 879 |

## Quantum obstructions

For each representative the verifier reconstructs the zero set $Z$.
It uses the [Round 44 integer Gram verifier](../../round44/loss.py) on
the certificates in [cycles.json.gz](cycles.json.gz). These lower-bound
the sum of forbidden probabilities, without averaging over questions.
The proposals used Round 44's direct and conditional Gram solvers.
The exact verification uses only the integer coefficients and checks
positive definiteness by fraction-free elimination.

| Inputs per side | Direct | Conditional | Least certified sum |
|---:|---:|---:|---:|
| 5 | 4 | 1 | $11867/500000$ |
| 6 | 95 | 794 | $431/1000000$ |

The six-input certificates apply to 843 opposite-edge deletions and
46 single-edge deletions. A certificate for fewer forbidden pairs
continues to apply when more are forbidden. For every deletion choice
without a corresponding certificate or one for a subset of its zeros,
the verifier finds a classical response by testing the blocked sets
directly. Of 8,790 representative subcases, 5,336 admit a classical
response and 3,454 have a certified quantum loss bound.

## Replay

Run `python3 -B cycles_verify.py` here. It uses Python 3.9 or later,
the standard library, and a C++17 compiler with `__builtin_popcount`
such as Clang or GCC. It builds [cycles.cpp](cycles.cpp) in a temporary
directory. Default parallelism is five processes, adjustable with
`--workers`. No numerical packages are needed. A five-worker replay with
concurrent jobs took 53 seconds elapsed and 123 CPU seconds.

