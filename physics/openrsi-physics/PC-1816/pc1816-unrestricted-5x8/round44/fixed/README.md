# Fixed Alice — reconstructing and characterizing the optimum

**Theorem.** Fix the five signed Fourier projective measurements of
Cabello on Alice's qutrit. Let Bob have nine inputs and use arbitrary
finite POVMs on his qutrit. If no deterministic response is supported
by the resulting correlations, then the shared state is pure and
maximally entangled. After a common change of Bob's coordinates,
reordering inputs and outcomes, deleting null outcomes and merging
outcomes proportional to the same projector, Bob uses precisely the
nine Cabello bases.

The earlier [variable-state proof](../../../pc1816-variable-state/PROOF.md)
established the minimum of nine. Here the new step is **uniqueness at
nine**, even when the state and Bob's original outcomes are unrestricted.
The hypothesis fixes Alice's five projective measurements. This does
not classify arbitrary $5\times9$ games or all five-input Alice devices.

## Replay

Run from this directory with standard-library Python 3.9 or later.

```sh
python3 -B generate.py
python3 -B verify.py
```

[generate.py](generate.py) starts with Alice's directions alone. It uses
no target joint support, private words, Bob geometry or coefficients from
the proof. [verify.py](verify.py) regenerates and checks the construction,
identifies the resulting bases by their coordinate and phase data, then
verifies the finite steps of the all-state theorem from
[mixtures.json](mixtures.json). The continuous arguments are given below.

## Incidence construction

Use Alice's conjugated rays, in the order of the coordinate basis,
the Fourier basis, and the three Fourier bases obtained by flipping
coordinate 2, 1, or 0, in that order. These are the vectors on Bob's
side of a standard maximally entangled strategy. The Fourier columns
are proportional to $(1,\omega,\omega^2)$, $(1,1,1)$ and
$(1,\omega^2,\omega)$ with $\omega=(-1+i\sqrt 3)/2$.

For a general fixed list of nonzero rays in $\mathbb C^3$, a single
candidate conditional ray can have exactly the following kinds of zero
sets against the list.

1. The empty set. Along $(1,t,t^2)$ each listed ray forbids at most two
   parameter values.
2. One direction, including all repeated slots on that direction. In its
   perpendicular plane choose independent $u,v$. Each different listed
   ray forbids at most one value along $u+tv$.
3. At least two distinct directions. Their common perpendicular is one
   line, obtained by the conjugated cross product. Collect every listed
   ray perpendicular to that line, preserving all repeated incidences.

The first two arguments give finite bounds for finding witnesses with
integer $t$. Case 3 requires just the pairs of distinct directions, even
if several pairs yield the same signature. For input coordinates in
$\mathbb Q(i\sqrt3)$ a common denominator per ray can be cleared. Each
coordinate is encoded as the integer pair $[a,b]$ for $a+b i\sqrt3$.
`signatures(flat)` returns a dictionary of bit masks and witness rays,
with the least significant bit referring to the first slot.

`--alice PATH` accepts a JSON array of settings of such rays in the
conjugated convention. `--signatures PATH` exports the individual
column possibilities for any setting sizes, without requiring
orthogonal frames. This catalogue alone makes no claim about joint
realizability or completeness of a collection of columns.
`--witness PATH` writes projective winning directions in Round 43
physical-Alice and conditional-Bob convention if the library covers.
The projective search requires orthogonal triples. Its weights are the
reciprocals of squared norms for Alice and one third of those
reciprocals for the conditional Bob rays.

For the 15 Alice rays the construction gives 85 signatures. The counts
by number of zero incidences are $1,15,51,18$ at sizes $0,1,2,3$.
There are 69 lines of the third kind. For each orthogonal pair of
these lines complete the basis by a further cross product. This
produces 158 distinct unordered bases, 14 with all three rays of the
third kind. A set-cover search branches on an uncovered Alice word and
tries each setting excluding that word. Among the 158 bases only nine
exclude any words at all. These nine cover all 243 words. Each excludes
50 words including eight exclusive to that input. Thus all nine are
needed within this library. The checker identifies the nine as
$$
 \{e_k,\ e_i+p e_j,\ e_i-p e_j\},
 \qquad i<j,\quad k=3-i-j,\quad p\in\{1,\omega,\omega^2\},
$$
where vectors denote directions. The next argument removes the library
and state restrictions from the optimality and uniqueness test.

## Every optimal setting must exclude eight private words

Use $a$ for a conjugated Alice ray. For a physical Bob effect $E$ let
$B_E$ be the transpose of the unnormalized conditional matrix on Alice.
For any shared two-qutrit density operator this is positive semidefinite
and the conditional matrices of each input sum to the same trace-one
matrix $G=\rho_A^\mathsf{T}$. A zero joint probability means the range
of $B_E$ lies in $a^\perp$. An input excludes an Alice word if each
conditional effect annihilates at least one selected ray. If a word is
never excluded, choosing a compatible answer at each Bob input gives a
deterministic response.

Call the 72 exclusive words of the constructed cover *private*. A
nonzero vector in the range of a conditional effect for an input
excluding a nonempty set of words must hit every such word. By the
incidence classification it lies either on one of the 69 lines, or
in a perpendicular plane of an Alice ray common to every word.
The zero-free signature is impossible. This gives 84 types, with
whole complex planes retained for the single-direction cases.

For each of 36 individual words the certificate supplies a Hermitian
$H$ nonpositive on all five of its perpendicular planes. As that word
must be excluded somewhere, $\mathrm{tr}(HG)\le0$. Every nonnegative
mixture $D$ of these cuts has the same property. If $D$ is strictly
positive on all types eligible for a target, summing over nonzero
conditional effects would give $\mathrm{tr}(DG)>0$. This proves the
target impossible at **every** viable shared marginal.

The first 36 cuts, 15 seed mixtures and indexing permutations in
[mixtures.json](mixtures.json) come from the prior
[short certificate](../../../pc1816-variable-state/certificates/short.json).
The 22 extra mixtures were found by maximizing the minimum normalized
expectation over eligible lines using convex combinations of the
singleton cuts. Plane tests used additional vectors when a compression
failed. The coefficients were rounded to nonnegative integers. Only
the exact checks are used in the proof. A matrix is encoded by three
diagonal entries and the upper off-diagonal entries in order 01, 02,
12, each off-diagonal an integer pair as above. Each mixture is a list
of zero-based cut indices and positive integer multipliers. The
permutations expand each seed by reindexing its coefficients. No
symmetry hypothesis is needed because every resulting form is checked.
On a plane spanned by $u,v$ the checker uses the two diagonal values
and the determinant of the Hermitian compression. Strict positivity is
tested directly, with no floating-point threshold.

Start with all 84 types. Process the private words one at a time, either
skipping a word or intersecting the current set with its eligible types.
Discard a set whenever one mixture is positive on all its types. Every
subset of a discarded set has the same obstruction. Merge duplicate
intersections. For a retained set of types, compute its closure, namely
all private words that admit every type in that set. Any actual target
is contained in the closure of its intersection, so the largest closure
bounds the number of private words any input can exclude.

| Mixtures | Largest closure | Eight-word closures |
|---|---:|---:|
| Original 1,836 forms | 8 | 4,212 |
| With 2,880 additional forms | 8 | 27 |

With nine inputs covering 72 private words, equality forces disjoint
blocks of eight. The actual blocks therefore equal their closures.

## The equality case

None of the 27 surviving blocks allows an entire plane. Nine blocks
have exactly the lines of one of the nine recovered bases. The other
18 allow six lines each. Branching on the first uncovered private word,
the checker finds exactly four partitions into nine allowed blocks.
Their counts of recovered bases are $3,3,3,9$.

Each partition contains at least one recovered basis for each of the
three coordinate axes. In a recovered block every nonzero conditional
effect has its range contained in the union of three lines and thus
in a single line. A complex subspace of dimension at least two cannot
lie in a finite union of lines. The common sum $G$ is therefore diagonal
in each of these bases. Their axis columns make all three coordinate
axes eigenvectors. Their two-component columns force equality of the
corresponding diagonal entries for every coordinate pair. Consequently
$G=I/3$.

For each of the other 18 blocks the checker finds an axis $e$ and a
nonzero $q\perp e$, by projecting one eligible line into $e^\perp$,
such that all six eligible vectors $u$ satisfy
$$
 2|e^*u|^2\|q\|^2\ \ge\ 3|q^*u|^2 .
$$
Summing outer products with their nonnegative weights gives
$2(e^*Ge)\|q\|^2\ge3 q^*Gq$, impossible for $G=I/3$.
This leaves just the nine recovered blocks. Each block has total
conditional matrix $I/3$, with total weight $1/3$ on each unit
projector, permitting proportional splits.

## Recovering the physical state and POVMs

Every unit vector in the support of the original density matrix can
occur with positive weight in some pure-state decomposition. Indeed a
sufficiently small positive multiple of its projector can be subtracted
while preserving positivity. All zeros of the original probabilities
remain zeros on that component. Its support still admits no deterministic
response, so the preceding argument forces its reduced state to be
$I/3$. Every nonzero vector in the support must therefore have a
nonsingular $3\times3$ coefficient matrix. If the support contained
two linearly independent vectors with coefficient matrices $X,Y$,
then $\det(X+tY)$ would be cubic with nonzero leading term and a
complex root. At that root the nonzero vector would have a singular
coefficient matrix, a contradiction.

The state is pure and maximally entangled. A unitary on Bob alone
brings it to the standard maximally entangled pair while fixing Alice.
In those coordinates $B_E=E/3$. The conditional uniqueness above
therefore gives the claimed physical measurements, including exactly
the stated freedom to split outcomes, add zero effects and relabel.
