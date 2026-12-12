# Exact identity-state census over the nine-element field

Every set of at most eight Alice bases in the standard Hermitian plane over $\mathbb F_9$ has a word that survives **all 63** projective Bob bases at the identity pairing. Thus an identity-pairing projective zero-cover in this plane requires at least nine settings on each side. For nine Alice settings, exactly **21,546** sets admit a cover by the full Bob pool. One explicit set needs exactly 48 Bob bases. [Census receipt](census.json)

## Geometry and quantifiers

Write $\mathbb F_9=\mathbb F_3[i]$ with $i^2=-1$ and Hermitian conjugation $i\mapsto-i$. A ray is represented by its unique vector whose first nonzero entry is 1. We retain rays with nonzero Hermitian norm and enumerate every unordered triple of pairwise orthogonal retained rays. This produces 63 rays and 63 bases. Number rays in lexicographic coordinate order using labels $a+3b$ for $a+bi$, where $a,b\in\{0,1,2\}$. Order bases lexicographically by their increasing ray IDs. For the identity-entangled amplitude, Alice coordinates can be taken conjugated from the outset because conjugation permutes the full basis set.

Choose one ray for each Alice setting. A Bob setting excludes that word iff each of its three rays is perpendicular to at least one selected ray. A surviving word therefore permits a deterministic compatible answer at every Bob setting. If a repeated setting is allowed, its answer may be copied from the original. Fewer than eight distinct settings can be extended to eight and use the restriction of the surviving word. Hermitian symmetry exchanges the parties.

These conclusions concern homogeneous incidences. In characteristic three the unnormalized identity-entangled tensor has squared norm $3=0$. The census does not assign quantum probabilities to finite-field amplitudes. A characteristic-zero identity-pairing projective game whose two basis families reduce nondegenerately into this finite plane would nevertheless have to pass this zero-cover test. Extra zeros can help the reduced cover. The calculation allows arbitrary coordinate height within that good-reduction class.

## Enumeration

For each Alice ray, store three 63-bit masks. Bit $j$ in mask $k$ says that Bob ray $k$ in basis $j$ is perpendicular to this ray. OR each of the three masks over a word and take their AND. A zero result is a surviving word. If the AND is already nonzero on a prefix, that entire branch consists of words excluded by some Bob basis.

Every basis can be reached by a unitary image of the coordinate basis. Each of its three nonisotropic rays can be scaled to norm one, since the two possible nonzero norms $1,2$ both occur among field scalars. The normalized columns then form a unitary matrix. Fix the coordinate basis as anchor. Its 192 implemented symmetries use permutations, phases of norm one modulo a scalar, and conjugation. The executable verifies that these actions fix the anchor, permute the 63 bases, and form a group under composition. [Census implementation](census.cpp)

For a set in increasing order, keep only those whose first four basis IDs (anchor plus three others) form a lexicographically least prefix under this group. Every orbit contains a tested set. Otherwise the least whole set would have a prefix that could be reduced, and adding more image IDs can only reduce the first four sorted order statistics. After finding a viable set, insert all its anchor-group images into a set to count each viable anchored tuple once. Double counting distinguished bases gives the total number of viable unanchored tuples as $63N/m$, where $N$ is the anchored viable count.

| Alice settings | All unordered sets | Anchored sets | Tested after prefix filter | Viable anchored | Viable in full plane |
|---:|---:|---:|---:|---:|---:|
| 5 | 7,028,847 | 557,845 | 6,852 | 0 | 0 |
| 6 | 67,945,521 | 6,471,002 | 104,429 | 0 | 0 |
| 7 | 553,270,671 | 61,474,519 | 1,206,166 | 0 | 0 |
| 8 | 3,872,894,697 | 491,796,152 | 11,343,324 | 0 | 0 |
| 9 | 23,667,689,815 | 3,381,098,545 | 90,456,201 | 3,078 | 21,546 |

Direct anchored enumeration without the prefix filter independently returned the same viable counts at all five sizes. The nine-setting set with IDs $0,6,8,11,13,15,17,19,21$ covers every word when the specified 48 Bob bases are used. Forty-four Bob bases are forced by words excluded in exactly one basis. Trying all triples among the remaining 19 proves that 47 Bob bases never suffice at this Alice set. A separate stock-Python implementation verifies the control by direct enumeration of all $3^9$ words. [Exact boundary check](verify.py)

## Replay

Run `python3 -B verify.py` in this directory. The script compiles the census with a C++17 compiler, compares every count to the receipt and verifies the 9-by-48 control over the reconstructed field. It uses the Python standard library and takes about five seconds on the development machine.
