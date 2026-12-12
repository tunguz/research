# Cyclic projective configurations over the 25-element field

A pure orbit consists of one Alice basis and its images under a single linear projective unitary of order $m$, with all $m$ bases distinct. We enumerated every such orbit for $m=5,6,7$ among bases of nonisotropic rays of the standard three-dimensional Hermitian space over $\mathbb F_{25}$. Bob may use any of its 1,750 orthogonal bases. The pairing is the identity.

| Alice settings | Projective elements of that order | Distinct Alice sets | Unitary equivalence classes | Bob budget | Classes with a cover |
|---:|---:|---:|---:|---:|---:|
| 5 | 15,624 | 1,351,350 | 24 | 8 | 1 |
| 6 | 32,550 | 4,247,250 | 78 | 7 | 0 |
| 7 | 36,000 | 1,468,500 | 34 | 6 | 0 |

The one positive class already covers all 243 words with six Bob bases. One representative has Alice basis IDs **0, 30, 154, 384, 515**, with Bob IDs **5, 2, 59, 266, 188, 155**. Each Bob basis covers 99 words. Exhaustion gives a minimum of exactly six. The five minimal covers of size six on this representative form one orbit under the semilinear stabilizer of Alice's bases. [Finite cover and counts](covers.json)

## Why the list is exhaustive

The coordinate basis can be sent to any Hermitian basis by a unitary. Every nonisotropic ray can be scaled to norm one. Its six unit representatives differ by unit scalars. The columns of a unitary are an ordered such basis. Fixing the phase of its first column removes the common scalar, leaving exactly $1750\cdot 6\cdot 6^2=378000$ projective unitaries. The C++ checker generates them directly, multiplies matrices over the finite field and identifies the first power that is scalar. For an element of one of the three target orders, it takes the orbit of the coordinate basis and keeps sets of full size. Transitivity ensures that every desired orbit can be represented in this anchored list. [Group enumeration](orbits.cpp) · [Field operations and basis construction](../control25/verify.py)

The stabilizer of the coordinate basis consists of 216 monomial projective unitaries. The checker acts on each anchored set by all 216 and removes its images, checking disjointness and completeness. Full unitary equivalence agrees with anchored equivalence here. Given a map between two sets that moves the anchor, a power of the target set's cyclic generator returns its image to the anchor. Counting incidences between a set and any of its members then gives the count of distinct unordered sets of bases as $1750$ times the anchored count divided by $m$.

For each orbit representative, a word yields the bit mask of all Bob bases that exclude it. A cover must hit every mask. The exact search branches on all entries of a required mask and prunes when disjoint masks already exceed the remaining budget. A zero mask certifies impossibility with any number of Bob bases. [Orbit decisions and witnesses](results.json) · [Replay](verify.py)

## All small covers of the positive class

For the one surviving Alice representative, remove duplicate masks and supersets of other masks. Hitting the remaining masks is equivalent to hitting all 243. Branch on an uncovered mask, forbidding previously tried alternatives in later siblings. At a complete cover, retain it exactly when each chosen Bob basis has a word requiring that basis within the chosen list. This enumerates every inclusion-minimal cover through size eight.

| Bob settings | Minimal covers on the representative | Semilinear stabilizer classes |
|---:|---:|---:|
| 6 | 5 | 1 |
| 7 | 490 | 18 |
| 8 | 8,660 | 226 |

The stabilizer search enumerates every unitary or antiunitary sending the coordinate basis to one of the five Alice bases, then retains those preserving the whole Alice set. Its outcome permutations preserve orthogonality, so they preserve the associated zero patterns up to relabelling. This gives 245 full zero patterns to test for quantum realizability. Run `python3 -B verify.py` and `python3 -B covers.py` in this directory. [Cover enumerator](covers.py) · [Quantum loss bounds](../bell/PROOF.md)

These counts concern linear cyclic orbits at the stated prime. In characteristic five, order-five elements can be unipotent. In particular, the complex diagonal generator of the earlier order-five family reduces to the identity in these coordinates.
