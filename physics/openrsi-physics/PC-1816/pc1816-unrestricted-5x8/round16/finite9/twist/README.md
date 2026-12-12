# Two full-rank twisted five-by-six models over the nine-element field

The identity-pairing obstruction changes when the finite-field state matrix varies. Two invertible twists yield $5\times6$ finite orthogonality covers. One of the twists has finite squared norm one. These are finite support patterns offered for complex lift testing. [Reconstruction and word checks](verify.py)

Work in $\mathbb F_3[i]$ with $i^2=-1$. Write $4=1+i$ and $7=1+2i$ in the field encoding. Keep Alice's standard Hermitian orthogonal bases. Enumerate Bob's image bases using a nondegenerate Hermitian form $K$, retaining the ordered list of unordered triples of $K$-nonisotropic rays that are pairwise $K$-orthogonal. The Alice-to-Bob incidence between a ray $a$ and an image direction $d$ is always the ordinary Hermitian condition $a^*d=0$. Alice and Bob images are each sorted using the convention of the [identity census](../README.md).

The checker constructs $T$ by normalizing the columns of the first **selected** Bob image basis in the $K$ norm. Then $T^*KT=I$, so $T$ is invertible and the physical Bob basis directions in finite-field coordinates are $b=T^{-1}d$. Each triple is orthogonal in the usual Hermitian form, and its crossed amplitudes are $a^*Tb$. The field squared norm of the shared tensor is $\operatorname{tr}(T^*T)$. It is computed directly as the sum of the ordinary squared norms of the three columns.

| Finite squared tensor norm | Entries $K_{01},K_{02},K_{12}$ | Alice basis IDs | Bob image basis IDs | Zeros |
|---:|---|---|---|---:|
| 0 | $1,1,1$ | 0, 1, 2, 45, 55 | 0, 6, 11, 15, 27, 28 | 41 |
| 1 | $1,1,1+i$ | 0, 1, 6, 26, 33 | 2, 13, 14, 15, 27, 36 | 45 |

Both forms have zero diagonal, and the lower triangle is the Hermitian conjugate of the upper triangle. For the normalized example the three encoded columns of $T$ are $(0,4,4),(1,2,2),(1,6,3)$. In the norm-zero case all six masks cover 243 words in union and have sizes $27,27,27,45,115,120$. In the norm-one case their sizes are $33,35,57,66,114,84$, again covering all 243. Zero quadruples are ordered as Alice setting, Alice outcome, Bob setting, Bob outcome, all zero-based. [Norm-zero forbidden entries](zeros.json) · [Norm-one forbidden entries](normalized_zeros.json)

To find candidates, the search formed the 63-bit set of eligible Bob image bases for each Alice word and discarded any five-tuple with an empty option set. A hitting-set search then branched on a word with few remaining options. Singleton word options force their Bob settings. The certificates specify the resulting bases so replay needs no search heuristic.

From the round directory, run `python3 -B finite9/twist/verify.py`. The verifier regenerates both Hermitian geometries, reconstructs each twist, rechecks the exact forbidden entries, and enumerates all words and Bob outcomes.
