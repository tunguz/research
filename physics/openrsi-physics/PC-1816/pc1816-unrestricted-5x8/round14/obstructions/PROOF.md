# Eight incompatible words throughout each of 1,491 boxes

For every unitary in each listed box and every shared qutrit marginal, seven finite complex Bob POVMs cannot cover all 729 Alice words. Each box has eight explicit words and 28 independently certified incompatibilities. The 1,491 boxes have pairwise disjoint interiors and cover exactly $2553/67108864$ of the signed complex chart, or 0.00380427%. All 1,491 had round-thirteen ancestors that survived the arbitrary-state test. For 1,490 boxes the ancestor also survived the maximally entangled test. Intersection with the other round-fourteen certificates is accounted for in the [round report](../README.md). [Rational rectangles](regions.json) · [Integer certificates](certificates.json.gz)

| Subdivision depth | Boxes |
|---:|---:|
| 22 | 5 |
| 24 | 1,190 |
| 26 | 256 |
| 28 | 40 |

## All-state incompatibility

A word selects one ray from each of the six bases. A steered measurement that excludes this word decomposes its marginal $G$ into positive effects supported on the six selected perpendicular planes. A Hermitian form $C_w$ positive on all six planes therefore satisfies $\operatorname{tr}(C_w G)\geq 0$ in any putative game that covers every word. The integer forms and their individual words are stored per box.

For two target words, any steered rank-one direction excluding both lies in the perpendicular plane of a shared slot or in the intersection of two perpendicular planes from different selected slots. For each target pair the verifier constructs $H=-\sum_w n_w C_w$ with strictly positive integer multipliers. On each shared plane, the compression of $H$ is positive definite. For each mixed pair of selected rays $u,v$, the proof checks strict positivity on the unnormalized perpendicular $\overline{u\times v}$. A successful line test also proves that $u$ and $v$ remain distinct throughout the box. Alternatively, a positive-definite compression on the whole of $u^\perp$ or $v^\perp$ covers their entire potential intersection, including a ray coincidence. Thus a common Bob measurement for the two target words would give $\operatorname{tr}(HG)>0$. This contradicts the inequalities on $G$ obtained from the individual words.

Every pair among the eight different target words satisfies this argument. Word indices use lexicographic ternary order with the coordinate basis first. Neither Schmidt coefficients nor the number or ranks of effects in the finite Bob POVMs enter the proof.

## Verifying a box from its corners

On either signed chart each half-angle enters a single factor of the CKM unitary. Along any one half-angle coordinate, a normalized moving column $r$ has $\lVert r'\rVert\le2$ and $\lVert r''\rVert\le8$. The same bounds hold for any fixed unit combination of columns of that basis. The fixed phase translates $D^k$ preserve these inequalities. Writing $d=\sum_j(b_j-a_j)^2/8$ for the parameter box, multilinear interpolation through its sixteen corners bounds the error of a scalar function $f$ by $d\max_j\sup|\partial_{jj}f|$. [Derivative and interpolation proof](../../round13/order5_h51/fourier/PROOF.md)

For a moving ray, use the other two columns $u,v$ of its basis as an orthonormal frame for its perpendicular plane. For fixed complex $x,y$ with $|x|^2+|y|^2=1$, apply interpolation to $f=(xu+yv)^*H(xu+yv)$. Its scalar error is bounded by $24d\lVert H-\operatorname{tr}(H)I/3\rVert_F$, since an identity term contributes a constant on unit vectors. At each corner the verifier certifies that the full $2\times2$ compression exceeds this error times the identity. Evaluations on $u,v,u+v,u+iv$ determine both diagonal entries and the real and imaginary parts of the off-diagonal entry. Lower bounds on both diagonals and a strictly positive determinant check all complex $x,y$ simultaneously. This argument avoids differentiating the minimum eigenvalue at a repeated eigenvalue.

For a mixed line, put $z=\overline{u\times v}$. Then $\lVert z\rVert\le1$, $\lVert z'\rVert\le4$ and $\lVert z''\rVert\le24$. Its unnormalized quadratic form $z^*Hz$ has interpolation error at most $80d\lVert H\rVert_F$. Plane and line tests use outward-rounded integer intervals at $2^{-100}$ precision for corner coordinates, and integer ceilings on the Frobenius norms.

## Discovery and replay

The search reused the directions of single-word cuts in earlier point certificates. On a new parameter cell it reselected each cut word by maximizing its worst compressed eigenvalue across the corners. It then shifted the diagonal of the cut by a scalar and fitted positive mixtures by linear programming. The search selected eight words for which all 28 mixtures passed, and tried the same traceless forms in neighbouring cells while reselecting the words and scalar shifts. Thirteen round-thirteen configurations supplied the training references. All geometric inequalities are checked afresh on each rectangle. [Earlier pointwise certificates](../../round13/order5_h51/boxes/PROOF.md)

The following command, run in this directory, replays the 41,748 pair certificates, reconciles the rational regions, checks dyadic disjointness, and classifies each round-thirteen ancestor. Python 3.9 or later is sufficient. The optional environment variable `R14_CLIQUE_JOBS` controls parallelism.

```sh
python3 -B verify.py
```

The optional discovery program uses NumPy and SciPy. For example, the following command fits a new certificate on the depth-22 box containing scan row 236 and verifies it before writing the file.

```sh
python3 -B discover.py 236 22 /tmp/h51-236-clique.json
```
