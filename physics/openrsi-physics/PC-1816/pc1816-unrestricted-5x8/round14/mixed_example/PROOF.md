# Three mixed-word orbits exclude a region that passes the nine-word test

On the positive phase sheet let $t=(1/4,3/10,1/4,3/4)$. Throughout the closed half-angle box of half-width $1/150$ about $t$, the three words below and their five cyclic shifts rule out every shared state, for any number of Bob settings. On the larger box of half-width $1/30$, three explicit cyclic measurement constructions at $I/3$ cover all nine constant-column words. [Exact verifier](verify_mixed.py) · [All-state rectangle](regions.json)

## Three cyclic POVMs cover the nine constant-column words

Fix a column $u=U_{:j}$. If its three entry magnitudes satisfy the strict triangle inequalities, choose phases so that a flat unit vector $v$ satisfies $v^*u=0$. The five vectors $D^k v$, $0\le k<5$, each annihilate the selected column in one of the five phase bases. Their projectors average to $I/3$ because $v$ is flat and the three eigenvalues of $D$ are distinct fifth roots. These five steered effects, each with weight $1/5$, give a POVM at maximal entanglement. Its physical Bob effects are the transposed projectors with weight $3/5$. For fixed $j$, this one measurement covers all three choices of the coordinate outcome in $(i,j,j,j,j,j)$. Using one such POVM per column covers all nine words.

The phases can be obtained directly from the lengths $l_i=|u_i|$. Take $z_0=1$, $z_1=c+i\sqrt{1-c^2}$ with $c=(l_2^2-l_0^2-l_1^2)/(2l_0l_1)$, and $z_2=-(l_0+l_1z_1)/l_2$. The strict inequalities guarantee $|c|<1$, all three $l_i>0$ and $|z_2|=1$. Then $v_i=(u_i/l_i)\overline{z_i}/\sqrt3$ is the required flat vector.

For $a_i=|u_i|^2$ with $\sum a_i=1$, the strict triangle condition is $1-2\sum_i a_i^2>0$ by Heron’s identity. At $t$ the exact values for columns 0, 1 and 2 are
$$
\frac{189305122839557039}{984685091953626001},\qquad
\frac{150758059288575599}{984685091953626001},\qquad
\frac{2119825563119}{11789670764881}.
$$
For the box, put $z=u\otimes u$ and let $P$ project onto the three vectors $e_i\otimes e_i$. The Heron expression is $1-2z^*Pz$. The CKM derivative bounds $\|u'\|\le2$ and $\|u''\|\le8$ imply $\|z'\|\le4$ and $\|z''\|\le24$ in each half-angle coordinate. Every pure second derivative of the Heron expression has magnitude at most 160. Multilinear interpolation bounds the error from the corner values by $20\sum_j(b_j-a_j)^2$. The verifier proves positivity on the full $1/30$ box by recursive subdivision, with rational arithmetic at all 436 terminal subcells.

## Three mixed-word constraints rule out every state

| Word, with the coordinate outcome first | Diagonal of its Hermitian form |
|---|---|
| $(1,0,0,2,2,1)$ | $(3861,-8512,3050)$ |
| $(2,0,0,2,2,1)$ | $(4522,904,-5523)$ |
| $(0,0,1,2,1,1)$ | $(-9718,8059,1057)$ |

The verifier includes the Gaussian-integer off-diagonal entries and checks each form $H$ on the six perpendicular planes of its word. Joint viability of all five cyclic shifts would imply $\operatorname{tr}(D^kHD^{-k}G)\ge0$ for each $k$ and the same density matrix $G$. Averaging removes the off-diagonal entries. Thus each listed diagonal gives a nonnegative inner product with $(G_{00},G_{11},G_{22})$. At $t$, multiplying the three diagonals by $4,3,3$ and summing gives $-(144,7159,1198)$, which has strictly negative inner product with every probability diagonal.

On the $1/150$ box add $223I,276I,306I$ to the respective forms. The adjusted forms remain positive on the six planes of their words throughout the box. The verifier divides each parameter interval into four equal parts and checks the full two-dimensional compressions at the resulting grid nodes with the uniform interpolation error for a moving orthonormal frame. Multipliers $115,98,100$ now give the negative diagonal $-(1336,1095,1511)$. This excludes every trace-one marginal. [Compression and interpolation proof](../obstructions/PROOF.md)

Run `python3 -B verify_mixed.py` in this directory to check both boxes, both diagonal identities, and the exported rectangle.
