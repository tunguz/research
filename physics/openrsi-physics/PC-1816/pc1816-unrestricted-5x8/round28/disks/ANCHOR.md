# A spectral envelope when a repeated ray is a marginal eigenray

Assume $Gv$ is proportional to $v$ and scale that eigenvalue to one. Let $0<a\le b$ be the eigenvalues of the compression of $G$ to $(u,w)$. The eigenvectors in that plane and all four companion bases may be arbitrary. Write $D=ab$ and $q=D/4$.

**If $D<2$, $qb<1$, and**
$$
                    (1-qb)(1-qb^2)>Dq ,
$$
**a deterministic Alice word survives.** This rules out a perfect nonclassical strategy with any finite fifth Alice POVM and any finite collection of Bob POVMs. The same statement holds with the anchors exchanged.

For instance, the following closed upper bounds on $(a,b)$ suffice. Every row extends down to arbitrary positive eigenvalues subject to $a\le b$.

| Upper bound on $a$ | Upper bound on $b$ |
|---:|---:|
| $28/25$ | $28/25$ |
| $1$ | $6/5$ |
| $9/10$ | $5/4$ |
| $3/4$ | $7/5$ |
| $2/3$ | $3/2$ |
| $1/2$ | $7/4$ |
| $3/8$ | $2$ |
| $1/5$ | $5/2$ |

In particular, if the middle eigenvalue belongs to a repeated ray, a viable strategy requires the largest eigenvalue to exceed $6/5$ times the middle one, irrespective of how small the least eigenvalue is. The first row also covers repeated rays carrying a least eigenvalue when the two other eigenvalues lie in its stated range.

## A word in the clean plane

Write $z=G_{ww}$ and $m=(G^2)_{ww}$. The eigenray hypothesis gives $G_{vw}=(G^2)_{vw}=0$, $G_{vv}=(G^2)_{vv}=1$. Thus $0<z\le b$, $0<m\le b^2$. On $(v,w)$ take the form with diagonal $(-1,B)$ and off-diagonal $\zeta$, extended by zero on $u$. The [planar trace test](PROOF.md) summed over the fifth POVM requires
$$
          (1-Bz)(1-Bm)\le D(B+|\zeta|^2)
          \quad\hbox{if }Bz<1
$$
whenever its four old perpendiculars are nonnegative.

Take $P$ slightly below $1/D$. Since $D<2$ one can keep $P\ge1/2$. The two-slope alternative supplies one of two admissible choices: either $B=0$ and $|\zeta|^2=P$, or $B=1/(4P)$ and $\zeta=0$. This geometric alternative is independent of the state. It selects $v$ from its two bases and a companion from each basis through $u$. [Proof of the two-slope alternative](../../round27/planar/PROOF.md)

The first choice would imply $1\le DP$, a contradiction. For the second, $B\to q$ as $P\uparrow1/D$. Both factors on the left of the asserted strict criterion are positive. By continuity we can choose the same $P$ with $Bb<1$, $Bb^2<1$ and $(1-Bb)(1-Bb^2)>DB$. This contradicts the necessary inequality for any values of $z,m$ in their bounds. For the rational rows the displayed factors decrease and $Dq$ increases as either eigenvalue increases, so it suffices to check the two upper endpoints together. [Exact verifier](verify.py)
