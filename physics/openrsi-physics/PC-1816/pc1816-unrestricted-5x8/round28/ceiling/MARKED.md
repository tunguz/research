# A marked fifth direction near either repeated ray

Suppose a nonzero effect of the fifth POVM has a unit vector $f$ in its support at projector distance $\eta\le 1/140$ from either repeated ray $u$. Then every shared state is excluded. All four companion bases and all other fifth effects are free. This includes a marked ray with arbitrarily small weight and a marked effect of rank two or three. With five projective bases an earlier certificate gave radius $1/20000$, also allowing simultaneous perturbations of the old bases. Here the first four bases have the stated exact repeated rays. [Earlier neighbourhood](../../round22/endpoint/FIFTH.md)

Refine the marked effect to include $ff^*$ with positive weight, which is possible because $f$ belongs to its support. For any old word admitting a Hermitian witness $H$ nonnegative on its four perpendiculars, a viable marginal has $G=E+F$ with $\operatorname{tr}(HE)\ge0$, $0\preceq F\preceq G$ and $Ff=0$. Put $L=59/100$ and $l=1/20$. The spectral theorems give $\|F\|\le L$, $G_{uu}>l$ and $G_{ww}<L$. If $H$ has just one negative eigenvalue and its compression to $f^\perp$ is bounded below by $-sI$, then $\operatorname{tr}(HG)\ge-Ls$. Indeed only one negative eigenvector of that compression can contribute, and its expectation of $F$ is at most $L$. [Upper bound](PROOF.md) · [Lower bound](../anchor/SPECTRUM.md)

For the zero-diagonal $J$ supported on $(u,w)$ with unit-modulus coupling, some old word has nonnegative perpendiculars for every phase. For a unit vector $h\perp f$, $|h_u|\le\eta$ gives $h^*Jh\ge-2\eta$. Choose the phase opposite to $G_{uw}$. Thus $|G_{uw}|\le L\eta$.

Now use $H$ on $(u,w)$ with diagonal $(-1,b)$, $b=1/25$, and coupling of magnitude $s=5/2$. There is a phase making one old word admissible. Select $u$ in its two bases. For each remaining qubit pair orient its Bloch axis toward $w$, with axial component $c\in[0,1]$. At least one companion has nonnegative expectation if
$$
 |(1+b)c+2s\sqrt{1-c^2}\cos(\theta-\phi)|\ge1-b.
$$
Its mate is the old selection. For $(1+b)c\ge1-b$ a half-circle of phases suffices. Otherwise the forbidden phases have length at most $\pi$. Indeed, with $A=(1-b-(1+b)c)/(2s\sqrt{1-c^2})$ and $B=(1-b+(1+b)c)/(2s\sqrt{1-c^2})$, one has $A^2+B^2\le1$. The worst case is $c=(1-b)/(1+b)$, where the inequality reduces to $4bs^2\ge(1-b^2)^2$. The forbidden length is $2(\arcsin A+\arcsin B)\le\pi$. Two forbidden open sets of length at most $\pi$ cannot cover the circle, since any overlap has positive length, and two disjoint nonempty open sets cannot cover a connected circle.

For $h\perp f$ of unit norm, completing the square in $|h_w|$ gives $h^*Hh\ge-(1+s^2/b)\eta^2$. The old word for the chosen phase thus requires
$$
 l < bL+2s L\eta+ L(1+s^2/b)\eta^2 .
$$
At $\eta=1/140$ the right side is strictly less than $1/20$, and it decreases as $\eta$ decreases. Exchanging the two repeated rays proves the other case. [Exact constants](marked.py)
