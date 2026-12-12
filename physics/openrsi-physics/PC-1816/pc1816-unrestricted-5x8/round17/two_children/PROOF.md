# Two parent bases with four children

**Theorem.** At maximal entanglement, every complex qutrit realization of Alice's shared-ray types 27 and 31 at $6\times7$ admits a deterministic classical response for any finite collection of Bob POVMs. These types account for 423,880 and 1,489,081 projective skeletons respectively in the [Round 11 census](../../round12/shared_ray_exclusions/aa_sharing_census_r11.json).

## The selection on the two parent bases

Write the two parent bases as $\{s,p_1,q_1\}$ and $\{s,p_2,q_2\}$. All four rays other than $s$ lie in $W=s^\perp$. In the census their labels before orientation are $\{0,1,2\}$ and $\{0,3,4\}$, with $s=0$. The four other bases, or children, contain the following rays.

| Type | Child attachment rays | Choice of $p_1$ |
|---|---|---|
| 27 | $1,2,3,4$ | either $1$ or $2$ |
| 31 | $1,2,2,3$ | $2$ |

Choose $p_2$ from the second parent to maximize $d=|\langle p_1,p_2\rangle|$. Since $p_2,q_2$ form an orthonormal basis of $W$, $d^2\ge 1/2$. The parent bases are distinct, so $d<1$. Each parent and each child incident to a selected $p_i$ may choose that ray. There is at most one uncovered child through each $q_i$. Its other outcomes form a basis of $\operatorname{span}(p_i,s)$. For convenience, if a child is absent we may impose an arbitrary additional orthonormal pair in that plane.

## A Hermitian form nonnegative on the selected word

Let $P_i$ be the rank-one projector onto $p_i$. On $W$, define
$$
D=\frac{P_1+P_2-(1+d^2)I}{d}.
$$
The expectations on both $p_i$ are zero. The eigenvalues of $P_1+P_2$ are $1\pm d$ by its trace and determinant, so $D$ has eigenvalues $-d\pm 1$. Work in $W\oplus\mathbb C s$ and set
$$
K=\begin{pmatrix}D&h\\h^*&-C\end{pmatrix},
\qquad C=2d(1-d^2)>0.
$$

In child plane $\operatorname{span}(p_i,s)$ write the orthogonal outcomes, up to normalization and phases, as $(1,z_i e^{i\phi_i})$ and $(z_i,-e^{i\phi_i})$ with $z_i>0$. Coordinate pairs already contain $p_i$ and may be replaced by an arbitrary auxiliary pair with $z_i=1$. Define the real functional
$$
L_i(h)=\Re(e^{i\phi_i}\langle p_i,h\rangle).
$$
The two unnormalized expectations are $-Cz_i^2+2z_iL_i(h)$ and $-C-2z_i L_i(h)$. Hence either of the two endpoint values
$$
a_i=-\frac{C}{2z_i},\qquad b_i=\frac{Cz_i}{2}
$$
provides a ray of zero expectation. Their product is $-C^2/4$, independently of the rotation.

Regard $W$ as a real four-dimensional inner product space. The two functionals have unit normals with real Gram entry $\rho$ satisfying $|\rho|\le d<1$. The minimum squared norm of an $h$ with $L_i(h)=l_i$ is
$$
N(l_1,l_2)=\frac{l_1^2-2\rho l_1l_2+l_2^2}{1-\rho^2},
$$
by inversion of the $2\times2$ Gram matrix. For each $i$, choose $l_i$ independently on $\{a_i,b_i\}$ with mean zero. Both endpoint probabilities are positive. The second moment is $-a_i b_i=C^2/4$, so
$$
\min N\ \le\ \mathbb E N=\frac{C^2}{2(1-\rho^2)}
\ \le\ \frac{C^2}{2(1-d^2)}.
$$

Use a minimum-norm corner of this rectangle. Summing the three principal cofactors gives
$$
\operatorname{tr}(\operatorname{adj}K)
= d^2-1+2dC-\|h\|^2
\ \ge\ (1-d^2)(2d^2-1).
$$
This is strictly positive for $d^2>1/2$. At $d^2=1/2$ the last norm bound is strict if $|\rho|<d$. Otherwise $\rho\ne0$. The rectangular mixed difference of the four corner values of $N$ is
$$
\frac{-2\rho(b_1-a_1)(b_2-a_2)}{1-\rho^2}\ne0.
$$
They cannot all equal their mean, so the minimum is strictly smaller. This yields $\operatorname{tr}(\operatorname{adj}K)>0$ also at the boundary.

## From the form to a surviving word

The indefinite block $D$ gives a positive and a negative direction for $K$. Also $\operatorname{tr}K=-2d-C<0$. If the middle eigenvalue were nonnegative, write the eigenvalues as $u>0$, $v\ge0$ and $-m$ with $m>u+v$. Then $\operatorname{tr}(\operatorname{adj}K)=uv-m(u+v)<0$, a contradiction. Thus the signature is $(+,-,-)$.

Put $H=-\operatorname{adj}K$. Its trace is strictly negative and it has two positive eigenvalues. For a unit ray $r$ with $r^*Kr\ge0$, the compression of $H$ to $r^\perp$ has one positive eigenvalue by interlacing and nonnegative determinant $r^*\operatorname{adj}(H)r=(\det K)r^*Kr$. Hence that compression is positive semidefinite. The choices above supply such a ray in every Alice basis. Were that word excludable, the marginal $I/3$ would decompose into positive operators each supported on the perpendicular plane of one selected ray. Their trace pairings with $H$ are all nonnegative, contradicting $\operatorname{tr}(HI/3)<0$. This establishes the two exclusions at maximal entanglement. [Word decomposition](../../round16/planes/PROOF.md)

## A uniform neighborhood of the maximally mixed marginal

**Corollary.** There is an $\varepsilon>0$ such that all realizations of both types exclude every marginal with $\|G-I/3\|_{\mathrm{op}}<\varepsilon$. The argument establishes existence without a numerical radius.

For each type allow all additional ray coincidences consistent with its labeled equalities and orthonormal bases. This defines a compact set of ordered tuples of rank-one projectors. For $d<1$ the preceding proof works on this enlarged set, including the coordinate child pairs handled above. At $d=1$ the two parent bases coincide up to order. Write $p=p_1=p_2$ as rays and let $q$ be their common partner in $s^\perp$. Every basis then contains $p$ or contains a qubit basis of $W'=\operatorname{span}(p,s)$ because it contains $q$. Choose a traceless Hermitian $J$ on $W'$ with strictly positive expectation on $p$, avoiding zero expectations on all the finitely many qubit basis rays. The exclusions are proper real hyperplanes, so such a $J$ exists. Select $p$ wherever available and a positive-expectation ray from each remaining orthonormal pair in $W'$. The perpendicular lines in $W'$ all have negative expectation. A decomposition of $I/3$ for this word would, after compression to $W'$, give a positive sum on those lines equal to $I_{W'}/3$, whose pairing with $J$ is zero. This rules out the coincident-parent limit.

For each of the $3^6=729$ words, introduce six positive operators, each annihilating its selected ray, whose sum is the same trace-one marginal $G$. Grouping summands by the selected ray gives this finite description of word decomposability. Each operator lies between zero and $G$. All the conditions are closed, so their joint solution set on the compact basis family and the bounded matrix variables is compact. Its projection onto marginals is compact and omits $I/3$ by the two cases above. The union of the two projected sets is compact as well, yielding the claimed uniform open ball.

## Verification

Run `python3 -B verify.py` in this directory. The verifier checks both possible orientations of the second parent against the archived census, accounting for every child in each case. It checks the exact cofactor and interpolation identities and the strictness mechanism, including an exact boundary example in which the average bound is attained. The argument for arbitrary complex phases is given above.
