# Eliminating the fifth basis from the partial-word test

Fix a partial Alice word $W$ consisting of one selected ray in each of the first four bases. Repeated labels can be listed once. Let $C_W$ be the sum of the positive cones on their perpendicular planes. For a viable trace-one marginal $G$ and each outcome $x_j$ of the fifth basis, group the conditional Bob operators that exclude the completed word to write $G=E_j+F_j$ with $E_j\in C_W$, $F_j\succeq0$ and $F_jx_j=0$. This necessity includes mixed states and finite POVMs. [Word decomposition](../../round16/planes/PROOF.md)

Let $p_j=x_j^*Gx_j$. Positivity gives $p_j E_j\succeq E_j x_j x_j^* E_j=Gx_jx_j^*G$, also for $p_j=0$. Orthonormality gives $\sum p_j=1$ and $\sum x_jx_j^*=I$. Hence for **each** partial word there must be an operator $S_W$ with
$$
             G^2\preceq S_W=\sum_j p_jE_j\preceq G,
             \qquad S_W\in C_W.                                     \tag{1}
$$

The same argument applies to a finite fifth Alice POVM. After rank-one refinement, write its effects as $\omega_j x_jx_j^*$ with unit $x_j$. Use $S_W=\sum_j\omega_jp_jE_j$ and the identity $\sum_j\omega_jx_jx_j^*=I$.

Take positive matrices $U_W,L_W$ for which $H_W=U_W-L_W$ is nonnegative on the selected perpendiculars. Equation (1) implies $\operatorname{tr}(U_WG-L_WG^2)\ge0$. Let $U,L$ be their respective sums. For any fixed Hermitian $X$, positivity of $L$ gives $\operatorname{tr}(L(G-X)^2)\ge0$. Thus
$$
   XL+LX-U-\operatorname{tr}(LX^2)I\succ 0                         \tag{2}
$$
contradicts viability at every trace-one $G$. The same $X$ works throughout the state space, including eigenvalue degeneracies.

## The two Round 22 references

Five partial words certify (2) at the Round 21 Gaussian reference, and six at the Round 22 spectrum-test reference. Only the first four bases are prescribed. Their projectors may move independently from the references by operator distance at most $1/100$ and $1/500$, respectively, while the entire fifth basis is free. Setting and outcome labels are matched after a common alignment. In particular, the repeated occurrences can split inside these neighbourhoods. [Reference identities](../../round22/geometry/REFERENCE.md)

For a perturbation of size $\delta$, a unit vector in the actual perpendicular plane differs from its orthogonal projection on the nominal plane by norm at most $\delta$. Its expectation of $H_W$ is at least $-2\delta\|H_W\|$. Summing against the positive components of $S_W$ costs at most this amount since $\operatorname{tr}S_W\le1$. It suffices for the minimum eigenvalue on the left of (2) to exceed $2\delta\sum_W\|H_W\|$. The verifier checks this inequality by integer upper and lower spectral brackets.

## Two independently rotating pairs in each companion plane

Take the perpendicular repeated rays $u,v$ and their common perpendicular $w$. Each companion basis in $(h,w)$, $h=u,v$, defines an unoriented qubit Bloch axis. In each plane let $\alpha$ be the acute angle between the **equatorial projections** of its two axes, considered as unoriented lines. Let $z$ be the axial component of any of the four unit Bloch axes. The fifth basis and the marginal are arbitrary. Either of these conditions excludes every state:

| Bound in each of the two planes | Bound on every axial component |
|---|---|
| $\alpha\le60^\circ$ | $\lvert z\rvert\le1/250$ |
| $\cos(\alpha/2)\ge9/10$ | $\lvert z\rvert\le1/25$ |

Here is how one set of eight matrix pairs certifies both ranges. For each $H=U_W-L_W$, positive definite forms already qualify. Otherwise the checker proves $H$ has two positive eigenvalues and one negative eigenvalue, and sets $K=\operatorname{adj}(H)$. A ray $r$ supplies a nonnegative restriction of $H$ to $r^\perp$ whenever $r^*Kr\ge0$. This quadratic form is the determinant of the restriction for unit $r$, and interlacing gives a positive upper eigenvalue.

In the two bases through anchor $a$, choose $a$ if $K_{aa}\ge0$. Otherwise let $h$ be the opposite anchor. Rephase $h$ relative to $w$ to align $K_{hw}$ with the bisector of the two projected axes in $(h,w)$. This can be done independently for the two values of $h$. From each pair choose the sign giving a nonnegative transverse contribution. Then $2r^*Kr$ is at least
$$
 K_{hh}+K_{ww}-|z|\,|K_{hh}-K_{ww}|
 +2|K_{hw}|\sqrt{1-z^2}\cos(\alpha/2).
$$
This lower bound also works after either anchor rephasing is changed by a sign, since the outcome may be chosen anew. For each matrix pair, apply these four sign choices and average their trace inequalities. This replaces its $U_W,L_W$ by their coordinate diagonals because averaging over the two independent signs kills every off-diagonal entry. This operation is on the **witnesses** and requires no assumption on the marginal or the fifth basis. Equation (2) for the resulting diagonal sums finishes the proof. The integer check uses $1-z^2\le\sqrt{1-z^2}$ and a rational lower bound on $\cos(30^\circ)$.

## Replay

Run `python3 -B verify.py` in this directory. The Gaussian-integer and rational computations load the Round 21 census and Round 22 reference rays, check every two-dimensional restriction or cofactor bound, and apply Sylvester's criterion to (2). The archived matrices are Hermitian in the order of three diagonal entries followed by real and imaginary parts at $(0,1),(0,2),(1,2)$. The tangent $X$ has its own denominator. The multipliers share an arbitrary common scale. Their numerical discovery used semidefinite feasibility for (1) with $Z\succeq G^2$ enforced by a Schur complement. The replay needs only the Python standard library. [Verifier](verify.py)
