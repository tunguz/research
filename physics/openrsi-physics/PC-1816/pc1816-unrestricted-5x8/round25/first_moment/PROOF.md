# First-moment exclusions around the mixed-tilt geometry

Let the repeated rays be perpendicular unit vectors $u,v$ and write $w$ for their common perpendicular. In each basis through anchor $a$, the nearer-to-$h$ and farther companions, with $h$ the opposite anchor, are proportional to
$$
       h+r e^{i\phi}w,\qquad rh-e^{i\phi}w .
$$
Here $0\le r\le1$. In each plane order the two settings by increasing $r$. Let $\alpha$ be the smaller separation of the oriented azimuths of their nearer rays and set $t=\tan(\alpha/4)$. The coordinate order is the two slopes through $u$, the two slopes through $v$, then $t_u,t_v$. A coordinate companion or an equal-overlap tie allows a choice of representative. The stated regions use that representative. [Round 24 chart and seven-word test](../../round24/interior/PROOF.md)

**Theorem.** Around the center $(2/5,9/10,1/2,3/4,3/5,1/2)$, each of the six coordinates can change independently by up to $3/50$. Every geometry in the resulting closed box excludes every shared state for any finite fifth Alice POVM and any finite collection of finite Bob POVMs. The previous half-width in these coordinates was $1/1000$. Fifteen certificates for each relative phase orientation cover the enlarged box.

There is a separate asymmetric box. Both relative orientations and all choices in the following intervals are excluded.

| Coordinate | Closed interval |
|---|---|
| First and second slopes through $u$ | $[1/5,9/20]$, $[9/10,1]$ |
| First and second slopes through $v$ | $[3/10,1/2]$, $[1/2,3/4]$ |
| $t_u$ and $t_v$ | $[21/50,7/10]$, $[21/50,13/25]$ |

Both boxes remain excluded if each projector in the first four bases moves independently by matched projector operator distance at most $1/500000$. The actual bases can split the repeated rays. The eigenspaces of the marginal are unrestricted.

## Keeping one copy of each fifth ray

Refine the fifth POVM into nonzero effects $\omega_b P_{x_b}$ with unit $x_b$ and $\sum_b\omega_bP_{x_b}=I$. If all words are excludable, then for each four-setting word $W$ and fifth outcome $b$, its conditional operators give a decomposition of the trace-one Alice marginal,
$$
       G=\sum_{r\in W} E_{W,b,r}+F_{W,b}.
$$
The summands are positive. Each $E_{W,b,r}$ is supported on $r^\perp$ and $F_{W,b}$ on $x_b^\perp$. Each word can use its own Bob setting. This necessity applies to a mixed shared state. A coarse outcome excluded by an effect is also excluded by every positive term of its refinement. [Word decomposition](../../round16/planes/PROOF.md) · [Fifth-outcome refinement](../../round23/pauli/PROOF.md)

On one conjugate input copy and the output qutrit, sum the decompositions weighted by $\omega_bP_{\bar x_b}$. Their sum at every word is $I\otimes G$. The old slot selecting $r$ contributes a positive operator on $\mathbb C^3\otimes r^\perp$. The fifth term
$$
       Y_W=\sum_b\omega_bP_{\bar x_b}\otimes F_{W,b}
$$
is supported on the kernel of $C|ij\rangle=\mathbf1_{i=j}$, since $C(\bar x_b\otimes z)=x_b^*z$. Its partial transpose $Y_W^\Gamma$ on the output is positive since every summand is a tensor product of positive matrices.

For each word the verifier tests a $9\times9$ Hermitian form $H_W$ and a positive $9\times9$ multiplier $J_W$. The compression of $H_W$ to each prescribed old support is positive. It also checks $H_W-J_W^\Gamma$ on $\ker C$. Hence the fifth pairing is nonnegative by adding the pairings of the residual with $Y_W$ and of $J_W$ with $Y_W^\Gamma$. Summing the word pairings would require
$$
             0\le \sum_W \operatorname{tr}(H_W(I\otimes G)).
$$
The negative of the partial trace over the input, $R=-\sum_W\operatorname{Tr}_{\rm in} H_W$, is positive definite. The right side is therefore $-\operatorname{tr}(RG)<0$ for every trace-one $G$. This argument retains the complex off-diagonal entries of $G$.

For the stated perturbation radius, let $B_W$ be the largest row sum of $|\operatorname{Re}H_{ij}|+|\operatorname{Im}H_{ij}|$. Thus $\|H_W\|\le B_W$. For a unit vector on an actual old support, projection onto its nominal support changes it by at most the matched projector distance $\delta$. Expanding its pairing with $H_W$ around the projection costs at most $2\delta B_W$. Summing the old-slot operators costs at most $6\delta B_W$ per word since $\operatorname{tr}(I\otimes G)=3$. The fifth support remains exact. The replay checks $R\succ 6\delta(\sum_W B_W)I$ at $\delta=1/500000$.

## Exact chart coverage

Rephase the two anchor coordinates independently relative to $w$ to center the two nearer-ray phases in each plane at $-\eta\alpha/2,+\eta\alpha/2$. Fix $\eta_u=1$ and check both $\eta_v=\pm1$ with separate certificates. Conjugation of the entire strategy covers the other two sign pairs. With $s=\pm\eta t$, $e^{i\phi}=(1+is)/(1-is)$. The output perpendicular is spanned by the anchor and one of
$$
      r(1-is)h-(1+is)w,\qquad (1-is)h+r(1+is)w,
$$
respectively for the nearer and farther selection. Tensor these columns with $I_3$ to form $Q(r,s)$. The columns are bilinear in the two parameters. On a closed slot rectangle $Q$ is the bilinear interpolation of its corner values. Grouping ordered products $Q_{ij}^*H_WQ_{kl}$ by $(i+k,j+l)$ gives the nine Bernstein coefficients of the compression, up to positive factors. Positive definiteness of all nine coefficients suffices everywhere in the rectangle. The replay bisects a slot rectangle in each direction if its initial coefficient test needs a finer grid.

All coefficient, multiplier, kernel and marginal tests use Gaussian-integer arithmetic with exact fraction-free leading-minor checks. The merger takes the actual endpoints of the 15 certified six-dimensional boxes, constructs the 144 closed cells in the common subdivision of the target, and verifies containment of each cell in a certificate for the specified chirality. Each certificate uses seven partial words. The separate asymmetric box uses one further certificate for each chirality. Semidefinite optimization supplied the prospective matrices. The replay needs only Python's standard library and the shared exact matrix routines. [Exact verifier](verify.py) · [Archived certificates](certificates/) · [Integer arithmetic](../../round23/arcs/verify.py)
