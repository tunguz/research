# A spectral exclusion in every eigenbasis

Let the four qutrit bases contain two occurrences each of perpendicular rays $u,v$, and write $w$ for their common perpendicular. **No marginal with eigenvalues proportional to $(t,1+e,1)$ can make every word excludable when $t,e$ lie in any row below.** The fifth Alice measurement and all Bob measurements can be finite POVMs. The eigenvectors and the four complex companion bases are arbitrary.

| Lower bound on $t$ | Permitted $e$ |
|---:|---:|
| $3$ | $[0,1/250]$ |
| $61/20$ | $[0,1/40]$ |
| $31/10$ | $[0,1/22]$ |
| $13/4$ | $[0,1/9]$ |
| $7/2$ | $[0,21/100]$ |
| $15/4$ | $[0,8/25]$ |
| $4$ | $[0,21/50]$ |
| $5$ | $[0,3/4]$ |

In particular, a viable spectrum with its two smaller eigenvalues equal must have largest eigenvalue strictly less than $3/5$ at trace one. The other rows allow three distinct eigenvalues. The following proof uses two types of four-slot selections. It does not require an incidence or tilt hypothesis on a companion pair.

## Phase tests on three coordinate planes

A viable marginal $G$ must have positive word decompositions. Refine the fifth POVM into rank-one effects $p_f ff^*$ with $\sum_f p_f ff^*=I$. Let a Hermitian $H$ be nonnegative on the perpendiculars of four selected old rays. If $H$ has one negative eigenvalue and $T=\operatorname{tr}(GH)<0$, the fifth-ray compression test requires
$$
 \mathcal P_H(G)=\operatorname{tr}(G^2 HGH)+
                 \sigma_2(GH)\operatorname{tr}G\le0 .
$$
If $H$ is supported on a coordinate plane $(i,j)$, let $k$ be the remaining coordinate. For each refined fifth ray the same test gives
$$
 T(Gf)^*H(Gf)\le -\det(G)\det(H|_{ij}) |f_k|^2.
$$
In particular, summing the weighted inequalities gives $T\operatorname{tr}(G^2 H)\le-\det(G)\det(H|_{ij})$. Singular marginals already fail the word tests. [Compression and planar reduction](../../round23/planar/PROOF.md) · [Finite POVM refinement](../../round26/eight/PROOF.md)

Choose a zero-diagonal $H$ with just one off-diagonal pair $H_{ij}=\zeta$, $|\zeta|=1$. For $(i,j)=(u,v)$ select the repeated ray from each old basis. For $(i,j)=(u,w)$ select $u$ twice and, in each basis through $v$, the companion whose orthogonal qubit mate has nonnegative expectation. The two qubit expectations sum to zero. The argument with $u,v$ exchanged covers $(v,w)$. In particular the signs $H,-H$ each have valid choices. Their two trace factors change signs together, and the product vanishes at $T=0$. Maximizing over $\zeta$ gives the geometry-independent pair test
$$
 2\left(\Re\big[\overline{G_{ij}}(G^2)_{ij}\big]
                +|G_{ij}(G^2)_{ij}|\right)\le\det G
 \qquad (ij=uv,uw,vw).
 \tag{1}
$$
Here the maximum uses $2\cos a\cos b=\cos(a-b)+\cos(a+b)$.

A simpler population consequence is
$$
 |G_{ij}|^2\le\frac{g_u g_v g_w}{4(g_i+g_j)+g_k},
 \qquad g_i=G_{ii}.
 \tag{2}
$$
Indeed write $C=G|_{ij}$ and $a=G_{ij,k}$ for the column coupling the plane to $k$. On the plane, $HCH=H\operatorname{tr}(CH)+\operatorname{adj}(C)$, since $H$ has trace zero and determinant $-1$. Therefore
$$
 T\operatorname{tr}(G^2H)-\det G
   =(g_i+g_j)T^2+a^*HCHa-g_k\det C .
$$
Use the phase giving $|T|=2|G_{ij}|$ and $C\succeq0$. The bound is homogeneous in $G$.

For $(i,j)=(u,w)$ or $(v,w)$ there is more freedom. **Every traceless qubit form $H$ with eigenvalues $\pm1$ and $H_{ww}\ge0$** permits the same construction. The anchor perpendicular now contains $w$ with nonnegative diagonal and the unused coordinate with zero row. The two companion qubit expectations still sum to zero.

## Forcing the large eigenvector toward the common perpendicular

Write $G_0=I+dss^*$ with $d=t-1$, and $G=G_0+eQ$ with $Q$ a unit rank-one projector orthogonal to $s$. Set $p_i=|s_i|^2$. For an anchor $i$, the largest achievable $-s^*Hs$ over the admissible traceless forms on $(i,w)$ is
$$
 a_i=\sqrt{4p_i p_w+\max(p_i-p_w,0)^2}.
$$
Indeed put $H_{ww}=z\ge0$ and align its off-diagonal of magnitude $\sqrt{1-z^2}$ against the two components. The maximum of $(p_i-p_w)z+2\sqrt{p_i p_w}\sqrt{1-z^2}$ on $[0,1]$ is the expression above.

For this form the two traces at $G_0$ equal $-d a_i$ and $-(t+1)d a_i$. Adding $eQ$ changes their values by at most $e$ and $e(2+e)$, respectively, since $G^2=G_0^2+e(2+e)Q$. All rows have $2+e\le t+1$. If $d a_i>e$, then $T<0$ and the summed planar condition yields
$$
 (t+1)(d a_i-e)^2\le\det G=t(1+e).
$$
Consequently $a_i\le [e+\sqrt{t(1+e)/(t+1)}]/(t-1)$, including when $d a_i\le e$. This upper bound increases with $e$ and decreases with $t>1$. For the term containing the square root this follows by differentiating $t/[(t+1)(t-1)^2]$.

For each row the checker supplies rational constants $A<1/2$ and $S>1/3$ such that $a_u,a_v\le A$ and $S^2\le1-2A^2$. If a largest component were an anchor $i$, then $a_i=p_i+p_w<1/2$, forcing the other anchor to exceed $1/2$. Hence $p_w$ is largest and $p_w\ge1/3$. The two inequalities $4p_i p_w\le A^2$ now give $(2p_w-1)^2\ge1-2A^2$. The negative branch is impossible since $S>1/3$. We have proved $h=2p_w-1\ge S$.

## A reflection excludes the forced orientation

Take $J=I-2ww^*$. In each old basis choose the companion nearer to $w$. Its perpendicular contains the other companion with nonnegative expectation and the uncoupled anchor with positive expectation. Write $A(t)=(t-1)S-1-e$ and $B(t)=(t^2-1)S-1-e(2+e)$. The traces of $G_0$ and $G_0^2$ against $J$ are $1-(t-1)h$ and $1-(t^2-1)h$. Since $h\ge S$ and $|\operatorname{tr}(QJ)|\le1$, the negatives of the actual traces are at least $A(t)$ and $B(t)$.

For every $H$ the cubic trace admits the simpler expression
$$
 \mathcal P_H(G)=\operatorname{tr}(GH)\operatorname{tr}(G^2H)
                  +\det(G)\sigma_2(H).
$$
Indeed multiply $\operatorname{adj}(GH)=(GH)^2-\operatorname{tr}(GH)GH+\sigma_2(GH)I$ by $G$ and take traces. Using $\operatorname{adj}(GH)=\operatorname{adj}(H)\operatorname{adj}(G)$ gives the identity. Here $\sigma_2(J)=-1$. Each row checks $A(t),B(t)>0$ and
$$
                      A(t)B(t)>t(1+e).
$$
The trace of $GJ$ is therefore negative and $\mathcal P_J(G)>0$. For the unbounded $t$ interval, substitute the largest $e$ allowed in the row, translate $t$ by its lower endpoint, and check that the resulting cubic has strictly positive coefficients. [Standalone rational verifier](verify.py)

## One marked outcome in a finite fifth POVM

A fifth effect whose support contains $w$ excludes every shared state. More generally there exists a uniform $\delta>0$ such that the same conclusion holds if its support contains a unit vector $f$ at projector distance at most $\delta$ from $w$. The number of fifth outcomes, their ranks and the size of the weight on this vector are unrestricted.

To see this, refine the effect to include a positive weight on $f$. If the original effect is $E$ and its smallest positive eigenvalue is $b$, then $E\succeq bP_{\mathrm{supp}(E)}\succeq bff^*$, so the positive remainder can be spectrally refined. Write $\eta=\|ff^*-ww^*\|_{\rm op}$. For $H$ with only $H_{iw}=\zeta$, $|\zeta|=1$, and its conjugate entry, the old selections constructed above have nonnegative compressions. If $z\perp f$ then $|w^*z|\le\eta\|z\|$ and $z^*Hz\ge-2\eta\|z\|^2$. Apply the marked word decomposition at trace-one $G$. Only its fifth summand can have negative pairing with $H$, and that summand has trace at most one. Choosing the phase opposite to $G_{iw}$ gives
$$
  |G_{iw}|\le\eta\quad(i=u,v),\qquad
  \|(I-ww^*)Gw\|\le\sqrt{2}\,\eta .
$$
At $\eta=0$, $w$ is a marginal eigenray and Round 27 excludes every geometry in question. More generally Round 27 establishes a uniform positive lower bound $d_*$ on the displayed coupling for any viable marginal, by compactness after reducing completeness to at most nine retained outcomes. Taking $\delta=d_*/2$ contradicts that lower bound. The marked outcome need not survive the reduction to nine outcomes because the pointwise coupling estimate was already applied at the original POVM. A numerical value of $d_*$ is unnecessary for this corollary. [Uniform marginal gap](../../round27/block/PROOF.md)
