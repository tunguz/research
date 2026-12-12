# The largest marginal eigenvalue is less than 59/100

Let the first four Alice measurements be qutrit bases through two perpendicular repeated rays, twice each. With any finite fifth POVM and any finite collection of Bob POVMs, every viable trace-one Alice marginal satisfies
$$
                  \lambda_{\max}(G)<59/100.
$$
The companion tilts, their azimuths and the marginal eigenbasis are unrestricted. The proof only uses conditions necessary to exclude every Alice word, so mixed shared states are included. Singular marginals already have a surviving word. [Word decomposition](../../round16/planes/PROOF.md)

## A witness that follows the marginal

Use the frame of the two repeated rays followed by their common perpendicular. Write
$$
 G=\begin{pmatrix}C&d\\d^*&w\end{pmatrix},\quad
 p=1-w,\quad A=\det C,\quad Q=d^*d,\quad F=d^*\operatorname{adj}(C)d,\quad D=\det G=wA-F .
$$
A Hermitian witness with one negative eigenvalue and nonnegative compression on four selected old perpendiculars obeys
$$
 T S\le-D\,\sigma_2(H),\qquad
 T=\operatorname{tr}(GH)<0,\qquad S=\operatorname{tr}(G^2H).
$$
Indeed the summed fifth-outcome test gives $\operatorname{tr}(G(GH)^2)+\sigma_2(GH)\operatorname{tr}G\le0$. Multiply $\operatorname{adj}(GH)=(GH)^2-TGH+\sigma_2(GH)I$ by $G$ and take the trace. The remaining adjugate contribution is $D\operatorname{tr}(\operatorname{adj} H)=D\sigma_2(H)$. The weights of a rank-one refinement of a finite fifth POVM give the same sum. [Summed fifth-outcome test](../../round23/fifth/PROOF.md) · [POVM refinement](../disks/PROOF.md)

For any real $t$ take
$$
 H_t=\begin{pmatrix} I_2&-t d\\-t d^*&-1+t^2Q\end{pmatrix}.
$$
Its Schur complement on eliminating the upper block is $-1$. For an old basis through anchor $i$, first eliminate the positive entry $H_{ii}=1$. The trace on the other two coordinates is $t^2(Q-|d_i|^2)\ge0$. At least one of the two companion rays has nonnegative expectation on this Schur complement. Select the *other* ray in the basis. On its full perpendicular, spanned by the anchor and the first companion, the compression of $H_t$ is positive semidefinite. This works independently in all four bases.

Direct multiplication now gives
$$
 \begin{aligned}
 -T&=2w-1+(2t-t^2w)Q,\\
 -S&=2w-1+2A+2t(Q-F)-t^2 Q(w^2+Q),\\
 -\sigma_2(H_t)&=1-t^2 Q.
 \end{aligned}
$$
Here $d^*Cd=pQ-F$ by the two-dimensional adjugate formula. In particular, taking $t=0$ when $w>1/2$ gives $(2w-1)^2\le (2-3w)A$ since $F\ge0$.

## Reducing the spectral test to two coordinates

Let $z\ge v$ be the eigenvalues of $C$, so $v=1-w-z$ and $A=zv$. Suppose $\lambda_{\max}(G)\ge L=59/100$. The other two eigenvalues have product at most the square of half their sum, giving $D\le D_*=L(1-L)^2/4$ by monotonicity above $1/3$.

Two geometry-independent inequalities bound the anchor populations $a\ge b$, with $a+b=p$. The purely off-diagonal witness on the anchor pair gives $|C_{12}|^2\le abw/(4-3w)$. Hence $ab\le A(4-3w)/(4p)$ for $p>0$. The traceless witness on the plane containing the larger anchor and the perpendicular gives $(a+w)(a-w)_+^2\le abw$. The verifier uses $a=(p+\sqrt{p^2-4ab})/2$ to discard impossible $w,z$ cells. [Pair tests](../disks/PROOF.md) · [Traceless witness](../anchor/PROOF.md)

On the remaining cells $z,w<L$. If $Q=0$, $\lambda_{\max}(G)=\max(z,w)<L$. Otherwise put $k=F/Q\in[v,z]$. The Schur complement of $LI-C$ gives
$$
 Q\ge \frac{(L-w)(L-z)(L-v)}{L-k}.
$$
Indeed $LI-G$ cannot be positive definite and $d^*\operatorname{adj}(LI-C)d=(L-k)Q$. Two upper bounds follow by summing the phase tests for $uw$ and $vw$. Each implies $4\Re[\overline{G_{iw}}(G^2)_{iw}]\le D$. The sum of the real parts is $Q-F$. Thus
$$
 Q\le\min\left(\frac{wA}{2-k},\frac{D_*}{2(1-k)}\right).
$$

The verifier bisects closed squares in $(w,z)$ starting from $[0,1]^2$. It discards cells outside $0\le v\le z$, or contradicting a population bound. In the column test it subdivides the enclosing interval for $k$ into 1, 4 or 16 closed bins. If the lower bound on $Q$ does not exceed the upper bound, it bounds $-T,-S$ from below for $t\in\{2,3,1,4,0\}$. A witness succeeds only when both lower bounds are positive and their product strictly exceeds the upper bound on $(1-t^2Q)D$. Negative coefficients use the upper endpoint of $Q$ when bounding either trace from below. All square roots used in lower bounds are rounded down by integer square root. There are **1,975 closed leaves** with finest side $1/4096$. [Exact cover](verify.py) · [Matrix identities](identities.py)
