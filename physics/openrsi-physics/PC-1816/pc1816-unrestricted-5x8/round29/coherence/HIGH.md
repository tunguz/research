# A joint fifth-outcome bound on the largest surviving coherence

Assume the repeated ray $v$ is a marginal eigenvector and write the marginal, up to scaling and rephasing, as
$$
 G=\begin{pmatrix}x&0&h\\0&y&0\\h&0&1\end{pmatrix},\qquad
 k=x-h^2>0,\qquad \tau=h^2/x.
$$
For any companion geometries and any finite fifth Alice POVM, a viable marginal must have **$\sqrt\tau<31/100$**. The same applies on exchanging the repeated rays. The previous upper bound was $\tau<101/1000$. This proof combines two constraints on each individual fifth outcome before applying completeness. [Previous bound](../../round28/anchor/PROOF.md)

## A secant inequality for one finite POVM

Consider a normalized ray $f$ of a rank-one refinement of the fifth POVM. Write $U=|f_u|^2$, $V=|f_v|^2$. When $h>0$, every viable ray has $U>0$. Indeed if $U=0$ and $V>0$, consider the clean-plane form on $(v,w)$ with diagonal $(-1,0)$ and coupling $\zeta$. Its per-ray determinant condition at this ray is a linear half-plane condition on $\zeta$, or it fails for every $\zeta$ if $f_w=0$. Two finite-width failure strips cannot cover an entire open half-plane. Empty strips from coordinate pairs cause no difficulty. If $U=V=0$, the ray equals $w$ and the purely off-diagonal $uw$ form of phase opposite to $h$ is admissible on a word with trace $-2h$. [Fifth-ray determinant and strips](../../round23/planar/PROOF.md) · [Pure phase words](../../round28/disks/PROOF.md)

Put $q=f_w/f_u+h$ and $b=V/U$. A fifth outcome of weight $p_f$ gets probability mass $p_f U$. Completeness fixes $\mathbb E\Re q=h$ and $\mathbb E|q|^2=1+h^2$. The clean-plane disk around its violating couplings has squared radius
$$
 \frac{y^2 V\big(|hf_u+f_w|^2+kU\big)}{k^2 U^2}.
$$
Indeed the general per-ray test on this plane is $T(Gf)^*H(Gf)+\det(G)\det(H|_{vw})U\le0$. For the form above $T=-y$, and completing the square gives the stated disk. A radius bound $L$ for disks covered by those two strips gives
$$
                      b(|q|^2+k)\le L^2 k^2/y^2 .
$$
The inequality also holds when $V=0$. If $r\le s$ are the two amplitude slopes of the clean plane, the smaller of $(r+1/r+s+1/s)/4$ and $1/(2r)+r/4$ is a valid $L$ for $r>0$, since the disk contains the origin in its closure. [Strip radius](../../round27/strip_radius/PROOF.md)

The purely off-diagonal $uw$ form with coupling $-1$ has $T=-2h$, determinant $-1$ on its plane and a valid old word. Its fifth-ray condition gives
$$
 4h\big(h|q|^2+k\Re q\big)\le y k b,
$$
because $(Gf)_u=(k+hq)f_u$ and $(Gf)_w=qf_u$. Combining the two inequalities gives
$$
 \Re q \le F(|q|^2),\qquad F(t)=\frac{L^2 k^2}{4hy(t+k)}-\frac{h}{k}t.
$$

Let $R_+,R_->0$ be the unique positive solutions to $F(R_+^2)=R_+$ and $F(R_-^2)=-R_-$. In the second case $R_->k/h$. Uniqueness also follows from the root equations below. Every allowed radius is at most $R_-$ since $\Re q\ge-|q|$. For $R_+\le|q|\le R_-$, convexity of $F$ as a function of $t$ bounds it by the secant joining its two indicated endpoint values. For $|q|\le R_+$ the same secant bounds $\Re q\le R_+$ because the secant is decreasing. Therefore
$$
                |q|^2+(R_--R_+)\Re q\le R_-R_+ .
$$
Taking the two POVM means gives the necessary condition
$$
                         (R_+-h)(R_-+h)\ge1. \tag{1}
$$
With $\alpha=h/\sqrt k$ and $u_\pm=R_\pm/\sqrt k$, the root equations are
$$
        4y(\alpha u_\pm)(\alpha u_\pm\mathbin{\pm}1)(1+u_\pm^2)=L^2.
$$
The positive-sign expression increases for $u>0$. The negative-sign expression is nonpositive before $u=1/\alpha$ and then increases strictly. Equation (1) requires $k(u_+-\alpha)(u_-+\alpha)\ge1$.

## Obtaining a width uniformly over the clean-plane geometry

A summed clean-plane witness with diagonal $(-1,B)$ and coupling $\zeta$ requires
$$
       (y-B)\big(y^2-B(1+h^2)\big)\le yk(B+|\zeta|^2)
       \qquad (B<y)
$$
when admissible. If $P=y^2/k>1/2$, then $s^2\le1/(4P)$. Otherwise one can choose $p<P$ with $p\ge1/2$ and $s^2>1/(4p)$, and the two-slope arc construction gives an admissible $B=0$, $|\zeta|^2=p$, contradicting the inequality. For all phases another admissible form uses $B=rs$, $|\zeta|=(s-r)/2$. This bounds the smaller slope from below for every possible larger-slope bin in the checker. [Two-slope alternatives](../../round27/planar/PROOF.md) · [Clean-plane trace formula](../../round28/disks/ANCHOR.md)

## Exact coverage

Suppose $\tau\ge(31/100)^2$. Round 28 gives $\tau<101/1000$ and $(x+1)[4\tau x+(x-1)_+^2]\le yk$. The repeated eigenray cannot have largest coordinate population, so $y<\max(x,1)$. Then $x<3$ because $(x+1)(x-1)^2>x^2$ for $x\ge3$. Both populations exceed $1/12$ by the spectral bounds. [Population restrictions](../../round28/anchor/PROOF.md) · [Eigenvalue bounds](../../round28/README.md)

The checker subdivides $[0,3]^2$ in $(x,y)$. On a cell it upper-bounds $k$ by $x_{\max}(1-(31/100)^2)$ and $\tau$ also by $y_{\max}/(4(x_{\min}+1)+y_{\max})$. After applying the population and traceless tests, it bounds $s$, subdivides its interval and finds a lower bound on $r$ with the $rs$ witness. Both width formulas decrease with their slope arguments. For each width bound the root test uses the lower endpoints of $y,\alpha$ and an upper endpoint of $\alpha$ when added to $u_-$. First it rounds the positive root upwards to a grid point $u$. If $u>\alpha_{\min}$, it checks that
$$
        Z=\frac{1}{k_{\max}(u-\alpha_{\min})}-\alpha_{\max}
$$
lies strictly beyond the negative-sign root, by substitution and $\alpha_{\min} Z>1$. This proves strict violation of (1). If $u\le\alpha_{\min}$ the left side of (1) is already nonpositive. All square roots and bisections are rationally enclosed. The replay checks **6,937 closed population leaves** with finest side $3/65536$. [Standalone exact verifier](high.py)
