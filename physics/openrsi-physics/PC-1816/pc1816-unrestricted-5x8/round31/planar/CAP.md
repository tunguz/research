# The clean companions have squared slope at most 25/72

Scale the largest marginal eigenvalue to one. The repeated eigenray $v$ has eigenvalue $b=3/5$, the coherent block on $(u,w)$ has eigenvalues $1/2,1$, and $D=\det G=3/10$. For each companion pair in $(v,w)$ choose the ray nearer $v$. Its slope is the ratio of the absolute $w$ and $v$ amplitudes. Write the two slopes $0\le r\le s\le1$. Viability implies
$$s^2\le\frac{25}{72}.$$

Take $H$ zero on $u$ and with matrix $\left(\begin{smallmatrix}-1&\zeta\\\bar\zeta&0\end{smallmatrix}\right)$ on $(v,w)$. Choose $v$ in both bases through $v$; the compression to $v^\perp$ is zero. In a companion pair of positive slope $k$, write the nearer ray as $(v+k e^{i\phi}w)/\sqrt{1+k^2}$. Up to the common denominator $1+k^2$, the two Rayleigh quotients are $-1+2k x$ and $-k^2-2k x$ with $x=\Re(\zeta e^{i\phi})$. Either quotient being nonnegative permits selection of its mate. The values that fail lie precisely in the open strip $-k/2<x<1/(2k)$. A zero slope allows selection of $v$ for every $\zeta$.

Fix $R\ge1/\sqrt2$, $|\zeta|=R$, and suppose $s\ge1/(2R)$. On this circle the admissible long arc for slope $k$ (the side $x\le-k/2$) has half-angle $L_k=\arccos(k/(2R))$. The opposite short arc for the larger slope has half-angle $D_s=\arccos(1/(2Rs))$. If $r=0$ the larger slope's long arc alone suffices. For $r>0$, let $\alpha\in[0,\pi]$ be the separation of the long arc centers. There is a common admissible point when $\alpha\le L_r+L_s$ or $\pi-\alpha\le L_r+D_s$. These conditions cover all $\alpha$ if $2L_r+L_s+D_s\ge\pi$. Since $L_r\ge L_s$, it suffices to prove $3L_s+D_s\ge\pi$.

If $s\le R$ then $L_s\ge\pi/3$. Otherwise $R<s\le1$, so $L_s<\pi/3$ and $0\le\pi-3L_s\le\pi$. Taking cosines and using $-\cos(3L_s)=3\cos L_s-4\cos^3 L_s$ reduces the desired inequality to $3s^2-s^4/R^2\ge1$. Put $a=s^2$, $d=R^2$. The exact identity
$$d(3a-1)-a^2=d(1-a)(2a-1)+a^2(2d-1)$$
proves it, since $1/2\le d<a\le1$. The arcs include endpoints because zero compression is admissible.

In particular some admissible $H$ has $|\zeta|=R$. The traces against $G$ and $G^2$ are $-b$ and $-b^2$ because $v$ is an eigenray, while $\sigma_2(H)=-R^2$. The summed fifth-outcome condition requires $b^3\le D R^2$. If $s^2>25/72$, choose $\max\{1/2,1/(4s^2)\}<R^2<18/25$. Such an $R$ exists since $b^3/D=18/25>1/2$ and its reciprocal divided by four is $25/72$. At that radius the common admissible form strictly violates the necessary condition. This excludes every $s^2>25/72$, including $s=1$, and gives a closed bound usable in positive semidefinite compressions. [Summed determinant condition](../../round28/ceiling/PROOF.md) · [Exact identity and constants](cap.py)
