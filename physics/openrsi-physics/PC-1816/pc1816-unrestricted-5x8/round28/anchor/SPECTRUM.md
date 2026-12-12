# The least marginal eigenvalue exceeds one twentieth

For the perpendicular type-3 profile, a viable trace-one marginal $G$ has $\lambda_{\min}(G)>1/20$, uniformly over all eigenvectors, all four companion bases and all finite fifth POVMs. Any finite collection of Bob POVMs is allowed. The earlier general five-setting bound was $2/327$. [Five-setting bound](../../round7/t5_step6/REPORT.md)

Write the three coordinate populations as $(a,b,c)$ in $(u,v,w)$ order. Exchange the two anchors to take $a\ge b$. Singular marginals have a surviving word, so it suffices to examine positive-definite $G$. Assume $\lambda_{\min}(G)\le l=1/20$. Its determinant $D$ then obeys
$$
 D\le M=l(1-l)^2/4
$$
by the arithmetic-geometric mean inequality on the two larger eigenvalues and monotonicity of $s(1-s)^2$ up to $1/3$.

## Bounding each matrix entry under the spectral hypothesis

Let $h_i=|G_{jk}|$ for the coupling opposite coordinate $i$, with population $g_i$. For each coordinate pair $(j,k)$ use the purely off-diagonal Hermitian $H$ supported on that pair, with $|H_{jk}|=1$. When $w$ is in the pair, the traceless witness proof applies. For the $(u,v)$ pair select the repeated anchors in all four settings. Both perpendicular compressions then vanish. The negative planar determinant estimate summed over the refined fifth effects gives
$$
 \operatorname{tr}(GH)\operatorname{tr}(G^2H)\le D
$$
if $\operatorname{tr}(GH)<0$. Choosing the phase opposite to $G_{jk}$ makes this trace $-2h_i$. If $h_i=0$ the following bounds are immediate. Thus
$$
 4(1-g_i)h_i^2-4h_i h_j h_k\le D\le M.
$$
The traceless two-dimensional block formula also gives $4(1-g_i)h_i^2\le g_i(g_jg_k-h_i^2)$. Start with $h_i^2\le abc/(4-3g_i)$. Three times, replace each current upper bound by its minimum with
$$
 \frac{h_j^{\rm up}h_k^{\rm up}
 +\sqrt{(h_j^{\rm up}h_k^{\rm up})^2+(1-g_i)M}}
 {2(1-g_i)} .
$$
This is the positive root of the relaxed quadratic. On a population cell use the lower endpoint of $1-g_i$, or skip this update if that endpoint vanishes. The construction uses upper rational bounds on all square roots. [Traceless tests](PROOF.md)

With upper bounds $(U,V,W)$ on the three couplings and lower endpoints $(a_-,b_-,c_-)$, form the real symmetric comparison matrix with diagonal $(a_--l,b_--l,c_--l)$ and off-diagonals $(-W,-V,-U)$ in positions $(uv,uw,vw)$. If it is positive definite by Sylvester's criterion, $G-lI$ is positive definite. Indeed the quadratic form of the comparison matrix on the entrywise magnitudes of a vector bounds the quadratic form of $G-lI$ from below.

## Two geometry-independent population tests

The traceless test excludes $(a+c)(a-c)_+^2>abc$ and its anchor exchange. For small $p=a+b<c$, the full form $H=\operatorname{diag}(1,1,-1)$ is admissible at all four old settings. Write $A$ for the anchor block and $d$ for its column coupling to $w$. Its summed determinant obstruction is
$$
 (c-p)(c^2-p^2)+(c-2p)\det A+d^*(pI-A)d.
$$
This must be nonpositive. The last term is nonnegative. When $2p\le c$ the first positive term suffices. Otherwise lower-bound the expression by $(c-p)(c^2-p^2)-(2p-c)ab$. [Common-perpendicular trace identity](../../round23/planar/PROOF.md)

## Fixed-radius companion test at a small determinant

Use the two-slope alternative in $(u,w)$ with $\rho=7/8$, $q=1/(4\rho^2)$. For every orientation, either $H$ with diagonal $(-1,q)$ and zero coupling is admissible, or $H$ with diagonal $(-1,0)$ and some coupling of modulus $\rho$ is admissible. The same argument applies through the other anchor. In both alternatives, for $T=\operatorname{tr}(GH)<0$, viability requires
$$
              T\operatorname{tr}(G^2 H)\le D\,|\det H_{\rm plane}|.
$$
This is the summed planar determinant estimate before separating the block $C$ and its off-block column. [Derivation and arc lemma](PROOF.md)

For the first alternative the two negative trace magnitudes are bounded from below by
$$
             a-qc,\qquad a^2-q(c^2+U^2).
$$
Indeed if $h=|G_{uw}|$, $k=|G_{uv}|$ and $j=|G_{vw}|$, the second exact expression contains the additional nonnegative terms $(1-q)h^2+k^2$, and $j\le U$. For the second alternative the lower bounds are
$$
 a-2\rho V,\qquad
 a^2+h^2-2\rho(a+c)h-\rho^2U^2 .
$$
Here $|(G^2)_{uw}|\le(a+c)h+kj$, and $k^2-2\rho kj\ge-\rho^2 U^2$. For an interval use the upper endpoint of $a+c$ and minimize the quadratic in $h$ on $[0,V]$. If each pair of bounds is positive and their products exceed $Mq$ and $M\rho^2$, respectively, the whole population cell is excluded.

The checker starts from the square $[0,1]^2$ in $(a,b)$, sets $c=1-a-b$, accounts for boxes outside the ordered triangle, and quarters a box whenever no test closes it. Every reported leaf follows from the listed strict inequalities evaluated with rational endpoints. The cover has 79 leaves with finest side $1/1024$. The 70 leaves meeting the triangle close by a common-perpendicular test (25), a traceless test (4), the companion slope alternative (20), or a positive comparison matrix (21). [Exact spectrum verifier](spectrum.py)
