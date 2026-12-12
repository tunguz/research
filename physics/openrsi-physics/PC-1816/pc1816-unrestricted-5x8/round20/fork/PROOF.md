# Type 2 with two independently unbiased free bases

Let the central basis of type 2 be the coordinate basis. The next two bases share its first and second rays, respectively. Suppose each of the two free bases is unbiased to the central basis, meaning that its nine squared coordinate magnitudes are all $1/3$. Their phases are independent. Every such configuration has a word surviving any finite collection of Bob POVMs. This holds for any shared state with trace-one Alice marginal $G$ and any matched projector perturbation of size $\delta$ satisfying
\[
                 \|G-I/3\|_{\rm op}+2\delta\le 1/144 .
\]
Here $\delta$ is the maximum operator distance over the fifteen matched Alice projectors after common unitary alignment and relabelling. Repeated rays may split. The exact census lists 741,402 projective skeletons for the full type. This theorem covers its two-unbiased-basis subfamily and a neighbourhood. [Exact verifier](verify.py)

## Choosing the shortened word

Select $e_0$ from the central basis and from the spoke containing it. In the spoke through $e_1$, select the other outcome closest to $e_0$. It has the form $v=(1,0,t)$ after rephasing coordinates, with $0\le t\le1$. Both free bases stay unbiased during rephasing. More generally the first two bases need only both contain $e_0$, and the third need only contain a ray $v$ of this form in some coordinate frame to which both free bases are unbiased.

Seek a Hermitian $K$ with diagonal $(0,-1,-1)$ and upper entries $h=(K_{01},K_{02},K_{12})$, regarded as a vector in real Euclidean space $\mathbb C^3$. Impose $\operatorname{Re}h_{02}=1/2$. Then $v^*Kv=t-t^2\ge0$, and $e_0^*Ke_0=0$. This takes squared norm $1/4$. The other two inequalities must give nonnegative expectation on one ray from each free basis.

Every unbiased orthonormal basis in three dimensions takes the form
\[
(1,a\omega^k,b\omega^{-k}),\qquad k=0,1,2,\qquad |a|=|b|=1,\quad \omega=e^{2\pi i/3},
\]
up to rescaling the rays and permuting them. Divide each ray by its first entry. Relative to a chosen first column, an orthogonal column has relative entries $(1,\omega,\omega^2)$ or $(1,\omega^2,\omega)$, the only solutions of $1+u+v=0$ with $|u|=|v|=1$.

For a free ray $w=(1,u,v')$, write $A(w)=(\bar u,\bar v',u\bar v')$. Under the real inner product $\langle h,A\rangle=\operatorname{Re}\sum h_i\bar A_i$, the condition $w^*Kw\ge0$ is $\langle h,A(w)\rangle\ge1$. Its normal has squared norm 3. For free rays $w,w'$, put $A=A(w),B=A(w')$, and put $n=(0,1,0)$. Define the three real correlations
\[
 X=\langle n,A\rangle,\quad Y=\langle n,B\rangle,\quad Z=\langle A,B\rangle .
\]
Only these numbers enter the following two-constraint test.

## The two free outcomes

Put $h=n/2+h'$, with $h'\perp n$. Project $A,B$ to $n^\perp$, obtaining $A',B'$ whose squared norms are $3-X^2,3-Y^2$ and whose inner product is $Z-XY$. The new thresholds are $T_A=1-X/2$, $T_B=1-Y/2$, both positive. Such an $h'$ of squared norm at most $2/3$ exists if and only if every point of the segment joining $A'/T_A$ and $B'/T_B$ has squared norm at least $3/2$. For sufficiency use its point $z$ nearest the origin. The projection theorem gives $\langle z,z'\rangle\ge\|z\|^2$ throughout the segment, so $h'=z/\|z\|^2$ meets both thresholds. Necessity follows from Cauchy–Schwarz.

Clearing denominators, the test says a quadratic form is nonnegative for all nonnegative pairs of coefficients. Twelve times its entries, with off-diagonal entry $d_{AB}$, are
\[
 d_A=12+12X-11X^2,\quad d_B=12+12Y-11Y^2,\quad
 d_{AB}=8Z-12+6(X+Y)-11XY .
\]
These follow from $(2/3)\langle A',B'\rangle-T_A T_B$ and its two diagonal analogues. It suffices that the diagonals be nonnegative and that either $d_{AB}\ge0$ or $d_A d_B\ge d_{AB}^2$. This includes coincident free bases.

Write the two Fourier parametrizations with phases $a,b$ and $a',b'$. By separately relabelling outcomes arrange $b=U^2,\ b'=V^2$ with $|\arg U|,|\arg V|\le\pi/6$. For the choices $k,l$ of rays write $s=l-k\bmod3$ and $W=V\bar U$. Directly taking real inner products gives
\[
 X_k=\operatorname{Re}(U^2\omega^{-k}),\qquad Y_l=\operatorname{Re}(V^2\omega^{-l}),\qquad
 Z_s=\operatorname{Re}(W^2\omega^{-s})+2T\operatorname{Re}(W\omega^s),
\]
where $T=\operatorname{Re}(a'\bar a\bar W)\in[-1,1]$. The two terms contributing $2T\operatorname{Re}(W\omega^s)$ have phases $a'\bar a\,\omega^s$ and $W^2 a\bar a'\,\omega^s$.

The verifier encloses $U,V$ by the rational chart $(1-r^2+2ir)/(1+r^2)$ with $-9/32\le r\le9/32$. This contains both required arcs because $\tan(\pi/12)=2-\sqrt3<9/32$. For every closed box in these two variables and $T$ it checks the nine outcome pairs. It takes lower bounds for both diagonals at their interval endpoints by concavity, and for the mixed term at rectangle corners by bilinearity and monotonicity in $Z$. Outward-rounded integer arithmetic on the $2^{-22}$ grid certifies 2, 30, 136 and 64 boxes at successive depths of an octree. They cover the entire chart. The chosen pair therefore gives $\|h\|^2\le1/4+2/3=11/12$.

## Marginal and projector stability

The lower two-by-two block of $K$ is negative definite since $|h_{12}|<1$. The $02$ principal block has negative determinant since $\operatorname{Re}h_{02}=1/2$. Thus $K$ has one positive and two negative eigenvalues. For $H=-\operatorname{adj}K$, the compression of $H$ to the perpendicular plane of each selected ray is positive semidefinite. It has a positive eigenvalue by interlacing and nonnegative determinant given by $(\det K)w^*Kw$ for a unit ray. From the principal cofactors $\operatorname{tr} H=-1+\|h\|^2\le-1/12$. The trace norm of $H$ is the sum of the absolute pair products of the three eigenvalues of $K$, bounded by $\|K\|_F^2=2+2\|h\|^2\le 23/6$. [Adjugate argument](../../round19/star_global/PROOF.md)

If Bob excluded the perturbed word, its conditional Alice operators, grouped by the occurrence selected against each outcome, would decompose $G=\sum_i X_i$ positively. Each $X_i$ annihilates its actual ray. With $Q_i$ the projector onto the nominal perpendicular plane, the matrix $G_w=\sum_i Q_iX_iQ_i$ satisfies $\|G-G_w\|_{\rm op}\le2\delta$, since $\|X_i-Q_iX_iQ_i\|_{\rm op}\le2\delta\,\operatorname{tr}X_i$. Positivity on every nominal plane requires $\operatorname{tr}(HG_w)\ge0$. But $\operatorname{tr}(3HG_w)\le-1/12+3(23/6)/144<0$. [Perturbed conditional decompositions](../../round19/pairs/PROOF.md)
