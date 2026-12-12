# The order-three unitary with repeated eigenvalues

For $E,RE,R^2E$ and any two bases containing an eigenray $r$ of $R$, at least **eleven Bob settings** are necessary at $G=I/3$ when $R$ has a repeated eigenvalue. This includes arbitrary finite Bob POVMs, complex bases and mixed shared states. The bound already follows using only the 27 words choosing $r$ in both bases through it. Together with the distinct-eigenvalue theorem, every order-three qutrit orbit of this form fails with eight Bob settings. Multiplying $R$ by an overall phase preserves the projectors, so the conclusion also applies to unitaries of projective order three. [Distinct-eigenvalue theorem](PROOF.md) · [Exact replay](double.py)

Up to exchanging $R$ with $R^{-1}$ and removing a scalar, write $R=I+(\omega-1)P_a$ with $|a|=1$ and $\omega^2+\omega+1=0$. This leaves one simple eigenray $a$ and the two-dimensional fixed space $a^\perp$. A scalar $R$ is immediate: the three identical seed settings can all use a seed ray nonorthogonal to $r$, and two nonorthogonal rays cannot be perfectly excluded at $I/3$.

## Shared ray on the simple eigenaxis

Take $a=r$. In the seed basis rephase $r$ to real nonnegative coordinates, and let $p,q,w$ be its squared coordinates in decreasing order. If $p=1$ choose $r$ everywhere. Otherwise use indices $i,j$ of the first two coordinates, put $t=(e_i-\sqrt p\,r)/\sqrt{1-p}$ and choose a unit $n\perp r,t$. Select $r,e_i,Re_i,z=R^2 e_j$. In coordinates $(r,t,n)$ define
$$
 S=\begin{pmatrix}-1&s&0\\ \bar s&0&0\\0&0&0\end{pmatrix},
 \qquad s=\omega^2\sqrt{(1-p)/p}.
$$
The compressions of $S$ to the perpendicular planes of $r,e_i,Re_i$ are zero. Each plane contains $n$, and its other direction in the $(r,t)$ plane has zero expectation by $\operatorname{Re}s=\operatorname{Re}(\bar\omega s)=-\sqrt{(1-p)/p}/2$.

The fourth ray has coordinates $z_r=\omega^2\sqrt q$, $z_t=-\sqrt{pq/(1-p)}$, $|z_n|^2=w/(1-p)$. For $I+S$, the first two diagonal cofactors are $1,0$, the third is $-|s|^2$, and the upper $(r,t)$ adjugate entry is $-s$. Thus
$$
 z^*\operatorname{adj}(I+S)z=3q-w/p.
$$
This is strictly positive at every nonuniform seed: $p>1/3$ and $q\ge w$ with $q>0$. The largest compression eigenvalue is positive by interlacing, so $S|_{z^\perp}$ has smallest eigenvalue strictly larger than $-1$. Its larger eigenvalue is nonnegative by interlacing with the middle eigenvalue zero of $S$. Add a positive rank-one correction in $z^\perp$ of trace $\max(0,-\lambda_{\min})<1$ to make this compression positive semidefinite. The resulting matrix still has nonnegative compressions on the other three planes and has negative trace. This excludes the word at $I/3$.

At $p=q=w=1/3$, take the Fourier basis as the eigenbasis of $R$, with $r$ the simple axis. The seed and its orbit are three Hesse bases, with $r$ a ray of the fourth. The 27 repeated-ray words are exactly those in Round 18 and require eleven Bob settings. This identification allows both bases through $r$ to vary independently since no other outcome from them enters these words. [Eleven-word Hesse certificate](../../round18/hesse_extension/PROOF.md)

## Shared ray in the double eigenspace

Now $r\perp a$. For each seed ray $v_i$ consider the word $r,v_i,Rv_i,R^2v_i$, again repeating $r$. At $I/3$, an excluding measurement gives a positive decomposition supported on the four perpendicular planes. Average this decomposition over $I,R,R^2$ and permute the three orbit slots. The result can be written
$$
 I/3=X_r+Y+RYR^*+R^2Y(R^*)^2
$$
with $X_r,Y\succeq0$, $X_r r=0$, $Y v_i=0$. For $P=I-P_a$, the matrix $B=9PYP$ on the fixed plane satisfies $0\preceq B\preceq P$ and $Br=r$, by compression of the decomposition. Likewise $9a^*Ya\le1$. Write $v_i=c a+b$ where $b=Pv_i$ and $p_i=|c|^2$. Then $Y^{1/2}b=-cY^{1/2}a$ implies
$$
 |r^*v_i|^2\le b^*B b=9p_i a^*Y a\le p_i.
$$
Summing over $i$ forces equality separately in all three. Thus any viable seed has equal squared overlaps with $r$ and $a$ in every column.

Rephase each seed coordinate so that $r=\bar a$, possible even at zero coordinates. Orthogonality gives $a^Ta=0$, hence $a=(b_1+ib_2)/\sqrt2$ for a real orthonormal pair $b_1,b_2$. For the real normal $n=b_1\times b_2$,
$$
 P_a=(I-nn^T+i[n]_\times)/2,\qquad P_r=\overline{P_a}.
$$
Here $[n]_\times x=n\times x$. Signed coordinate permutations, simultaneous conjugation and reversal of the three-cycle allow $n_0\ge n_1\ge n_2\ge0$ and the displayed chirality. Indeed an orientation-reversing permutation can reverse the sign of the cross-product matrix, and conjugation followed by inversion restores the other chirality. Use $n=(1,y,z)/\sqrt{1+y^2+z^2}$ on the closed triangle $0\le z\le y\le1$.

At $y=z=1$ the simple ray, the shared ray and $n$ are the three Fourier lines in the seed frame. After changing to that Fourier basis, $R$ multiplies one coordinate by $\omega$ and the seed is Fourier, up to rephasing and permutations. Its orbit is the three non-coordinate Hesse bases and $r$ is a coordinate ray. If $y,z\ge1-1/2048$, then $\|n-n_*\|\le2\sqrt2/(2048\sqrt3)$ for $n_*=(1,1,1)/\sqrt3$, by normalizing the two vectors. Each of $P_r,P_a$ moves by at most $\|n-n_*\|$ since $\|[v]_\times\|=\|v\|$ and $\|P_n-P_{n_*}\|\le\|n-n_*\|$. The movement of any rotated seed projector is at most $\|R-R_*\|\le\sqrt3\|P_a-P_{a_*}\|$, with the same estimate for the inverse. Thus the selected projectors move by at most $\delta=1/300$.

For each of the 55 pairs of selected Hesse words the earlier verifier supplies a Hermitian $M$ nonnegative on all allowed pairwise perpendicular intersections, with $-\operatorname{tr}M/3>\|M\|_F/89$. A unit vector in a perturbed intersection is at projector distance at most $\sqrt5\delta$ from its normalized projection into the nominal intersection. This follows from the nonzero eigenvalues $1\pm|\langle u,v\rangle|$ of $P_u+P_v$ for distinct Hesse rays, with $|\langle u,v\rangle|\le1/\sqrt3<3/5$; for equal nominal rays the bound is $\delta$. Each expectation changes by at most $\operatorname{diam}(M)\sqrt5\delta\le\sqrt{10}\|M\|_F\delta$. Since $\sqrt{10}/300<1/89$, every pair remains incompatible at $I/3$. [Pair construction](../../round18/hesse_extension/PROOF.md) · [Intersection transfer](../../round19/hesse/PROOF.md)

The remaining triangle has explicit Gaussian-integer Hermitian separators. They have negative trace and a positive definite coordinate-plane compression. On each accepted cell the checker requires positive adjugate expectation on $P_r$, on a column of $R$, and on a conjugated row of $R$. This gives positive compressions on all four chosen planes. The interval arithmetic uses scale $2^{32}$, integer square roots for normalization and outward rounding. All four children of every subdivision are checked. The 31,288 leaves comprise 1,326 strictly outside the triangle, one in the Hesse neighbourhood, and 29,961 passing a strict separator, using 190 matrices. [Compressed cells and witnesses](double.json.gz)

## An explicit neighbourhood for all eigenvalue multiplicities

Write $h=\|G-I/3\|_{\rm op}+2\delta$, using the maximum matched actual-to-nominal projector distance. **Ten settings fail for the entire order-three class whenever $h\le2^{-48}$.** This is a conservative common radius for the repeated-eigenvalue cases. For distinct eigenvalues the stronger $1/9000$ result above applies. For an individual excludable actual word, the nominal word has a positive decomposition at a matrix $G_w$ with $\|G_w-I/3\|_{\rm op}\le h$ by the compression transfer in the distinct-eigenvalue proof.

First record two margins for the two-dimensional equality chart. Each of its 190 forms obeys $-\operatorname{tr}H/(9N)\ge5/2632158$, with $N$ the row-sum bound as before. Consequently a certified word survives for additional joint error $h'<5/2632158$. For the Hesse box the nominal projectors were at most $1/300$ from the Hesse reference. With additional joint error $h'$ the pair-bound argument applies if
$$
 \sqrt{10}(1/300+h'/2)+\sqrt3\,h'<1/89.
$$
Indeed the marginal expectation changes from $\operatorname{tr}M/3$ by at most $\sqrt3\|M\|_F\|G-I/3\|_{\rm op}$, by the Frobenius Cauchy–Schwarz inequality. The displayed condition holds even at $h'=1/500000$.

For the shared simple eigenaxis, if $p\ge2/3$, the word using the whole orbit of $e_i$ has four-state score $6p(1-3p+3p^2)\ge4/3$. This cubic has nonnegative derivative $6(3p-1)^2$, and the score exceeds $1+144h$. For scalar $R$ the corresponding score is at least $6/3=2$. Now consider $p\le2/3$ and set $\beta=1/10000$. If $p-1/3\ge\beta$, then $q\ge(1-p)/2\ge1/6$ and $3q-w/p\ge3\beta/4$. The largest eigenvalue of $I+S$ is at most two since $|s|^2\le2$. Its fourth-plane compression therefore has smaller eigenvalue at least $3\beta/8$. The corrected $H$ above has $\operatorname{tr}H\le-3\beta/8$ and $\|H\|_1\le4$ since $\|S\|_1=\sqrt{1+4|s|^2}\le3$. Thus its expectation at $G_w$ is at most $-\beta/8+4h<0$. If $p-1/3<\beta$, each of the three squared coordinates is within $2\beta$ of $1/3$, so the aligned $r$ is within Euclidean distance $6\beta$ of the balanced axis. Each rotated projector moves by at most $12\beta<1/300$. The Hesse margin applies.

Finally let $r$ belong to the double eigenspace. For the three same-index words repeat the cyclic averaging with $3G_w$ in place of the identity. The averaged left side $T$ satisfies $\|T-I\|_{\rm op}\le\epsilon=3h$. After denoting the rescaled positive pieces by $X_r,Y$, put $B=3PYP$. Then $B\preceq(1+\epsilon)P$, $\|Br-r\|\le\epsilon$ since $X_r r=0$, and $3a^*Ya\le1+\epsilon$. With $b=Pv_i$ as above, positive Cauchy–Schwarz gives
$$
 \sqrt{q_i}=|r^*b|\le |r^*Bb|+\epsilon
 \le (1+\epsilon)\sqrt{p_i}+\epsilon,\qquad q_i=|r^*v_i|^2 .
$$
Thus $q_i-p_i\le5\epsilon$. Since the three differences sum to zero, their absolute sum is at most $20\epsilon$. Rephasing seed coordinates aligns $a_i$ and $\bar r_i$ in phase even when their magnitudes differ, so $\|a-\bar r\|^2\le\sum_i|p_i-q_i|\le20\epsilon$. Put $d=\sqrt{20\epsilon}\le1/2160000$. Also $|a^Ta|\le d$ since $a^T\bar r=0$.

There is an exact equality pair close to these rays. Choose opposite global phases on $a,r$ to make $a^Ta=k\ge0$; this preserves the preceding distance. The real and imaginary parts of $a$ are orthogonal and have lengths $\sqrt{(1+k)/2}$ and $\sqrt{(1-k)/2}$. Rescale each to length $1/\sqrt2$ to obtain $a'$ with $a'^Ta'=0$ and $\|a'-a\|\le k\le d$, using $|\sqrt{1\pm k}-1|\le k$. Now $r'=\bar a'$ is within $2d$ of $r$. The simple axis projector moves by at most $d$ and each rotated projector by at most $\sqrt3d$. Only the selected shared ray enters the two other bases, whose remaining outcomes can be arbitrary. The extra joint error relative to the equality chart is at most $h'=h+4d<5/2632158<1/500000$. Both equality-chart margins therefore apply on the full closed ball.

Run `python3 -B round21/orbit/double.py` from the project directory. The replay also checks the trace reserve of every form, the rational error budgets and the inherited 55 pair certificates at the Hesse endpoint.
