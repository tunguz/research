# An all-state exclusion for four companion bases near the coordinate axes

Let the repeated rays be perpendicular unit vectors $u,v$, and let $w$ be the common perpendicular. In each of the two bases through $v$, choose the companion ray closer to $u$. For that ray let $T$ be its squared $w$ component divided by its squared $u$ component. In the two bases through $u$, use the same definition with $v$ in place of $u$. Write $T_*$ for the maximum of the four ratios.

**Theorem.** If $T_*\le 29/100$, every shared state has a surviving Alice word for every complex fifth basis and any finite collection of Bob POVMs. This permits independent tilts and phases in the four companion bases, including the boundary. Equivalently their four nearer companion rays have squared overlap at least $100/129$ with their respective coordinate axes.

## A necessary cubic inequality for the three words

A marginal viable for all words has full rank. For each word it admits a decomposition of $G$ into positive summands on the perpendiculars of the selected rays. This necessity also holds for mixed states and arbitrary Bob dimension. [Word and rank argument](../../round16/planes/PROOF.md)

Let $H$ have exactly one negative eigenvalue, and suppose it is positive semidefinite on the perpendicular plane of the selected ray in each of the first four bases. Set $K=G^{1/2}HG^{1/2}$, $T=\operatorname{tr}(GH)$, and let $\sigma_2$ be the sum of the principal minors of order two. If $T<0$, viability implies
$$
 \mathcal P_H(G)=\operatorname{tr}(G^2HGH)+\sigma_2(GH)\operatorname{tr}G\le0. \tag{1}
$$

Fix a fifth outcome $x$ and conjugate its word decomposition by $G^{-1/2}$. The fifth summand becomes a positive contraction $F$ supported on $(G^{1/2}x)^\perp$, and the other effects pair nonnegatively with $K$. Thus $\operatorname{tr}(KF)\le T$. The compression of $K$ to this plane has larger eigenvalue at least zero by interlacing. Its smaller eigenvalue is at most $T$, since a positive contraction on the plane has pairing at least the sum of its negative eigenvalues. The compression of $K-TI$ therefore has nonpositive determinant. Its cofactor formula gives $x^*G^{1/2}\operatorname{adj}(K-TI)G^{1/2}x\le0$. Summation over the orthonormal fifth basis and $\operatorname{adj}(K-TI)=K^2+\sigma_2(K)I$ prove (1). This extends the rank-two calculation to the rank-three form needed below. [Rank-two identity](../../round22/endpoint/PROOF.md)

Put $t=29/100$. In coordinates $(u,v,w)$ use
$$
 H_u=\operatorname{diag}(-1,0,t),\qquad
 H_v=\operatorname{diag}(0,-1,t),\qquad
 H_w=\operatorname{diag}(t,t,-1).
$$
For $H_u$, select $u$ from both bases containing it and the nearer-to-$u$ companion from each remaining old basis. On each selected perpendicular the squared $u$ coordinate is at most $t$ times the squared $w$ coordinate. Exchange $u,v$ for the second form. For $H_w$ select the nearer-to-$w$ companion in each of the four bases. Orthogonality of a qubit pair exchanges its squared coordinates, so each perpendicular satisfies $|z_w|^2\le t(|z_u|^2+|z_v|^2)$. These statements allow complex phases. The three words can use different Bob settings.

## Uniform elimination of the marginal

Rescale the positive definite $G$ to give it $w$ population one. Write
$$
 G=\begin{pmatrix}A&q\\q^*&1\end{pmatrix},\quad
 A=\begin{pmatrix}a&h\\\bar h&c\end{pmatrix},\quad
 s=a+c=2r,\quad d=\det A.
$$
We may take $a\ge c$ by interchanging the anchors. Let $r_0=811/1000$.

If $r\ge r_0$, then $a\ge r_0>\sqrt t$. The planar identity for $H_u$ gives
$$
 (a-t)(a^2-t)\ \le\ t a c\ \le\ t a^2. \tag{2}
$$
Indeed $T=t-a<0$. In the $(u,w)$ block $C$ of $G$,
$-\operatorname{tr}(C^2H_u)=a^2-t+(1-t)|G_{uw}|^2$, and the cross-block term in the planar identity is nonnegative because it is a quadratic form of $H_u C H_u\succeq0$. Also $\det C\le a$. Dividing (2) by $a^2$ gives $(a-t)(1-t/a^2)\le t$. Its two positive factors increase with $a$. Already at $a=r_0$ the undivided left side exceeds $t r_0^2$ by $843551/10^9$.

If $r\le r_0$, then $\operatorname{tr}(GH_w)=ts-1<0$. Direct block expansion of (1) gives
$$
 \mathcal P_{H_w}(G)=1-ts(1+s)+t^2s^3+t^2(1-2s)d
 +(t^2-2t)q^*Aq+(1-t+ts)\|q\|^2. \tag{3}
$$
The last two terms are at least $(1-t)(1-ts)\|q\|^2\ge0$ since $0\preceq A\preceq sI$. For $r\le1/4$, all the determinant and cubic terms are nonnegative, and $1-ts(1+s)\ge1-3t/4>0$. For $1/4\le r\le r_0$, use $d\le s^2/4$ to obtain the lower bound
$$
 f(r)=1-2tr-t(4-t)r^2+4t^2r^3 .
$$
Its derivative is $-2t-2tr(4-t-6tr)<0$ on this interval. At the upper endpoint $f(r_0)=3544206021/2500000000000>0$. Both alternatives contradict (1).

The [standalone integer and rational verifier](verify.py) checks the full complex Hermitian block identity by cubic polarization, the pencil compressions at the limiting tilt, and the two strict bounds. It requires only the Python standard library.

## Moving all the companion projectors

Suppose the four nominal tilt ratios are at most $1/4$. Each projector in the first four measured bases can move by operator distance **$1/12000$** from its nominal matched projector, including independent movements of the repeated occurrences. Every shared state is still excluded for every fifth basis. The fifth basis is measured exactly as given and may be chosen after the perturbation.

Use the three forms above with $t=1/4$, and normalize the actual marginal to $\operatorname{tr}G=1$. Write $b=g_w$, $a=g_u\ge c=g_v$ and $r=(a+c)/(2b)$. Viability would imply $b>0$. In the large region $r\ge4/5$, use $H_u$. Then $a\ge4/13$, $b/a\le5/4$ and $T(G)\le-11/52$. The planar identity with the nonnegative terms retained as lower bounds gives
$$
 \mathcal P_{H_u}(G)
 \ge (a-tb)(a^2-tb^2)-t a^2b
 \ge (4/13)^3\big[(1-5/16)(1-25/64)-5/16\big]
 =109/35152 .
$$
In the complementary region $r\le4/5$, use $H_w$. Here $b\ge5/13$ and $T(G)\le-(5/13)(1-2t\cdot4/5)=-3/13$. The pinching and monotonicity estimates of (3), multiplied by $b^3$, give
$$
  \mathcal P_{H_w}(G)\ge(5/13)^3\min\{1-3t/4,f(4/5)\}=16/2197 .
$$

For each fifth outcome $x$, take the putative decomposition for the corresponding actual word. Compress each of its old summands $Y$ to the *nominal* perpendicular plane using $Y\mapsto QYQ$. Since $Y$ is supported on the measured perpendicular, $\|Y-QYQ\|_{\rm op}\le 2\delta\operatorname{tr}Y$ at projector radius $\delta$. Include the unchanged fifth summand and call the sum $M_x$. It is positive, has trace at most one and satisfies $\|M_x-G\|_{\rm op}\le e=2\delta$.

Set $B(M)=MHMHM+\sigma_2(MH)M$. The single-outcome determinant argument before (1) gives $x^*B(M_x)x\le0$ whenever $\operatorname{tr}(M_xH)<0$. It extends to a singular $M_x$ by using the inverse square root on its support and assigning the kernel projection to the fifth effect. If $M_x^{1/2}x=0$, the pairing is zero. Both forms have operator norm one and trace norm at most $3/2$, so
$$
 |\operatorname{tr}((M_x-G)H)|\le 3e/2,\qquad
 \|B(M_x)-B(G)\|_{\rm op}\le6e .
$$
For the second estimate, the cubic product changes by at most $3e$ by telescoping. For positive $M,N$ of trace at most one and $\|M-N\|_{\rm op}\le e$, the formula $2\sigma_2(MH)=\operatorname{tr}(MH)^2-\operatorname{tr}(MHMH)$ bounds the change of $\sigma_2$ by $(3e+2e)/2$. The squared trace uses $|\operatorname{tr}(MH)|\le1$. Each term from the second trace is bounded by $e$ since $HMH\succeq0$ and $\operatorname{tr}(HMH)\le1$. Finally $|\sigma_2(GH)|\le1/2$ because the eigenvalues of $G^{1/2}HG^{1/2}$ have total absolute value at most $\operatorname{tr}G$, by bounding each absolute expectation on its eigenbasis by the expectation of $G$. The last factor change costs at most $e/2$.

At $\delta=1/12000$ both trace bounds stay negative. Adding the three inequalities $x^*B(G)x\le6e$ gives $\mathcal P_H(G)\le36\delta$, contradicting both certified gaps. [Exact radius check](verify.py)
