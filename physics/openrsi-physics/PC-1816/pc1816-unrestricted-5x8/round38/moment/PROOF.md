# A uniform gap around the common-perpendicular eigenray

For perpendicular type 3, let $u,v$ occur in two of the four Alice bases each, and let $w$ complete the frame. Allow arbitrary complex companion bases, any finite fifth Alice POVM, mixed or pure shared states and any finite family of finite Bob POVMs. Scale the Alice marginal so $G_{ww}=1$.

**Theorem.** A perfect quantum strategy without a perfect classical strategy requires
$$
                 \max(|G_{uw}|,|G_{vw}|)>1/500 .
$$
This holds throughout the spectrum and places no separate hypothesis on $G_{uv}$. In trace-one units the larger of these two coherences exceeds $1/1250$. Every unit ray contained in the support of a nonzero fifth effect has projector distance greater than $1/500$ from $w$.

## Reduction to a compact domain

A viable marginal is positive definite by the [word decomposition](../../round16/planes/PROOF.md). Exchange $u,v$ and choose their phases to write
$$
 G=\begin{pmatrix} x&c&h\\ \bar c&y&g\\ h&g&1\end{pmatrix},
 \qquad x\ge y,\qquad h,g\ge0 .
$$
Suppose $h,g\le\delta=1/500$. By the [joint ellipsoid test](../single/PROOF.md) and the [companion-plane bounds](../plane/PROOF.md),
$$
 x+y>16/17>0.94,\qquad x<3/4<0.8,\qquad x^2<0.88y .
$$
Here and below terminating decimals denote rational numbers. In particular $x>0.47$ and $y>0.28$, the latter by separating $x\le0.66$ and $x>0.66$. The [off-diagonal test](../../round28/disks/PROOF.md#phase-tests-on-three-coordinate-planes) gives $4(x+y)|c|^2\le xy-|c|^2$. Thus
$$
 e=|c|/\sqrt{xy}\le\sqrt{17/81}<0.46 .
$$
The trace-one consequence uses $1+x+y<5/2$.

The [table](cells.txt) uses the six endpoints of a closed box in $x,y,e$ in thousandths followed by four local parameters in hundredths. The [checker](verify.py) forms the common refinement of all endpoints including the outer domain $(0.47,0.8)\times(0.28,0.8)\times[0,0.46]$. It checks containment of every elementary product except those with $y_-\ge x_+$, $x_++y_+\le0.94$ or $x_-^2\ge0.88y_+$. The subscripts denote lower and upper endpoints. The verified union is closed. A point on $x=y$ in the stated domain is a limit of points with $x>y$ since the other restrictions are strict, so it is covered as well.

## A determinant interval for each box

For each table row choose the rational $r>0$ obtained by rounding
$$
 \left(\frac{300}{x_+ y_+ (1-e_-^2)}\right)^{1/3}
$$
down to millionths. Write $M=rG$. Let $c_-,c_+$ bound $|c|$ by rounding $e_\pm\sqrt{x_\pm y_\pm}$ outward to millionths. The determinant satisfies
$$
 \det G=xy(1-e^2)-xg^2-yh^2+2hg\Re c,\quad
 0<D_0=r^3[x_-y_-(1-e_+^2)-\delta^2(x_++y_++2c_+)]
 \le D=\det M\le300 .
$$
The upper bound uses $2hg\Re c\le xg^2+yh^2$. The checker evaluates the positive lower bound for every row.

For the $(u,w)$ plane, use $G^2_{uu}=x^2+|c|^2+h^2$, $G^2_{ww}=1+h^2+g^2$, and
$$
 (G^2)_{uw}=(1+x)h+cg,\qquad (G^2)_{uv}=(x+y)c+hg .
$$
Thus the real part of $(G^2)_{uw}$ lies between $-c_+\delta$ and $(1+x_++c_+)\delta$. The latter also bounds the modulus. The imaginary part has magnitude at most $c_+\delta$. Exchange $x,y$ and conjugate $c$ for the opposite plane. For each local calculation reflect the Bloch $y$ coordinate if necessary to make the imaginary part nonnegative. Undoing this reflection preserves the moduli used in the joint calculation. For $M,M^2$ multiply the respective bounds by $r,r^2$.

## Two local constraints and a joint trace test

Refine the fifth POVM as $\sum_f p_f ff^*=I$ with unit $f$ and positive weights. If a Hermitian $H$ with one negative eigenvalue permits a selection in each old basis with nonnegative compression on its perpendicular, the [word test](../../round33/schur/PROOF.md#the-same-fifth-outcome) with $T=\operatorname{tr}(MH)<0$ gives
$$
 T(Mf)^* H(Mf)+D f^*\operatorname{adj}(H) f\le0,\qquad
 T\operatorname{tr}(M^2H)\le-D\sigma_2(H).
$$
The second inequality follows by weighted summation. All forms used for trace contradictions have $-\sigma_2(H)\ge0$, so replacing $D$ by 300 on that right hand side is safe.

Let $a,z,b,t$ be the local parameters after division by 100. On $(u,w)$ the required local block has diagonal $(a,-1)$ and coupling $\zeta$ with $|\zeta|\le z$. Each of the two companion pairs in this plane must supply a member with nonnegative expectation of the block. On $(v,w)$ use $b,t,\eta$ instead. For positive radius the [old-axis cover](../../round34/moment/PROOF.md#necessary-tests-on-the-old-bases) proves the existence of this block or gives an ordinary trace contradiction. The ordinary tests use the matrix $M$ and bound 300 above.

For a zero radius an analytic shortcut suffices. Set $P=1/(4a)\ge1/2$. If either nearer companion has squared slope at least $a$, the [two-arc lemma](../../round31/planar/CAP.md) supplies an ordinary block of diagonal $(-1,0)$ and coupling of modulus $\sqrt P$ admitting the old selections. With $R$ rounding $\sqrt P$ up, the checker verifies
$$
 M_{uu,-}-2R|M_{uw}|_+>0,\qquad
 (M_{uu,-}-2R|M_{uw}|_+)\big((M^2)_{uu,-}-2R|(M^2)_{uw}|_+\big)>300P .
$$
This contradicts the summed test. Hence each nearer member has nonnegative expectation for $\operatorname{diag}(a,-1)$. The argument for $b$ is identical.

Combine the two local blocks by the [joint construction](../../round34/moment/PROOF.md#coupling-the-two-forms). Put
$$
 A=a(1+t^2/b),\quad B=b(1+z^2/a),\quad F_*=1+z^2/a+t^2/b,\quad J=F_*(a+b-ab).
$$
The resulting $H$ has diagonal bounded above by $(A,B,-1)$ and $-\sigma_2(H)\le J$. A direct check in the original units retains the shared variable $q=|c|^2$. Define
$$
 \begin{aligned}
 T_0&=1-x_+A-y_+B-2\delta(z+t)-2c_+zt,\\
 S_0&=1-A(x_+^2+\delta^2)-B(y_+^2+\delta^2)
 -2\delta z(1+x_++c_+)-2\delta t(1+y_++c_+)\\
 &\hspace{14mm}-2zt((x_++y_+)c_++\delta^2).
 \end{aligned}
$$
Then $-\operatorname{tr}(GH)\ge T_0$, $-\operatorname{tr}(G^2H)\ge S_0-(A+B)q$, and $\det G\le x_+y_+-q$. The checker accepts a direct contradiction if $T_0>0$ and
$$
 T_0S_0-Jx_+y_++[J-T_0(A+B)]q>0
$$
at both $q=e_-^2x_-y_-$ and $q=c_+^2$. Affinity proves the inequality at the true $q$, where the bound for the second negative trace is consequently positive.

## Coupling at each fifth outcome

For the remaining boxes apply the [Round 37 supports](../../round37/strong/PROOF.md) to $M$ with the following determinant changes. Write $F=1+|\zeta|^2/a+|\eta|^2/b$. For $0<L_-\le-T\le L_+$ bounded as in that proof, the coefficient of $f^*(\operatorname{adj}H/F) f$ is
$$
 \lambda=\frac{D F}{-T}\in[D_0/L_+,\ 300 F_*/L_-] .
$$
Both endpoints are used in [supports.py](supports.py). This is important because the adjugate may have either sign on the fifth ray. All other appearances of $D$ in the estimates can use 300. In the elimination formula with $(p,q,r_f)=Mf$, the middle coordinate is
$$
 q=(-\bar m p+D f_v+n r_f)/d ,
$$
whose first two terms in the numerator have combined magnitude at most $|m|_+|p|+300|f_v|$. The scaled cofactors are $d=r^2(x-h^2)$, $m=r^2(hg-c)$ and $n=r^2(xg-\bar c h)$, bounded by interval endpoints and the triangle inequality. The equatorial phase tests bound $2M_{vw}(\Re(\bar q r_f)+|q r_f|)$ and $4M_{vw}\Re(\bar q r_f)$ above by $D|f_u|^2\le300|f_u|^2$.

The positive-definite checks at the two endpoints therefore yield the same supports $300|f_v|^2\ge\tau|r_f|^2-\kappa|p|^2$. Ordinary pointwise bounds also remain valid with 300 since the planar adjugate contributes $-D\Delta|f_v|^2$ for $\Delta>0$. [Extra joint trace witnesses](../../round37/traces.py) use only upper costs. The [projected fifth-sphere test](../../round37/main/PROOF.md#exact-replay) proves that no refined fifth POVM satisfies all these bounds. This excludes all the boxes.

## Distance from the common perpendicular

A unit ray $f$ in any nonzero fifth-effect support can be included in a rank-one refinement with positive weight. Choose $i$ attaining the larger coupling $H=G_{iw}>1/500$, and let $j$ be the other anchor. For $p=(Gf)_i$ and $s=(Gf)_w$ the pure off-diagonal test in $(i,w)$ requires
$$
 4H\Re(\bar p s)\le\det(G)|f_j|^2 .
$$
Let $d=\sqrt{1-|f_w|^2}$ be the projector distance. The row over the two anchors has norm at most $0.75\sqrt{1+0.46^2}<0.83$ for $i$. For $w$ its norm is less than 1 by the same [off-diagonal population bound](../../round28/disks/PROOF.md#phase-tests-on-three-coordinate-planes), which bounds $h^2,g^2$ by $xy/4$. Hence $|p-Hf_w|\le0.83d$ and $|s-f_w|\le d$. If $d\le1/500$, then $H>d$ and
$$
 \Re(\bar p s)\ge H(1-d^2-d)-0.83d(1+d)
 >0.997H-0.83\cdot1.002d .
$$
But $4(0.997-0.83\cdot1.002)>9/16\ge\det G$. This contradicts the test, including at $d=0$.

## Exact replay

Run `python3 -B round38/moment/verify.py` from the project directory. The table covers 1,398 elementary products with 70 rows. The reference run used 2,015,679 local leaves, 12 direct joint contradictions and 2,334,291 final leaves, including 1,390,918 fifth sphere tests. Floating-point operations only suggest candidates. Each retained form, sign, patch, trace and support is checked with integers or rationals.

The [sphere checker](cover.cpp) follows the [Round 37 checks](../../round37/main/PROOF.md#exact-replay) with wider guards. All four correlation fields are zero. In millionths $Q=10^6$ a positive lower bound for the negative ordinary trace is at most $4096(15+3)Q$ and the magnitude of the other trace estimate is at most $4096(300+225+45+4)Q$. The ordinary row numerator including the floor adjustment is at most
$$
 2^{14}\cdot4096\cdot18Q\cdot2048+3Q\cdot2048^2<2.48\cdot10^{18}.
$$
The resulting coefficients after subtracting the candidate affine function have magnitude below $2.48\cdot10^{12}$. Fifth corners have component bounds 256 and their sum has component bounds 1024. The corresponding squared comparisons are below $1.2\cdot10^{37}$, within signed 128 bits. Trace sums and row division use signed 64 bits.
