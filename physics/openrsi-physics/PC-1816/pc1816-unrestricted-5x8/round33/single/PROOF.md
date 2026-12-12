# Why one companion plane alone cannot settle this marginal

At the Round 33 marginal, there are two companion bases in $(u,w)$ and an **actual orthonormal fifth basis** for which each word $(u,u,g_1,g_2,f)$ is excludable. Here $g_1,g_2$ may independently be either companion of the corresponding basis through $v$. Thus even the exact positive decompositions for all twelve words in this family, together with fifth completeness, are insufficient for an exclusion. This example does fail a different word, as demonstrated below. No game or Bob setting count is claimed.

## The basis

Use the scaled marginal $G=5I+5aa^*+bb^*$ with $a=(1,1,\sqrt{38})/\sqrt{40}$ and $b=(1,-1,0)/\sqrt2$. Write
$$
 x=G_{uu},\quad c=G_{uv},\quad h=G_{uw},\quad w_0=G_{ww},
 \qquad X=(G^2)_{uu},\quad C_2=(G^2)_{uv},\quad H=(G^2)_{uw},\quad W=(G^2)_{ww}.
$$
The two companion pairs in $(u,w)$ consist of rays with $w/u$ slopes
$$
 (\mathrm i r,-\mathrm i/r),\qquad (-\mathrm i r,\mathrm i/r),\qquad r=4/7 .
$$
Each pair is orthogonal. Put $t=H/X$ and $B=W-H^2/X$. Use the real orthonormal frame
$$
 e_1=Gu/\sqrt X,\qquad e_2=(Gw-tGu)/\sqrt B,\qquad e_3=e_1\times e_2 .
$$
The fifth rays are $e_2$ and $f_\pm=(e_1\pm\mathrm i e_3)/\sqrt2$. The last construction preserves orthonormality.

## Certifying the words

Let $P$ select the $(u,w)$ plane. For each $f$ write $s_f=f^*Gf$ and
$$
 L_f=(PGf)(PGf)^*/s_f,\qquad M=PGP^*.
$$
Treat $P$ as the two-row coordinate map. It suffices to find a matrix $D$ with $L_f\preceq D\preceq M$ that is a nonnegative sum of projectors onto $w$ and the two orthogonal mates of the selected $g_1,g_2$ in the plane.

Indeed, $K=G-(Gf)(Gf)^*/s_f$ is positive semidefinite and kills $f$. Its plane block is $M-L_f$. Every $0\preceq Y\preceq M-L_f$ lifts to a matrix $0\preceq Y'\preceq K$ with $PY'P^*=Y$. To see this, factor $K=JJ^*$ and put $A=PJ$. The choice $Y'=JA^+Y(A^+)^*J^*$ works by the Moore–Penrose inverse identities, since $A^+Y(A^+)^*\preceq A^+A$ and $Y$ has range in the range of $A$. Use $Y=M-D$. Then $G-Y'$ has plane block $D$. Lift each planar summand of $D$ by the same formula, now factoring $G-Y'$ in place of $K$. Their sum is dominated by $G-Y'$, with leftover positive matrix supported on $v$. Each lifted matrix is supported on the span of $v$ and its original planar ray. The $w$ summand and the leftover are allowed for $u$, the two mates for their respective companions, and $Y'$ for $f$. This proves the required word decomposition.

For $f=e_2$, $L_f=(B/s_2)ww^*$ where $s_2=e_2^*Ge_2$. Choose $D=(48/5)ww^*$. For either $f_\pm$ the projected image is $\sqrt{X/2}(1,t)^T$ and $s_f=(21-s_2)/2$. Hence $L_f=X(1,t)^T(1,t)/(21-s_2)$. There are two cases.

* If any available mate has slope $\pm\mathrm i r$, put $D=4dd^*+(6-4r^2)ww^*$ with $d=(1,\pm\mathrm i r)^T$ that mate.
* Otherwise both mates are available at slopes $\pm\mathrm i/r$. Take $D=\operatorname{diag}(31/10,19/2)$ by using coefficient $31/20$ on each unnormalized mate and $19/2-31/(10r^2)$ on $ww^*$.

The [standalone verifier](verify.py) checks all weights and both positive matrix differences with rational arithmetic. Real $uw$ entries are stored as coefficients of $\sqrt{38}$. Run `python3 -B verify.py` here.

## What the other plane sees at the same outcome

The fifth ray $e_2$ passes every test in the first family but fails on the complementary plane for every choice of its companion bases. Use the form $H_0$ with entries $-1$ on $vw,wv$ and zero elsewhere. It is admissible when selecting $v$ twice. In each basis through $u$, the two companion expectations sum to zero, so one is nonnegative. Select its orthogonal mate. The [pointwise determinant inequality](../../round32/qubit/PROOF.md#pointwise-and-averaged-tests) then requires
$$
 4h(H-tC_2)\le 300(h-tx)^2/B
$$
since $(Ge_2)_v=(H-tC_2)/\sqrt B$, $(Ge_2)_w=\sqrt B$, $(e_2)_u=(h-tx)/\sqrt B$ and $\operatorname{tr}(GH_0)=-2h$. The checker verifies strict failure.

## The word with both repeated rays

For $(u,u,v,v,f)$ use the $(u,v)$ plane instead. A necessary condition is a **diagonal** $D$ between $L_f$ and $M$. In fact, the sum of all old summands has diagonal plane block. The fifth summand lies below $K$, because after conjugation by $G^{-1/2}$ it is a positive contraction killing $G^{1/2}f$. Write $p=(Gf)_u$ and $q=(Gf)_v$. The diagonal increments from $L_f$ to $D$ must have geometric mean at least $|pq|/s_f$, and those from $D$ to $M$ at least $|c|$. Cauchy–Schwarz gives
$$
 (x-|p|^2/s_f)(x-|q|^2/s_f)\ge(|pq|/s_f+|c|)^2.
$$
Since $\det(M-L_f)=300|f_w|^2/s_f$ by taking the Schur complement of $s_f$ in the Gram matrix of $u,v,f$ for $G$, and $c=-3/8$, this requires
$$
 2|c|\bigl(|pq|-\Re(\bar p q)\bigr)\le300|f_w|^2 .
$$
At either $f_\pm$, completeness and conjugacy give
$$
 |p|^2=X/2,\quad |q|^2=\bigl(X-(H-tC_2)^2/B\bigr)/2,\quad
 \Re(\bar p q)=C_2/2,\quad |f_w|^2=\bigl(1-(w_0-th)^2/B\bigr)/2.
$$
The verifier checks that these values strictly violate the required inequality.
