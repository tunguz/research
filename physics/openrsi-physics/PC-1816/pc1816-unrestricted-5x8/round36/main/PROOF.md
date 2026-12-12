# Perturbing the two companion planes together

Let $G$ be proportional to the Alice marginal, with $\det G=300$, and let its ordered eigenvalues be
$$
 L=5+\delta_1,\qquad M=6+\delta_2,\qquad H=10+\delta_3,\qquad
 |\delta_i|\le e=1/50.
$$
For the same top and middle eigenvectors $a,b$ define $G_0=5I+5aa^*+bb^*$. Let $u,v$ be the perpendicular repeated rays and $w$ their common perpendicular. Set $k=10-(G_0)_{ww}$.

**For $1/4\le k\le3/5$ every perfect quantum strategy in this profile admits a perfect classical strategy.** This holds for all marginal eigenbases, arbitrary complex companion bases in the four old settings, any finite fifth Alice POVM and any finite family of finite Bob POVMs. Mixed states are included. The result varies the spectrum even on the boundaries of the orientation cells.

## What the cells cover

The [table](cells.txt) partitions the **reference** entries
$$
 h_i=|(G_0)_{iw}|,\quad i=u,v,\qquad
 d=\big((G_0)_{uu}-(G_0)_{vv}\big)/2\ge0,
$$
where the initial ordering is by the reference diagonals. Use $d_u=d$, $d_v=-d$. The true perturbed entries need not have the same ordering. With $s=1-|a_w|^2$ and $Z=|b_w|^2$, $k=5s-Z$ and $0\le4Z\le k$. The reference identities give
$$
 h_u^2+h_v^2=k(5-k)-4Z,\qquad
 |(G_0)_{uv}|^2=(1-k)^2/4+4Z-d^2 .
$$
Thus $h_i\le13/8$, $d\le4/5$, and $15/16\le h_u^2+h_v^2\le66/25$. The first six integers of each table row give the closed intervals for $h_u,h_v,d$ in thousandths.

The [verifier](verify.py) takes every cut on each axis together with the domain limits. Every elementary product must be contained in a listed box or certified empty. For a sum of squares bounded by $v_0,V_0$, the inequalities $k(4-k)\le h_u^2+h_v^2\le k(5-k)$ give the enclosure
$$
 [1/4,3/5]\ \cap\
 [5/2-\sqrt{25/4-v_0},\,2-\sqrt{4-\min(4,V_0)}] .
$$
First reject an impossible sum of squares. With resulting endpoints $k_-,K$, intersect each squared coupling with $[k_-(4-k_-),K(5-K)]$ minus the other squared coupling interval. Also apply the compression bounds
$$
 5+\frac{h_i^2}{5-k}
 \le x_i:=\frac{11+k}{2}+d_i
 \le\min\left(6+\frac{h_i^2}{4-k},10-\frac{h_i^2}{k}\right).
$$
These follow by interlacing on $(i,w)$ since $(G_0)_{ww}>6$. The verifier uses the same [signed interval cuts](../../round35/main/PROOF.md#covering-the-physical-domain) as Round 35. A strict reversal of bounds certifies emptiness. Of 1,155 elementary products, 848 were covered by the 223 listed boxes and 307 were proved empty. These operations precede all perturbations.

## Enclosing the actual diagonals

For $j$ the other repeated coordinate, put $U_i=(G_0^2)_{ii}$. Direct multiplication and elimination of $Z$ yield
$$
\begin{aligned}
 U_i&=61/2+5k+k^2/2+4Z+(11+k)d_i+h_i^2\\
    &=61/2+10k-k^2/2+(11+k)d_i-h_j^2 .
\end{aligned}
$$
Use both intervals and $U_i\ge25$. If $p_1,p_2,p_3$ are the three spectral weights at $i$, then
$$
\begin{aligned}
 20p_3 &= U_i-11x_i+30\\
 &=h_i^2+(k^2-k)/2+4Z+kd_i\\
 &=k(9-k)/2+kd_i-h_j^2 .
\end{aligned}
$$
The bounds use $0\le p_3\le K/4$, $(k^2-k)/2\ge-1/8$, $0\le4Z\le k$, and signed endpoints for $kd_i$. Denote by $l_1,l_2$ the nonnegative lower bounds obtained from $p_1=6-x_i+4p_3$, $p_2=x_i-5-5p_3$.

Expansion of the fixed determinant gives $|\delta_1+\delta_2|\le be$, $b=(40+21e+e^2)/60$. For nonnegative weights $A,B$, separate $\min(A,B)(\delta_1+\delta_2)$ to obtain
$$
 |A\delta_1+B\delta_2|\le e[A+B-(2-b)\min(A,B)].
$$
As in the [low-range proof](../low/PROOF.md#perturbing-the-entries), the shifts of $x_i$ and the linear part of the shifts of $U_i$ are bounded in absolute value by
$$
 e[1-(2-b)\min(l_1,l_2)],\qquad
 e[2x_{i,+}-(2-b)\min(10l_1,12l_2)]
$$
respectively. Add $[0,e^2]$ to the second interval for the quadratic term. For the $ww$ entry start from $10-k$ and $100-15k-4Z$ and add $[-e,e]$ and $[-20e+e^2,20e+e^2]$. The latter follows from monotonicity of $(\lambda+\delta)^2$ over the allowed $\delta$ for each reference eigenvalue $\lambda$.

## Rephasing without dividing by a coupling

From here on write the **actual** matrix, in the chosen projection order, as
$$
 G=\begin{pmatrix}x&c&h\\ \bar c&y&g\\ h&g&W\end{pmatrix},
 \qquad h,g\ge0 .
$$
The table's seventh entry chooses the projection, with 1 exchanging $u,v$ and changing the sign of the reference imbalance. Rephase after perturbing the spectrum. We have $|c|\le |(G_0)_{uv}|+e$. Both the component changes in coupling moduli and the change of the Euclidean norm of the coupling pair are at most $e\sqrt K$. Indeed
$$
 \|(G-G_0-\delta_3 I)w\|\le 2e\sqrt{s}\le e\sqrt K .
$$
This uses both lower eigenvectors together. If $V$ bounds the reference sum of squared couplings from above, the actual sum is at most $(\sqrt V+e\sqrt K)^2$.

A useful bound on the second moment follows from a rotation in the repeated plane. Put $r=\sqrt{h^2+g^2}$. In the directions $(h,g)/r,(g,-h)/r,w$ the matrix is
$$
 \begin{pmatrix}L+M+H-W-\xi&\bar z&r\\ z&\xi&0\\ r&0&W\end{pmatrix}.
$$
Here $r>0$ since the reference sum of squares is at least $15/16$. The result below also holds trivially at $r=0$. The compression $\operatorname{diag}(\xi,W)$ has $W>M$, so $L\le\xi\le M$. Evaluate $\det(G-\xi I)$ to obtain
$$
 |z|^2=(\xi-L)(M-\xi)\frac{H-\xi}{W-\xi}.
$$
The ratio increases with $\xi$, and is at most $A=4/(4-K-2e)$ by the spectral and diagonal endpoints. Put $m_0=(L+M)/2$ and $r_0=(M-L)/2$. Then
$$
 |z|^2\le A\big[r_0^2-(\xi-m_0)^2\big],\qquad
 (G^2)_{uw}=(H+L+M-\xi)h+zg .
$$
Cauchy–Schwarz and $r_0\le1/2+e$ give the disk and imaginary bounds
$$
 |(G^2)_{uw}-(H+m_0)h|\le (1/2+e)\sqrt{h^2+A g^2},\qquad
 |\Im(G^2)_{uw}|\le(1/2+e)\sqrt A\,g .
$$
The other plane exchanges $h,g$ and negates the transverse term. These estimates allow either coupling to vanish. To form the radius $R_u$, bound $h^2+g^2$ first, then add $(A-1)g_+^2$. Use $R_v$ for the swapped radius. The center coefficient $H+m_0$ is within $2e$ of $31/2$. Intersect the resulting real and imaginary bounds with direct multiplication $(G^2)_{uw}=(x+W)h+cg$, where $x+W$ differs from $(31-k)/2+d_u$ by at most $2e$.

## Cofactors and trace rows

The [reference cofactor estimates](../../round35/identities/PROOF.md#entries-and-cofactors) give
$$
 50-5K\le(\operatorname{adj}G_0)_{vv}\le60,\qquad
 |(\operatorname{adj}G_0)_{uv}|\le5+5K/2 .
$$
Since both determinants are 300, the operator norm of the difference of the adjugates is at most $60e/(5-e)$ by comparing $300/\lambda$ on each common eigenray. Enlarge these bounds accordingly and intersect with direct bounds on $\Delta=xW-h^2$, $|m|=|hg-Wc|$. Also $n=xg-\bar c h=-(\operatorname{adj}G)_{vw}$. Translating the $v$ disk by $-\operatorname{tr}(G)g$ gives
$$
 \big||n|-m_0g\big|\le R_v .
$$
Intersect with the multiplication bounds on $|n|$.

For the additional joint trace rows bound $|(G^2)_{uv}|$ by $(11+K+2e)|c|_++h_+g_+$ and by
$$
 \sqrt{\max((11-15k_-)^2,(11-16K)^2)/4+176K}+(11+K+e)e .
$$
The radical is the [reference bound](../../round35/main/PROOF.md#choosing-the-projection). The error follows by summing the spectral changes bounded by $(2\lambda+e)e$ against the absolute products of the two eigenvector coordinates. Each such product is at most half the sum of their squared moduli, and the two reference diagonals sum to $11+k$.

## Exclusion and replay

In 102 boxes a [single projected plane](../../round35/qubit/PROOF.md#trace-tests-and-projected-fifth-outcomes) suffices. In the other 121 the remaining six table entries give $(100\alpha_u,100Z_u,n_u,100\alpha_v,100Z_v,n_v)$ in the original order. On each plane the checker partitions the corresponding reference coupling interval $[l,t]$ at $l+\lfloor j(t-l)/n_i\rfloor$ in integer thousandths. It requires the **same** cap $(\alpha_i,Z_i)$ across all those subboxes, allowing a different local form on each patch. The only skipped subboxes are proved empty by the reference test. The two cap pairs are exchanged for a swapped final projection.

The determinant normalization leaves the [same-outcome proof](../../round34/moment/PROOF.md#same-outcome-bounds) unchanged. The [support verifier](../supports.py) uses strict rational principal minors to prove
$$
 300|f_v|^2\ge \tau |(Gf)_w|^2-\kappa |(Gf)_u|^2
$$
for every ray of the fifth measurement. The [joint trace generator](../low/traces.py) uses the actual entry bounds above and the opposite cap. Each proposed row must pass its own rational inequalities. Reflections in either local Bloch plane may make the imaginary part of the respective second coupling nonnegative. Undoing the reflection preserves the modulus bounds used to pair the forms. The final projected sphere test uses a single orientation throughout the sum over the fifth measurement.

Run `python3 -B round36/main/verify.py` from the project directory. All input endpoints and square roots round outwards in millionths. The [checker](../cover.cpp) uses the [Round 35 closed-patch tests](../../round35/main/PROOF.md#exact-replay), including independent integer checks of every candidate slope in the `FAST` build. The first diagonal and coupling intercepts still have upper limits 8 and 3, so the [integer size bounds](../../round35/qubit/PROOF.md#replay) continue to apply. An unresolved patch or an uncovered parameter box fails the replay.
