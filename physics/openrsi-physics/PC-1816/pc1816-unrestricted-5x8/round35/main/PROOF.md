# A cover by the two couplings and the diagonal difference

Let $u,v$ be the perpendicular repeated rays and let $w$ complete the frame. In the perpendicular type 3 profile write
$$
 G=21\rho_A=5I+5aa^*+bb^*,\qquad \|a\|=\|b\|=1,\qquad a^*b=0.
$$
**For every marginal eigenbasis with $1/4\le k=10-G_{ww}\le3/5$, a perfect quantum strategy implies a perfect classical strategy.** The four bases through the repeated rays can have arbitrary complex companions. The fifth Alice measurement and every member of any finite family of Bob measurements can be arbitrary finite POVMs. The argument includes mixed states.

## Covering the physical domain

Swap the repeated rays so $d=(G_{uu}-G_{vv})/2\ge0$. Rephase them to put
$$
 G=\begin{pmatrix} x&c&h\\ \bar c&y&g\\ h&g&W\end{pmatrix},
 \quad h,g\ge0,\qquad x,y=(11+k)/2\pm d,\quad W=10-k .
$$
Put $Z=|b_w|^2$. The [spectral identities](../identities/PROOF.md#entries-and-cofactors) imply
$$
 0\le4Z\le k,\qquad h^2+g^2=k(5-k)-4Z,\qquad
 |c|^2=(1-k)^2/4+4Z-d^2.
$$
In particular the whole chart lies in $[0,13/8]^2\times[0,4/5]$ in coordinates $(h,g,d)$, since $h^2+g^2\le66/25<(13/8)^2$ and $y\ge5$. There is no condition relating $|a_u|^2$ and $|a_v|^2$.

For a closed box take $v_0\le h^2+g^2\le V_0$ from its corners. Reject a box if this interval misses $[15/16,66/25]$. The increasing functions $k(4-k), k(5-k)$ bound the sum from below and above, respectively. Thus intersect $[1/4,3/5]$ with
$$
 \left[5/2-\sqrt{25/4-v_0},\,2-\sqrt{4-\min(4,V_0)}\right].
$$
Call the resulting bounds $k_-,k_+$. Tighten each squared coupling by subtracting the interval of the other from $[k_-(4-k_-),k_+(5-k_+)]$. Cap the upper bound $V$ on their sum by $k_+(5-k_+)$.

For $(x,h)$ and $(y,g)$ the [two-dimensional interlacing conditions](../identities/PROOF.md#sharp-ranges-from-one-compression) give
$$
 5+\frac{h^2}{5-k}\le x\le
 \min\left(6+\frac{h^2}{4-k},\,10-\frac{h^2}{k}\right)
$$
and the same for $y,g$. The verifier therefore applies outward endpoint bounds to
$$
 \max\left(\frac{h^2}{5-k}-\frac{1+k}{2},-\frac{1-k}{2}-\frac{g^2}{4-k}\right)
 \le d\le
 \min\left(\frac{1+k}{2}-\frac{g^2}{5-k},\frac{1-k}{2}+\frac{h^2}{4-k},
           \frac{9-k}{2}-\frac{h^2}{k}\right).
$$
A strict reversal of endpoints proves emptiness. Before changing orientation, bound $|c|^2$ by $(1+k_+)^2/4-d_-^2$.

The [cell table](cells.txt) starts each line with the endpoints of $h,g,d$ in thousandths. The [driver](verify.py) forms the consecutive intervals on each axis using all the endpoints plus both domain limits. For each of the 528 products it checks containment in a listed box or proves emptiness by the above tests. Exactly 372 were covered by a listed box and 156 were empty by the interval tests. Every interval here and in the sphere checks is closed.

## Choosing the projection

The seventh integer in a row chooses the plane retained for the last test. A 1 exchanges $u,v$, so $(h,g,d)$ becomes $(g,h,-d)$ and $c$ becomes $\bar c$. All remaining formulas use the chosen orientation. The swap can put the larger coupling in the retained plane even when that plane has the smaller diagonal.

The first moments follow directly from the coordinate bounds. For second moments use
$$
 (G^2)_{uu}=\tfrac{61}2+5k+k^2/2+4Z+(11+k)d+h^2,\qquad
 (G^2)_{ww}=100-15k-4Z .
$$
Exchange $h,g$ and negate $d$ for the other diagonal. The repeated-coordinate lower bounds are at least 25. The [coupling disk](../identities/PROOF.md#bounds-independent-of-the-middle-weight) with $A=4/(4-k_+)$ gives
$$
 \left|(G^2)_{uw}-\tfrac{31}2 h\right|
 \le R_u=\tfrac12\sqrt{V+(A-1)g_+^2},\qquad
 |\Im(G^2)_{uw}|\le\tfrac12\sqrt A\,g_+ .
$$
Intersect these real and imaginary bounds with those from
$(G^2)_{uw}=((31-k)/2+d)h+cg$. Use the corresponding disk with radius $R_v$ for $(G^2)_{vw}$. In each local proof a reflection of the Bloch $y$ axis makes the imaginary part nonnegative. The paired bounds below use moduli or absolute errors, so the local forms may be reflected back independently. Real parts can have either sign.

For the joint trace test bound $|(G^2)_{uv}|$ by the smaller of the multiplication bound $(11+k_+)|c|_++h_+g_+$ and
$$
 \sqrt{\max((11-15k_-)^2,(11-16k_+)^2)/4+176k_+}.
$$
The latter follows by dropping a negative square from the spectral identity for this entry and using $704Z\le176k_+$.

For the same-outcome tests use $\Delta=xW-h^2$, $m=hg-Wc$ and $n=xg-\bar c h$. In addition to direct interval products,
$$
 50-5k_+\le\Delta\le60,\qquad |m|\le5+5k_+/2,\qquad
 \big|\,|n|-11g/2\,\big|\le R_v .
$$
These are the [cofactor bounds](../identities/PROOF.md#entries-and-cofactors). In the last one use $-n=(G^2)_{vw}-21g$. None of these bounds involves division by a coupling.

## From the four bases to the same fifth outcome

Suppose that there is no perfect classical strategy. Write a rank-one refinement of the fifth measurement as $\sum_f p_f ff^*=I$. For each Hermitian form $H$ with one negative eigenvalue admitting one selection in every old basis with nonnegative compression to the selected perpendicular, the [word test](../../round33/schur/PROOF.md#the-same-fifth-outcome) requires, when $T=\operatorname{tr}(GH)<0$,
$$
 T(Gf)^*H(Gf)+300f^*\operatorname{adj}(H)f\le0\quad\text{for every }f,\qquad
 T\operatorname{tr}(G^2 H)\le-300\sigma_2(H).
$$
The factor 300 is $\det G$ and $\sigma_2$ sums the three principal minors of order two. The selected word may depend on $H$ and $f$.

* In 104 boxes the last six integers are zero. The [ordinary forms](../../round34/moment/PROOF.md#necessary-tests-on-the-old-bases) on the retained plane suffice, using either the summed inequality or the projected fifth test below.
* In 112 boxes those integers are $(100\alpha_u,100Z_u,n_u,100\alpha_v,100Z_v,n_v)$ in the **original** order. Each plane is first checked on its own, dividing its coupling interval into $n_i$ closed subintervals with integer cuts $l+\lfloor(j/n_i)(r-l)\rfloor$ in thousandths. Each surviving subinterval must prove, for every pair of companion axes, an ordinary contradiction or a local form with diagonal $(\alpha_i,-1)$ and off-diagonal modulus at most $Z_i$. Only certified empty pieces may be skipped. The cap parameters are fixed across all pieces. After this check the two cap pairs are exchanged if the projection was exchanged.

In the second case the [joint Hermitian form](../../round34/moment/PROOF.md#coupling-the-two-forms) combines the two available local forms on the four bases. The [additional trace rows](../low/PROOF.md#additional-joint-trace-witnesses) can already contradict the summed inequality on some pairs of old axes. For the pointwise test [supports.py](../supports.py) implements the [same-outcome elimination](../../round34/moment/PROOF.md#same-outcome-bounds) with the above bounds on $\Delta,m,n$. Its use of $4g\Re(\overline{(Gf)_v}(Gf)_w)\le300|f_u|^2$ is valid also at $g=0$ by nonnegativity. Strict rational leading-minor checks give inequalities
$$
 300|f_v|^2\ge\tau |(Gf)_w|^2-\kappa |(Gf)_u|^2 .
$$

Write $N=|(Gf)_u|^2+|(Gf)_w|^2$ and use the Bloch vector $F$ of this projected pair when $N>0$. The inequalities give affine lower bounds on $300|f_v|^2/N$, with rows $(\tau-\kappa+(\tau+\kappa)F_z)/2$. Combine these with zero and the ordinary rows. The [closed sphere proof](../../round34/moment/PROOF.md#final-sphere-cover-and-replay) finds a Hermitian $K$ on the retained plane, extended by zero, whose affine function is strictly smaller than the maximum of the rows on the whole sphere and with $\operatorname{tr}(G^2K)>300$. Summing over fifth outcomes then gives
$$
 300\ge\sum_{N>0}p_f\,300|f_v|^2>\operatorname{tr}(G^2 K)>300 .
$$
The omitted directions contribute zero to the middle trace. Completeness guarantees some nonzero projection.

## Exact replay

Run `python3 -B round35/main/verify.py` from the project directory. The [sphere checker](../cover.cpp) uses the [integer tests and size bounds](../qubit/PROOF.md#replay) on all six unordered pairs of old cube faces and all six signed fifth faces. The extra trace directions are bounded by $10^6$ and the axial rows have $\kappa\le2000$, $\tau\le10$. Each axial slope loses less than one unit in scale $2^{14}$ through rounding, compensated by subtracting one unit from its rounded intercept. All interval inputs and square roots are directed outward in millionths.

The `FAST` build tries the previously successful slope on the next patch and uses a smaller grid to propose new directions. Each proposed slope must pass both the strict trace test for the current cell and the full integer sphere check for the current patch. For $c>0$ the test of $c\|p\|+a\cdot p>0$ uses the tangent at the summed corners. Every corner has positive dot product with that sum, since each free coordinate on a dyadic face interval has constant weak sign or the interval is the full symmetric one. For $c\le0$ concavity suffices. An unresolved patch fails the replay at the depth limit. No success depends on a floating-point tolerance.
