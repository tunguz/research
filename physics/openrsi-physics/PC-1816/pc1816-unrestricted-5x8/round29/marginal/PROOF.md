# Joint bounds on the spectrum and coherence

Let $v$ be the repeated eigenray, $u$ the other repeated ray, and $w$ their common perpendicular. Write $C=G|_{(u,w)}$ and denote its eigenvalues by $\lambda_-\le\lambda_+$. For every viable trace-one marginal,
$$
 \frac{7}{50}<G_{vv}<\frac6{19},\qquad
 \frac{\lambda_+}{\lambda_-}<3,\qquad
 \frac{\lambda_{\max}(G)}{\lambda_{\min}(G)}<4,\qquad
 \tau=\frac{|G_{uw}|^2}{G_{uu}G_{ww}}<\frac3{40}.
$$
These tests allow both pairs of arbitrary complex companion bases, any finite fifth POVM and any finite number of Bob settings. The largest-coordinate bound in Round 27 excludes $v$ carrying a largest eigenvalue, since $G_{vw}=0$. Singular marginals are already excluded. [Earlier coordinate and rank bounds](../../round27/README.md)

## Normalization and choices of old words

Scale $\lambda_+$ to one, put $r=\lambda_-/\lambda_+$ and let $s$ be the eigenvalue on $v$ in this normalization. Thus $0<r\le1$ and $0<s<1$. Let $p$ be the squared $u$ overlap of a top block eigenray. Rephase $u$ to make $G_{uw}=h\ge0$. Use
$$
 a=r+(1-r)p,\quad d=1-(1-r)p,\quad h=(1-r)\sqrt{p(1-p)},\quad D=\det G=rs.
$$
Here $a=G_{uu}$ and $d=G_{ww}$. Write $a_2=(G^2)_{uu}=r^2+(1-r^2)p$ and $d_2=(G^2)_{ww}=1-(1-r^2)p$. At trace one the repeated-ray eigenvalue is $s/(1+r+s)$.

For any old word whose four perpendiculars admit a Hermitian $H$ with one negative eigenvalue, viability implies
$$
 TS\le-D\sigma_2(H)\quad\text{if}\quad T=\operatorname{tr}(GH)<0,
 \qquad S=\operatorname{tr}(G^2H).
$$
This is the fifth-outcome determinant inequality summed against the positive weights of a rank-one refinement. The uniform traceless test further gives $(a+d)[4h^2+(a-d)_+^2]\le D$. [Trace identity](../../round28/ceiling/PROOF.md) · [Traceless test](../../round28/anchor/PROOF.md)

Each of the two companion planes contains two qubit bases. Call the amplitude slope of the ray nearer its anchor $t\in[0,1]$, so that the ray has coordinates proportional to $(1,t e^{i\phi})$ in that plane. The two-slope lemma says that, for $P\ge1/2$, if the larger slope squared exceeds $1/(4P)$, the planar form with diagonal $(-1,0)$ admits a choice from both companion pairs at some coupling of modulus $\sqrt P$. The repeated ray in that plane can be used in the other two bases. [Two-slope lemma](../../round27/planar/PROOF.md)

Apply this first in $(v,w)$, where $G_{vw}=(G^2)_{vw}=0$. If $s^3/D>1/2$, take $P$ just below $s^3/D$. The trace product would be $s^3>DP$. Thus the larger squared slope is at most $V=D/(4s^3)$, by taking the limit. Otherwise use $V=1$. When the squared slopes are at most $V$, the planar diagonal $(-1,V)$ gives $-T=s-Vd$ and $-S=s^2-Vd_2$. If both are positive their product must be at most $DV$.

In $(u,w)$ choose any $z_0\ge1/\sqrt2$ such that
$$
 a-2z_0h>0,\qquad a_2-2z_0(a+d)h>0,\qquad
 (a-2z_0h)(a_2-2z_0(a+d)h)>Dz_0^2 .
$$
These are bounds on the two negative traces at coupling modulus $z_0$ for every phase. The squared slopes in this plane are therefore bounded by $U=1/(4z_0^2)$, with $U=1$ always available. A diagonal test then uses $a-Ud$ and $a_2-Ud_2$.

Finally choose $z\ge0$ and take $H$ with diagonals $(A,B,-1)$, its sole coupling $H_{uw}=-z$, and
$$
 A=\min(1,U+2\sqrt U\,z),\qquad B=V(1+z^2/A).
$$
The plane $(u,w)$ has nonnegative trace at the first choice $A=1$. At the second choice its nearer-to-$u$ companion has nonnegative expectation for every slope and phase in the cell. Select its mate. For the bases through $u$, eliminate the positive entry $A$. The remaining Schur complement on $(v,w)$ is diagonal with entries $B,-1-z^2/A$. The nearer-to-$v$ companion has nonnegative expectation, so again its mate can be selected. The form has one negative eigenvalue. Its two negative traces and determinant cost are
$$
 d+2zh-Aa-Bs,\qquad d_2+2z(a+d)h-Aa_2-Bs^2,\qquad
 -\sigma_2(H)=A+B+z^2-AB .
$$
The sign of the coupling exploits the same marginal that determined the two slope bounds.

## Exact covers

The first verifier bisects the closed unit cube of $(r,s,p)$ until the box either satisfies all four preliminary inequalities $r>1/3$, $s>2/11$, $9s>1+r$ and $13s<6(1+r)$, or has an exclusion from the old-word tests above. It uses exact fractions and outward square-root bounds. Bisection for $z_0$ only retains values proved to satisfy the strict inequalities. Increasing the second candidate for $A$ slightly by rounding its square root upward preserves its old-slot test, and $B$ is calculated from the actual chosen $A$. There are 8,527 closed leaves. The last two preliminary inequalities give $1/10<G_{vv}<6/19$ before the joint test. [Population and slope verifier](verify.py)

The second verifier uses $1/3<r<8/9$ and $0\le p<1/4$, combining the first cover with the independent block-axis theorem. A Bloch-axis certificate at scale $b=1/s$ in that theorem excludes all higher $b$ at the same shape. Indeed for its coherent-plane form the negative traces before scaling depend only on the block. After scaling, their product grows as $b^3$ while the determinant cost grows as $b^2$. [Axis certificate and its exact direction covers](../spectrum/PROOF.md)

* For the condition number, test all $0<s\le1/4$ at once with the slope tests or with the angular test at $b=4$. All 79 closed shape cells are excluded for this range. Since $r>1/3$, every remaining spectrum $(1,r,s)$ has condition number strictly less than four.
* For the coherence, $\tau=(1-r)^2p(1-p)/[r+(1-r)^2p(1-p)]$. On the present chart its upper bound uses the smallest $r$ and largest $p$ in a box. If that upper bound reaches $3/40$, the verifier either excludes the entire shape with the two-plane angular test or sweeps the allowable $s$ interval in closed slabs. It uses the slope tests on a whole slab or a coherent-plane angular certificate at its upper $s$ endpoint, which covers all remaining smaller $s$. All 64 closed shape cells pass. [Joint spectral and coherence verifier](joint.py)

Two further scale projections sharpen the conclusions. If $s\le3p$, its upper bound in a shape cell is $3p_{\max}$. If the trace-one repeated population is at most $7/50$, then $s\le 7(1+r_{\max})/43$. For either hypothesis the checker first removes $s\le1/4$ by the condition-number result, then tests the full proposed interval by the slope or angular witnesses. The respective 93 and 56 closed cells give $3p<s$ and $G_{vv}>7/50$. Since $r>1/3$ and $s<1$, the smaller block eigenvalue at trace one is $r/(1+r+s)>1/7$. Consequently **every eigenvalue of the full trace-one marginal exceeds $7/50$**. [Joint verifier](joint.py)

Together with $|G_{uw}|/G_{ww}>3/400$ and $G_{ww}/G_{uu}>35/33$, this gives the single-convention interval $21/352000<\tau<3/40$. [Lower coherence bound](../disks/PROOF.md) · [Coordinate ratio](../spectrum/PROOF.md)
