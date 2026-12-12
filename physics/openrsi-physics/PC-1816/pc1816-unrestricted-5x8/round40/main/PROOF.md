# The entire lower range including a repeated eigenvalue

Let $u,v$ be the two perpendicular rays in Alice's four projective qutrit bases, each used twice, and let $w$ complete the frame. The four companion bases are arbitrary complex bases. The fifth Alice measurement may be any finite POVM, as may each of any finite number of Bob measurements. The state may be pure or mixed.

**Theorem.** Scale the Alice marginal to a matrix $G$ of determinant 300, with eigenvalues $L\le M\le H$. Put $\eta=M-L$ and $t=H-G_{ww}$. A perfect quantum strategy implies a perfect classical strategy whenever
$$
 10.047\le H\le10.147,\qquad 0\le\eta\le0.646,\qquad 0\le t\le3/4.
 \tag{1}
$$
The [upper theorem](../upper/PROOF.md) covers $t\ge3/4$ under the weaker spectral bounds $H\le10.2$, $\eta\le1.1$. Hence the two proofs cover **every eigenbasis**, with an overlap at the endpoint. Every displayed decimal is rational.

## Spectral reduction and the boundary $\eta=0$

Assume there is no perfect classical strategy. Order $u,v$ by descending diagonal and rephase them to write
$$
 G=\begin{pmatrix}x&c&h\\\bar c&y&g\\h&g&W\end{pmatrix},
 \quad W=H-t,\quad h,g\ge0,\quad d=(x-y)/2\ge0.
$$
Neither this ordering nor the phase choice constrains the companion bases. The [Round 38 population theorem](../../round38/plane/PROOF.md#the-three-covers) gives $x,y<3W/4$. The separate [linear inequality](../point/PROOF.md) from this round is unnecessary for (1).

Throughout (1) the determinant fixes the sum of the lower eigenvalues. With $A=L+M$,
$$
 A=\sqrt{1200/H+\eta^2},\qquad L=(A-\eta)/2,\qquad M=(A+\eta)/2 .
$$
Both eigenvalues decrease with $H$. Since $\eta/A<1$, $L$ decreases with $\eta$ and $M$ increases. For endpoints $B_-=10.047$, $B_+=10.147$ and $e=0.646$ this yields
$$
 \frac{\sqrt{1200/B_++e^2}-e}{2}\le L\le\sqrt{300/B_-},
 \qquad
 \sqrt{300/B_+}\le M\le\frac{\sqrt{1200/B_-+e^2}+e}{2}.
$$
The two individual intervals overlap. The [chart](chart.py) keeps $0\le\eta\le e$ separately. It rounds square roots outward by integer square root in millionths. For $T=H-L$ and $R=H-M$ this gives
$$
 R\ge R_0=4.2500625,\qquad T\le T_1=5.0230085,\qquad W>M .
$$

Write the squared projections of $w$ on an ordered orthonormal eigenbasis as $(s-Z,Z,1-s)$. When $L=M$ choose any orthonormal pair in the lower eigenspace. Then
$$
 t=T(s-Z)+RZ,\qquad
 \nu=h^2+g^2=(G^2)_{ww}-W^2=t(T-t)-\eta RZ .
$$
These equations depend only on $s$ at equality. Since $0\le RZ\le t$,
$$
 t(R_0-t)\le\nu\le t(T_1-t),\qquad s\le t/R_0,\qquad
 d\le(\eta+t)/2 .
$$
The last inequality follows from $x+y=A+t$ and $y\ge L$. The two bounding parabolas increase on $[0,3/4]$. Thus $h,g\le1.85$ and $d\le0.698\le0.725$. [verify.py](verify.py) checks these bounds, the signs needed for the roots, and the overlap with the upper theorem.

## Closed boxes for the entries of $G$

The first six columns of [cells.txt](cells.txt) give lower and upper endpoints for $h,g,d$ in thousandths. The [partition sweep](../../round37/replay.py) includes both domain endpoints and every table cut. Of 864 elementary products, 625 are covered by the 284 boxes and 239 violate a necessary bound.

For each box take lower and upper corner sums $v,V$ for $\nu$. Reject $v>(3/4)(T_1-3/4)$. The admissible $t$ interval is enclosed by intersecting $[0,3/4]$ with
$$
 \left[T_1/2-\sqrt{T_1^2/4-v},\
 R_0/2-\sqrt{\max(0,R_0^2/4-V)}\right].
$$
Use the resulting endpoints $k,K$ to intersect $\nu$ with $[k(R_0-k),K(T_1-K)]$. Bound each squared coupling again by subtracting the other squared coupling interval.

For $i=u,v$ let $(x_i,h_i,d_i)$ equal $(x,h,d)$ or $(y,g,-d)$ respectively, and let $j$ be the other repeated coordinate. Interlacing on $(i,w)$ implies
$$
 L+\frac{h_i^2}{T-t}\le x_i=\frac{A+t}2+d_i
 \le \min\left(M+\frac{h_i^2}{R-t},H-\frac{h_i^2}{t}\right).
$$
At $t=0$ both couplings vanish and $x_i\le H$ replaces the last quotient. The code uses that quotient for $u$ with denominator $K$ only when $K>0$. Intersect these bounds with $d\le3(B_+-k)/4-(A_-+k)/2$. Only strictly reversed intervals justify discarding a box. Finally
$$
 |c|^2=(t-\eta)^2/4+\eta RZ-d^2\le(t+\eta)^2/4-d^2 .
$$
This follows by comparing the traces of $G^2$. No choice of phase for $c$ is assumed.

## Second moments and cofactors

The [Round 39 derivation](../../round39/main/PROOF.md#enclosing-a-closed-cell) applies with the new endpoints above. In particular $J=300/H+\eta^2/2$ decreases with $H$ and $C=H+A/2$ increases since $H^2 A>300$. Both increase with $\eta$. Use all three identities
$$
\begin{aligned}
 (G^2)_{ii}&=x_i^2+h_i^2+|c|^2\\
 &=J+Lt+t^2/2+\eta RZ+(A+t)d_i+h_i^2\\
 &=J+Ht-t^2/2+(A+t)d_i-h_j^2 .
\end{aligned}
$$
The $ww$ entry is $W^2+\nu$ and lies between $H^2-(H+M)t$ and $H^2-(H+L)t$. With $B=R_0/(R_0-K)$ one also has
$$
 |(G^2)_{iw}-C h_i|\le r_i=\frac{\eta}2\sqrt{\nu+(B-1)h_j^2},
 \qquad |\Im(G^2)_{iw}|\le\frac{\eta}2\sqrt{B}\,h_j.
$$
Indeed for $\nu>0$ rotate the repeated plane into the coupling direction and its perpendicular. The latter has diagonal $\xi\in[L,M]$ by interlacing. The squared modulus of the mixing entry in that plane is $(\xi-L)(M-\xi)(H-\xi)/(W-\xi)$. Bounding the last ratio by $B$ gives the [disk by Cauchy–Schwarz](../../round37/main/PROOF.md#using-the-determinant-to-bound-the-second-moments). For $L=M$, $\xi=L$ and the mixing entry vanishes. For $\nu=0$ the original two off-diagonal entries vanish directly. These estimates require no division by $\eta$.

The [cofactor bounds](../../round37/main/PROOF.md#bounding-the-remaining-entries) use $S=K/R_0$ as an upper bound on the top weight of any unit vector in the repeated plane. For example
$$
 300((1-S)/M+S/H)\le xW-h^2\le300/L,\qquad
 |hg-Wc|\le (H\eta+SLR)/2 .
$$
The chart combines these with direct triangle estimates and the translated disk $\big||xg-\bar c h|-Ag/2\big|\le r_v$. The positive lower bound on $xW-h^2$ allows elimination of the opposite coordinate even for a repeated eigenvalue.

## From boxes to all measurements

For a perfect quantum strategy with no perfect classical strategy every Alice word must be excluded by a Bob input. Otherwise Bob could pick a compatible output at every input. The conditional matrices associated with an excluding input sum to the marginal and can be grouped by the selected Alice rays they annihilate. This is still necessary after refining the fifth measurement as $\sum_f p_f ff^*=I$.

Take a Hermitian form $F$ with one negative eigenvalue. Suppose for each old basis there is a choice whose perpendicular has positive semidefinite compression of $F$. For $T_F=-\operatorname{tr}(GF)>0$, the [determinant test](../../round38/plane/PROOF.md#a-necessary-condition-at-each-fifth-outcome) requires
$$
 -T_F(Gf)^*F(Gf)+300 f^*\operatorname{adj}(F)f\le0,\qquad
 T_F[-\operatorname{tr}(G^2F)]\le -300\sigma_2(F).
$$
The latter inequality sums the first over the refinement, with $\sigma_2$ the sum of second-order principal minors. Each form can use different old selections. Every such test must hold for each **same fifth ray** $f$.

Column seven of the table chooses which plane to retain, with 1 meaning exchange $u,v$ and send $(h,g,c,d)$ to $(g,h,\bar c,-d)$. For the retained plane, now called $(u,w)$, use the [Round 39 Bloch test](../../round39/main/PROOF.md#testing-the-companion-bases-and-fifth-measurement). For example, if
$$
 F=\begin{pmatrix}-\ell_z-r&\ell_x+\mathrm i\ell_y\\
                   \ell_x-\mathrm i\ell_y&\ell_z-r\end{pmatrix},
 \quad \ell_z\ge r\ge0,\quad \Delta=\|\ell\|^2-r^2>0 ,
$$
extend by zero on $v$. For both old companion axes $a$ on this plane, $|\ell\cdot a|\ge r$ allows selecting the mate of a vector with nonnegative expectation. Selecting $u$ twice in the other two bases works because $F_{ww}\ge0$. A product of the two negative traces strictly exceeding $300\Delta$ excludes the axes.

For $N=|(Gf)_u|^2+|(Gf)_w|^2>0$ let $P$ be the unit Bloch vector of that pair with $w$ north. Zero, the ordinary rows $b(r-\ell\cdot P)/\Delta$ for $0<b\le T_F$, and the seven affine minorants of
$$
 h\big(P_x+\sqrt{P_x^2+P_y^2}\big)
$$
from equatorial directions all bound $300|f_v|^2/N$ from below. In 132 boxes one plane suffices.

In the remaining 152 boxes the last six columns specify $(100\alpha_u,100Z_u,n_u,100\alpha_v,100Z_v,n_v)$ before the swap. On each plane the checker subdivides that coupling's interval $[l,r]$ at $l+\lfloor j(r-l)/n_i\rfloor$ in table units. Each piece must be empty by the interval tests or yield for every axis pair a trace contradiction or an admissible local form with diagonal $(\alpha_i,-1)$ and off-diagonal modulus at most $Z_i$. The [joint trace tests](../../round35/low/PROOF.md#additional-joint-trace-witnesses) use the opposite local bound with a new candidate on the retained plane. The [two-endpoint test](../../round37/strong/PROOF.md) combines both local bounds with the equatorial directions on the opposite plane, giving additional inequalities
$$
 300 |f_v|^2\ge \tau |(Gf)_w|^2-\kappa |(Gf)_u|^2 .
$$
The final test uses the full box. In particular a local subdivision never narrows the bounds used for a different fifth outcome.

On each pair of axis patches without a trace contradiction, the checker certifies a single Hermitian matrix $K_*$ supported on $(u,w)$ with $\operatorname{tr}(G^2K_*)>300$. Its expectation is strictly below the maximum of the lower bounds on the entire projected sphere. Multiplying by $p_f N$ and summing would imply
$$
 300\ \ge\sum_{N>0}300p_f |f_v|^2\
 >\sum_f p_f(Gf)^*K_*(Gf)=\operatorname{tr}(G^2K_*)>300 .
$$
Zero projections have zero contribution to the trace, and at least one projection is nonzero by completeness and invertibility. This contradiction proves (1).

## Replay

Run `python3 -B round40/main/verify.py` for the lower cover. The [combined replay](../verify_all.sh) also verifies the earlier population result, both upper ranges, the new separate population inequality and the spectral conversion. The [unchanged sphere checker](../../round39/cover.cpp) uses [integer comparisons on closed cube faces](../../round39/main/PROOF.md#exact-replay), with depths at most 11 on each old axis and 8 on the projected fifth sphere. The [common driver](../../round37/replay.py) rounds the marginal bounds outward in millionths. All correlation corrections are zero. Floating point may propose a witness, while an uncovered patch at the depth limit fails the check.
