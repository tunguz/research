# The lower range with bounds conditional on the companion axes

Let $u,v$ be perpendicular rays, each in two of Alice's four projective qutrit bases, and let $w$ complete the frame. Take arbitrary complex companion bases, a finite fifth Alice POVM and any finite family of finite Bob POVMs. The state can be pure or mixed. Let $G$ be Alice's marginal rescaled to determinant 300, with eigenvalues $L\le M\le H$.

**Theorem.** A perfect quantum strategy implies a perfect classical strategy whenever
$$
 9.42\le H\le10.047,\qquad 0\le\eta=M-L\le0.646,\qquad
 0\le t=H-G_{ww}\le3/4. \tag{1}
$$
Every decimal denotes a rational number. The proof includes a repeated lower eigenvalue. It needs no population bound from an earlier exclusion. The [Round 40 upper theorem](../../round40/upper/PROOF.md) handles $t\ge3/4$ and the [Round 40 lower theorem](../../round40/main/PROOF.md) continues (1) up to $H=10.147$.

## Enclosing all eigenbases

Order the repeated rays by decreasing diagonal and choose their phases to write
$$
 G=\begin{pmatrix}x&c&h\\\bar c&y&g\\h&g&W\end{pmatrix},\quad
 d=(x-y)/2\ge0,\quad h,g\ge0,\quad W=H-t.
$$
There is no phase restriction on $c$. Put $A=L+M$, $R=H-M$ and $T=H-L$. The determinant gives
$$
 A=\sqrt{1200/H+\eta^2},\quad L=(A-\eta)/2,\quad M=(A+\eta)/2.
$$
On each height interval $[B_-,B_+]$ use the endpoints of $H$ and $\eta\in[0,e]$, $e=0.646$. Both $L,M$ decrease with $H$. At fixed $H$, $L$ decreases with $\eta$ and $M$ increases. In particular
$$
 R\ge R_0=B_--(\sqrt{1200/B_-+e^2}+e)/2,\quad
 T\le T_1=B_+-(\sqrt{1200/B_++e^2}-e)/2 .
$$
The [chart](chart.py) takes outward bounds for these expressions and checks $R_0>2(3/4)$, so $W>M$.

Write the eigenbasis weights of $w$ in ascending eigenvalue order as $(s-Z,Z,1-s)$. In a repeated eigenspace use any orthonormal pair. Expanding the first two moments gives
$$
 t=T(s-Z)+RZ,\qquad
 \nu=h^2+g^2=(G^2)_{ww}-W^2=t(T-t)-\eta RZ.
$$
As $RZ\le t$, we have $s\le t/R_0$ and
$$
 t(R_0-t)\le\nu\le t(T_1-t),\qquad d\le(\eta+t)/2
$$
where $x+y=A+t$ and $y\ge L$ give the last bound. Both parabolas increase here. This proves the outer domain $[0,1.85]^2\times[0,0.725]$ for $(h,g,d)$, including zero couplings and ties.

For a box let $v,V$ be the lower and upper corner sums of the squared couplings. Discard $v>(3/4)(T_1-3/4)$. Intersect $[0,3/4]$ with
$$
 [T_1/2-\sqrt{T_1^2/4-v},\ R_0/2-\sqrt{\max(0,R_0^2/4-V)}]
$$
to get $[k,K]$. Bound $\nu$ again by $[k(R_0-k), K(T_1-K)]$ and each squared coupling by subtracting the other squared coupling interval. Only strictly reversed intervals justify rejection.

For $i=u,v$ put $(x_i,h_i,d_i)=(x,h,d),(y,g,-d)$ respectively. Interlacing of the compression to $(i,w)$ gives
$$
 L+\frac{h_i^2}{T-t}\le x_i=\frac{A+t}{2}+d_i
 \le \min\left(M+\frac{h_i^2}{R-t}, H-\frac{h_i^2}{t}\right).
$$
Apply the first two inequalities in both orientations to bound $d$. The last upper bound for $u$ uses denominator $K$ when $K>0$. At $t=0$ both couplings vanish, so this weaker inequality still holds. Comparing traces of $G^2$ yields
$$
 |c|^2=(t-\eta)^2/4+\eta RZ-d^2\le(t+\eta)^2/4-d^2 .
$$
Compute this before any swap of the projection plane. All roots are rounded outwards using integer square root in millionths. The remaining chart arithmetic uses fractions.

## Bounds for the two planes

The [second moment calculation](../../round37/main/PROOF.md#using-the-determinant-to-bound-the-second-moments) applies with the actual $t$. Set $J=300/H+\eta^2/2$, $C=H+A/2$. At fixed $\eta$, $J$ decreases and $C$ increases with $H$ since $H^2A>300$. Both increase with $\eta$. For $j$ the other repeated coordinate intersect the bounds from
$$
\begin{aligned}
 (G^2)_{ii}
 &=x_i^2+h_i^2+|c|^2\\
 &=J+Lt+t^2/2+\eta RZ+(A+t)d_i+h_i^2\\
 &=J+Ht-t^2/2+(A+t)d_i-h_j^2,\\
 (G^2)_{ww}&=W^2+\nu\in[H^2-(H+M)t,H^2-(H+L)t].
\end{aligned}
$$
Use signed endpoints for $(A+t)d_i$ and $0\le RZ\le t$. With $B=R_0/(R_0-K)$ the off-diagonal bounds are
$$
 |(G^2)_{iw}-Ch_i|\le r_i=\tfrac{\eta}{2}\sqrt{\nu+(B-1)h_j^2},\qquad
 |\Im (G^2)_{iw}|\le\tfrac{\eta}{2}\sqrt B\,h_j.
$$
Indeed for $\nu>0$ rotate the repeated plane to the coupling direction and its perpendicular. The perpendicular diagonal $\xi$ lies in $[L,M]$ by interlacing. Evaluating the characteristic polynomial at $\xi$ gives squared mixing modulus
$$
 (\xi-L)(M-\xi)\frac{H-\xi}{W-\xi}
 \le B\big(\eta^2/4-(\xi-A/2)^2\big).
$$
Rotate back and use Cauchy–Schwarz. At $\nu=0$ both off-diagonal entries vanish, and at $\eta=0$ the displayed mixing modulus vanishes. Also use $(G^2)_{uw}=(C-t/2+d)h+cg$ and its counterpart with $u,v$ exchanged.

The top weight of any unit vector in the repeated plane is at most $S=K/R_0$. Apply the [cofactor and compression bounds](../../round37/main/PROOF.md#bounding-the-remaining-entries) in the chosen orientation,
$$
\begin{aligned}
 |(G^2)_{uv}|&\le[A\eta+S(H^2-M^2)]/2,\\
 300((1-S)/M+S/H)&\le xW-h^2\le300/L,\\
 |hg-Wc|&\le(H\eta+SLR)/2,\qquad
 \big||xg-\bar c h|-Ag/2\big|\le r_v .
\end{aligned}
$$
Intersect these with the direct triangle estimates. The last bound follows from the disk at $v$ since $xg-\bar c h=(A+H)g-(G^2)_{vw}$. None of the bounds divides by $\eta$.

## Testing one fifth outcome in both planes

Suppose there is no perfect classical strategy. Each Alice word must be excluded at some Bob input, since otherwise Bob could select a compatible output at each input. For an excluding input, the positive conditional matrices sum to $G$ and each annihilates at least one of the selected Alice rays. This necessity persists when refining the fifth measurement as $\sum_f p_f ff^*=I$ with unit $f$ and $p_f>0$.

Let $F$ have exactly one negative eigenvalue and admit an outcome in each old basis on whose perpendicular $F$ is positive semidefinite. When $T_F=-\operatorname{tr}(GF)>0$ the [word determinant test](../../round38/plane/PROOF.md#a-necessary-condition-at-each-fifth-outcome) implies
$$
 -T_F(Gf)^*F(Gf)+300 f^*\operatorname{adj}(F)f\le0,\qquad
 T_F[-\operatorname{tr}(G^2F)]\le -300\sigma_2(F).
$$
The second inequality sums the first, with $\sigma_2$ the sum of principal minors of size two. Different forms may choose different old outcomes. For each fixed fifth ray $f$, **all their inequalities hold simultaneously**.

After a possible exchange of the repeated rays, retain the plane $(u,w)$. On that plane use
$$
 F(\ell,r)=\begin{pmatrix}
 -\ell_z-r&\ell_x+\mathrm i\ell_y\\
 \ell_x-\mathrm i\ell_y&\ell_z-r
 \end{pmatrix}.
$$
For each of its two companion axes $a$, the condition $|\ell\cdot a|\ge r$ makes one vector's expectation nonnegative. Select its mate. For an ordinary test take $\ell_z\ge r\ge0$ and $\Delta=\|\ell\|^2-r^2>0$. Extend the form by zero on $v$ and select $u$ twice in the other two bases. The summed test gives a contradiction if the product of the two negative traces exceeds $300\Delta$.

Write $(p,q,z)=Gf$ and $N=|p|^2+|z|^2$. For $N>0$ put
$$
 P=(2\Re(\bar p z),-2\Im(\bar p z),|z|^2-|p|^2)/N .
$$
On this unit sphere $300|f_v|^2/N$ is bounded below by zero, by $b(r-\ell\cdot P)/\Delta$ for $0<b\le T_F$, and by the [seven equatorial minorants](../../round39/main/PROOF.md#testing-the-companion-bases-and-fifth-measurement) of $h(P_x+\sqrt{P_x^2+P_y^2})$. Simultaneously reflecting all imaginary coordinates allows $\Im(G^2)_{uw}\ge0$. All axis choices are still covered, and the other plane's local bound uses only a modulus.

For 125 cells these one-plane tests suffice. In the other 277 cells, obtain in each plane either a trace contradiction or an admissible local form
$$
 L_i=\begin{pmatrix}\alpha_i&\zeta_i\\\bar\zeta_i&-1\end{pmatrix},
 \qquad |\zeta_i|\le Z_i,\qquad i=u,v.
$$
Here admissible means that a vector in each of the two companion bases has nonnegative expectation of the block. The [joint construction](../../round34/moment/PROOF.md#coupling-the-two-forms) combines the two blocks so its Schur complements are positive multiples of the corresponding blocks. This yields a form with one negative eigenvalue admitting all four choices. There are two ways to use this information.

* The [joint trace tests](../../round35/low/PROOF.md#additional-joint-trace-witnesses) use the opposite bound with further local candidates on the retained plane. The [generator](../../round37/traces.py) checks a strict summed contradiction for each such candidate, conditional on both retained axes accepting it.
* The [two-endpoint proof](../../round37/strong/PROOF.md) uses both local bounds and the equatorial inequality on the opposite plane. With the cofactor estimates above, [supports.py](../../round37/strong/supports.py) bounds the negative trace away from zero and checks positive definiteness of a quadratic at each endpoint of the adjugate multiplier. Each certified pair $(\kappa,\tau)$ gives
$$
 300|f_v|^2\ge \tau |z|^2-\kappa |p|^2,\qquad
 \frac{300|f_v|^2}{N}\ge\frac{\tau-\kappa+(\tau+\kappa)P_z}{2}.
$$

## Additional bounds conditional on the retained axes

Call the pair $(\alpha_i,Z_i)$ bounding a local block a cap. A single cap valid for all retained axis pairs can give weak inequalities on some of them. In 77 cells the [driver](verify.py) tries twelve alternative retained-plane caps. It keeps the opposite-plane cap unchanged. For each proposal it repeats the two-endpoint test on the full marginal box. A failed proposal supplies no inequalities. A successful one supplies inequalities **only where an admissible block with that cap exists**.

For a proposed pair $(a,b)=(100\alpha,100Z)$ try 128 integer directions with
$$
 \ell=(X,Y,-100(100+a)),\qquad r=100(100-a),\qquad X^2+Y^2\le(200b)^2.
$$
Then $F(\ell,r)/20000$ has diagonal $(\alpha,-1)$ and off-diagonal modulus at most $Z$. The [kernel](cover.cpp) checks the radius and tests $|\ell\cdot a_i|\ge r$ on each closed axis patch. Both patches must accept the **same** direction, though the sign may differ. The unit-vector inequality follows from the four corners with one sign per patch by concavity of $\pm\ell\cdot p-r\|p\|$ before radial projection. Hence the proposed local block is admissible everywhere on that patch pair.

Each proposal occupies two 64-bit words in each axis mask. A nonzero intersection in either word enables the first matching proposal's rows on that pair alone. These words are separate from the prefix of trace tests. Padding has zero direction and threshold one, so it never matches. A conditional match by itself proves no contradiction. If none matches, only the common rows and ordinary forms are available.

## Summation and replay

For every pair of retained axis patches without a trace contradiction, the verifier finds a Hermitian matrix $K_*$ supported on $(u,w)$ with $\operatorname{tr}(G^2K_*)>300$. The expectation of this one matrix lies strictly below the maximum of the applicable rows everywhere on the projected sphere. Multiply by $p_f N$ and sum to get
$$
 300\ge\sum_{N>0}300p_f |f_v|^2
 >\sum_f p_f(Gf)^*K_*(Gf)=\operatorname{tr}(G^2K_*)>300 .
$$
Zero projections contribute zero to the trace and at least one projection is nonzero by completeness and invertibility. This contradiction proves (1).

Run `python3 -B round41/main/verify.py` from the project directory. The [archive](cells.txt) uses 16 integer columns.

| Columns | Meaning |
|---|---|
| 1–8 | Endpoint pairs of $H,h,g,d$ in thousandths |
| 9 | 1 exchanges $(u,v)$ and sends $(h,g,c,d)$ to $(g,h,\bar c,-d)$ for the final projection |
| 10–15 | $(100\alpha_u,100Z_u,n_u,100\alpha_v,100Z_v,n_v)$ before exchange, or all zero for one plane |
| 16 | 1 enables conditional caps |

The checker sweeps all closed products of table cuts and outer endpoints, with a height split at $9.76$. The 402 cells cover 1,226 elementary products and 502 others are impossible by the interval tests. For each local proof the coupling interval $[l,r]$ in table units is subdivided at $l+\lfloor j(r-l)/n_i\rfloor$. Each piece must be empty or prove the local alternative everywhere. The final projection always uses the original cell.

The [integer checks](../../round39/main/PROOF.md#exact-replay) cover both unordered axes on three positive cube faces apiece and the fifth projection on all six signed faces. Depth limits are 11 per axis and 8 on the fifth sphere. Any unresolved patch fails verification. New conditional directions have components at most 20,000, so the axis dot products are bounded by $3\cdot 2048\cdot 20000$. Squared comparisons use signed 128-bit arithmetic. For the axial rows the largest numerator is at most $2^{14}(1000+100\cdot2000)$ in signed 64-bit arithmetic. The kernel floors the slope and intercept and subtracts one additional intercept unit for the possible slope error. Floating point only proposes directions and witnesses. All acceptance tests use rational or integer arithmetic.
