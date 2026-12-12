# Spectral perturbations near the common perpendicular

Let $u,v$ be the perpendicular repeated rays and let $w$ complete the frame. Alice has two projective bases through each repeated ray, with arbitrary complex companions, and a fifth finite POVM. The shared state may be mixed. Scale Alice's marginal by a positive scalar to give a matrix $G$ with determinant $300$. Let its eigenvalues in increasing order be $5+\delta_1,6+\delta_2,10+\delta_3$. With $a,b$ unit eigenvectors for the largest and middle eigenvalues, define
$$
 G_0=5I+5aa^*+bb^*,\qquad k=10-(G_0)_{ww}.
$$

**Theorem.** For $|\delta_i|\le\epsilon=1/50$ and $0\le k\le1/4$, a perfect quantum strategy admits a perfect classical strategy. This holds for any finite number of finite Bob measurements.

## Reference chart

The cells use the [Round 35 coordinates](../../round35/low/PROOF.md#three-coordinates-and-outward-bounds) of $G_0$. Order the repeated rays so $d=((G_0)_{uu}-(G_0)_{vv})/2\ge0$. Write $h_i=|(G_0)_{iw}|$ and $d_i=d,-d$ for $i=u,v$ respectively. For $s=1-|a_w|^2$ and $Z=|b_w|^2$,
$$
  k=5s-Z,\quad 0\le Z\le s\le k/4,\quad
  h_u^2+h_v^2=k(5-k)-4Z .
$$
It follows that $h_u^2+h_v^2\le19/16$, $d\le5/8$. On a cell with $v_0\le h_u^2+h_v^2\le V_0$, use
$$
 \max(0,5/2-\sqrt{25/4-v_0})\le k\le K=\min(1/4,2-\sqrt{4-V_0}).
$$
Here and below the verifier rounds endpoints outwards. The compression of $G_0-5I$ to $(v,w)$ gives $d\le(1+K)/2-h_{v,\min}^2/(5-K)$ by monotonicity on this interval.

For each repeated coordinate $i$ let $j$ denote the other one, $x_i=(G_0)_{ii}=(11+k)/2+d_i$ and $U_i=(G_0^2)_{ii}$. The checker intersects the enclosures obtained by direct multiplication and by substituting for $4Z$ in the first expression below.
$$
 \begin{aligned}
 U_i&=61/2+5k+k^2/2+4Z+(11+k)d_i+h_i^2\\
    &=61/2+10k-k^2/2+(11+k)d_i-h_j^2 .
 \end{aligned}
$$
We also have $|(G_0)_{uv}|^2=(1-k)^2/4+4Z-d^2\le(1+K)^2/4-d^2$ and $(G_0^2)_{ww}=100-15k-4Z$.

## Perturbing the entries

Set $r=(40+21\epsilon+\epsilon^2)/60$. Expanding the determinant condition gives
$$
 60(\delta_1+\delta_2)
 =10\delta_2-30\delta_3-10\delta_1\delta_2-6\delta_1\delta_3
 -5\delta_2\delta_3-\delta_1\delta_2\delta_3 .
$$
Consequently $|\delta_1+\delta_2|\le r\epsilon$. For nonnegative $A,B$,
$$
 |A\delta_1+B\delta_2|\le\epsilon\big[A+B-(2-r)\min(A,B)\big].
$$
This permits a saving on the repeated-coordinate diagonals when both lower eigenvectors have appreciable weight there.

Write $p_1,p_2,p_3$ for the three eigenvector weights at coordinate $i$, in increasing spectral order. From $G_0^2=11G_0-30I+20aa^*$,
$$
 20p_3=U_i-11x_i+30=h_i^2-k/2+k^2/2+4Z+kd_i.
$$
Bound the right side above using $4Z\le k$ and also use $p_3\le K/4$. The checker calls the resulting upper bound on $p_3$ $\mathrm{top}$. Since $p_1=6-x_i+4p_3$ and $p_2=x_i-5-5p_3$, valid lower bounds are
$$
 w_1=\max(0,6-x_{i,\max}),\qquad w_2=\max(0,x_{i,\min}-5\,\mathrm{top}).
$$
Applying the preceding saving to $p_1,p_2$ and to $10p_1,12p_2$ yields
$$
 \begin{aligned}
 |G_{ii}-x_i|&\le\epsilon\big[1-(2-r)\min(w_1,w_2)\big],\\
 |(G^2)_{ii}-U_i|&\le\epsilon\big[2x_{i,\max}+\epsilon-(2-r)\min(10w_1,12w_2)\big].
 \end{aligned}
$$
The second line includes the quadratic perturbation $\sum_\ell p_\ell\delta_\ell^2\le\epsilon^2$.

Put $\Delta=G-G_0$. We use $\|\Delta\|\le\epsilon$ and $\|G^2-G_0^2\|\le(20+\epsilon)\epsilon$ for the remaining diagonal and the $uv$ entry as needed. The lower two eigenvectors have total weight $s$ at $w$. Therefore
$$
 \|(\Delta-\delta_3 I)w\|\le 2\epsilon\sqrt{s},
 \qquad |\Delta_{ww}-\delta_3|\le 2\epsilon s .
$$
This gives $\big||G_{iw}|-h_i\big|\le 2\epsilon\sqrt{K/4}$ and, by subtracting the $ww$ entry from the trace,
$$
 G_{uu}+G_{vv}\le 11+K+(r+K/2)\epsilon .
$$

## Applying the same-outcome obstruction

Rephase the actual $G$ so $H=G_{uw},\,J=G_{vw}$ are real and nonnegative. Put $x=G_{uu},\,y=G_{vv},\,W=G_{ww},\,c=G_{uv}$. Then
$$
 (G^2)_{uw}=(x+W)H+cJ,\quad
 (G^2)_{vw}=(y+W)J+\bar c H,\quad
 (G^2)_{uv}=(x+y)c+HJ .
$$
Bound each real part in the first two expressions by interval products enlarged by $|c|J$ or $|c|H$ on both sides, and the corresponding imaginary magnitude by that enlargement. The upper real endpoint also bounds the modulus. Bound the last modulus by $(x+y)|c|+HJ$ using the trace estimate. In each plane we may reflect the Bloch $y$ coordinate to make the imaginary part of its squared coupling nonnegative. Joint estimates remain valid after undoing either reflection.

The [word determinant test](../../round33/schur/PROOF.md#the-same-fifth-outcome) is homogeneous in $G$. With $T=\operatorname{tr}(GF)<0$ for an admissible witness $F$, the necessary inequality for each refined fifth outcome $f$ is
$$
 T(Gf)^*F(Gf)+300 f^*\operatorname{adj}(F)f\le0 .
$$
Both the [ordinary and joint trace checks](../../round35/low/PROOF.md#additional-joint-trace-witnesses) and the [same-outcome supports](../../round34/moment/PROOF.md#same-outcome-bounds) use this determinant normalization. For the elimination use the actual coefficients $xW-H^2,\,HJ-Wc,\,xJ-\bar c H$ bounded by endpoints and the triangle inequalities, as in [Round 35](../../round35/low/PROOF.md#the-local-and-pointwise-tests). The opposite-plane inequality holds trivially for $J=0$. Neither coupling occurs as a divisor. These checks require no assumption on $\operatorname{tr}G$ or on the ordering of $x,y$ after perturbation.

In each plane the local cover supplies a fixed cap on a form or an ordinary trace contradiction. The joint tests use both caps on the **same** $f$. The [final sphere cover](../../round34/moment/PROOF.md#final-sphere-cover-and-replay) checks all pairs of axes on the $u$ plane, including the resulting inequalities on $(Gf)_u,(Gf)_w,f_v$. Summing with the weights of the fifth POVM gives the contradiction in every surviving patch. The integer bounds from that proof apply here since each repeated diagonal is at most $6.27$ and both coupling magnitudes are below $1.11$. The additional joint trace rows have all components bounded by $10^6$ as in Round 35.

## Exact replay

Run `python3 -B round36/low/verify.py` from the project directory. Set `CXX` to choose a C++17 compiler supporting signed 128-bit integers and `JOBS` to set the worker count. The [driver](verify.py) requires only the Python standard library.

Each row in [cells.txt](cells.txt) specifies endpoint pairs for $h_u,h_v,d$ in thousandths, then the diagonal and radius of each local cap in hundredths, then the subdivision counts for the two local checks. The [shared sphere checker](../cover.cpp) tests a fixed cap over every subinterval of its own reference coupling. The [joint trace rows](traces.py) and [supports](../supports.py) use the full cell. Subintervals are skipped only when their lower squared coupling sum exceeds $19/16$ or the bound on $d$ is below the cell's lower endpoint.

The driver takes all coupling endpoints together with $0,1.09$, where $1.09^2>19/16$. On every elementary closed rectangle with lower squared coupling sum at most $19/16$, it verifies that the cells containing the rectangle cover $[0,5/8]$ in $d$. Square roots and integer inputs are rounded outwards in millionths. Floating point is used only for proposals that must pass exact checks.
