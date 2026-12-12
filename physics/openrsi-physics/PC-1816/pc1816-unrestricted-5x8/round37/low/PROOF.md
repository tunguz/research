# The low range in actual marginal coordinates

Let $u,v$ be the perpendicular repeated rays of Alice's type 3 profile and let $w$ complete the frame. Alice uses two projective bases through each repeated ray, with arbitrary complex companions, and a fifth finite POVM. The shared state may be mixed. Let $G$ be a positive scalar multiple of Alice's marginal with determinant $300$. Write $L,M,H$ for its eigenvalues in increasing order, and $b,a$ for the middle and top unit eigenvectors.

**Theorem.** Assume
$$
 |L-5|,\ |M-6|,\ |H-10|\le1/20,\qquad
 0\le k=10-(5I+5aa^*+bb^*)_{ww}\le1/4 .
$$
Then any perfect quantum strategy admits a perfect classical strategy. This holds for every eigenbasis and any finite number of finite Bob POVMs.

## From the reference band to actual entries

Set $s=1-|a_w|^2$ and $Z=|b_w|^2$. The bottom weight at $w$ is $s-Z\ge0$. Thus
$$
 k=5(s-Z)+4Z,\qquad
 t=H-G_{ww}=(H-L)(s-Z)+(H-M)Z .
$$
Here $H-L\in[4.9,5.1]$ and $H-M\in[3.9,4.1]$. Both gaps are within factors $39/40,41/40$ of their reference values, so
$$
 0\le t\le41/160,\qquad 0\le s\le\min(1/16,t/3.9).
$$
These are the arguments of the [shared chart](../chart.py) in the [low verifier](verify.py). The chart orders the repeated rays by their **actual** diagonals. Use the three coordinates
$$
 h=|G_{uw}|,\qquad g=|G_{vw}|,\qquad d=(G_{uu}-G_{vv})/2\ge0 .
$$
The sum $\nu=h^2+g^2$ is the variance of the spectral gaps at $w$. In particular
$$
 t(3.9-t)\le\nu
 =(H-L)^2(s-Z)+(H-M)^2 Z-t^2
 \le t(5.1-t).
$$
The upper bound is increasing here. Hence $\nu\le(41/160)(5.1-41/160)<1.115^2$. Since $G_{uu}+G_{vv}=L+M+t$ and $G_{vv}\ge L$, we have $d\le(M-L+t)/2<0.680$. These inequalities give the three outer limits in the driver.

## Endpoints and the two companion planes

The [shared derivation](../main/PROOF.md) gives the interval bounds and the determinant tests used here. In particular the actual diagonal sum is constrained by $(L+M)^2=1200/H+(M-L)^2$. The repeated-coordinate diagonal of $G^2$ has two useful expressions. For $i=u,v$ put $d_i=d,-d$, $h_i=h,g$ respectively, and let $j$ be the other repeated coordinate. Writing $B=(L^2+M^2)/2$ gives
$$
 \begin{aligned}
 (G^2)_{ii}
 &=B+Lt+t^2/2+(M-L)(H-M)Z+(L+M+t)d_i+h_i^2\\
 &=B+Ht-t^2/2+(L+M+t)d_i-h_j^2 .
 \end{aligned}
$$
The first expression uses $0\le (H-M)Z\le t$, and the second follows by eliminating $Z$ using $\nu$. Intersecting these estimates with the direct diagonal product avoids widening the separate entries of a reference matrix.

Throughout this range $G_{ww}-M\ge3.9-41/160>0$. The chart uses the compression bound $G_{uu}\le H-h^2/t$ only with a positive upper endpoint for $t$. At $t=0$ both couplings vanish, so the resulting upper bound with a positive denominator still holds. When $\nu=0$, the off-diagonal entries $(G^2)_{uw},(G^2)_{vw}$ are both zero and the two disk estimates hold directly. Rephasing either zero coupling is arbitrary. The [opposite-plane inequality](../../round34/moment/PROOF.md#same-outcome-bounds) is automatic at $g=0$. The support and trace bounds never divide by $h$ or $g$.

A strategy without a perfect classical strategy requires the [word determinant inequality](../../round33/schur/PROOF.md#the-same-fifth-outcome) for every ray of a rank-one refinement of the fifth POVM. Its coefficient is $\det G=300$ by homogeneity. The two local covers supply forms on the two planes or an ordinary trace contradiction. The [joint trace](../traces.py) and [same-outcome support](../strong/supports.py) calculations combine the planes before summing over the fifth measurement. The [equatorial argument](../strong/PROOF.md) uses the lower endpoint of the opposite coupling on the full cell and keeps the same trace multiplier on every adjugate term for each outcome. The [sphere checker](../cover.cpp) then verifies a contradiction on every remaining closed patch of old axes and projected fifth rays.

## Exact replay

Run `python3 -B round37/low/verify.py` from the project directory. The [common driver](../replay.py) needs only the Python standard library and a C++17 compiler supporting signed 128-bit integers. Set `CXX` to select the compiler and `JOBS` to adjust the number of workers.

Each row in [cells.txt](cells.txt) starts with the closed endpoint pairs for $h,g,d$ in thousandths. The next integer selects the final projection. Two triples follow, one for each plane, giving the diagonal and radius of its local form in hundredths and the subdivision count along its own coupling. The cap stays fixed across these subintervals. Combined bounds use the full cell. The driver checks all elementary products of consecutive cuts, requiring either complete coverage or an exact emptiness test. The driver rounds endpoints outwards and accepts only exact comparisons. The floating-point search only proposes witnesses.
