# Excluding a high rising warp at order zero

Consider a complete non-affine order-zero solution with $W=G_{xxx}/G>0$
in the given orientation, $\Lambda=-1$ and $c=1$. In the
[proper-distance flow](zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
**no interior point satisfies**
$$
           G\ge .996,\qquad 2.78\le r\le\sqrt8,\qquad A\ge0.
$$
This includes the upper cutoff $2.8284<\sqrt8$. The proof uses
positivity of $W$ to the right of the tested point. All finite decimals
below are exact rationals.

Write $dx/ds=\sqrt Q$, $A=G_s$, $r=Q_x/\sqrt Q$ and
$U=-QG_{xx}$, $V=Q^{3/2}W$. Thus $(U,V)=(-u,-v)$ in the linked flow,
and $V>0$ throughout the interior. The equations are
$$
 A_s=rA/2-U,\qquad r_s=6G-2-r^2/2,\qquad
 U_s=rU-GV,\qquad V_s=10U-3rV/2 .
$$
We use the [regular-profile bounds](../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
$0<G<1$, $P>0$, $K>0$.

## Reaching a maximum

As long as $G\ge .98$, the interval $[2.78,\sqrt8]$ is forward
invariant for $r$. The lower boundary has $r_s\ge .0158$ and the
upper boundary has $r_s=6(G-1)<0$. The right simple axis has
$r\to-\infty$. Consequently the warp must eventually decrease.
Starting from a point in the proposed region, take the first zero of
$G_x$ before it becomes negative, allowing the starting point itself.
There $G_{xx}<0$, since $G_{xxx}=GW>0$ makes $G_{xx}$ increasing
and any nonnegative value would preclude a later negative $G_x$.
This maximum has $G\ge .996$ and $2.78\le r\le\sqrt8$.

Reset $s=0$ at this maximum. The
[reconstruction and energy identities](../../ONE_DISK.md#3-the-complex-chart-and-its-majorants)
give $P=2G(1-G)+rA-U-A^2/G$ and, at $A=0$,
$$
 0<U<2G(1-G)<.008,\qquad
 r\frac{P_s}P-\left(\frac{P_s}P\right)^2
     =6G+P/G+K/(GP^2)-4>0.
$$
Thus $P_s>0$. Differentiating the reconstruction at the maximum
gives $P_s=GV-2rU$, so $0<k(0)<1/(2\cdot2.78)<.18$ for $k=U/V$.

## The Riccati contradiction

Until $s=1.5$ or the first fall to $G=.98$, the quotient satisfies
$$
 k_s=\tfrac52 r k-G-10k^2.
$$
For $0\le k\le .18$, using $\sqrt8<2.829$ gives
$$
 k_s\le7.0725 k-.98-10k^2\le-.03-3.47(.18-k).
$$
The quadratic is $-.03095$ at $.18$ and its derivative on this
interval is at least $3.4725$. In particular $k$ cannot rise through
$.18$, and once negative it cannot return to zero. While $U>0$,
$$
 U_s\le (2.829-.98/.18)U<-2.6U .
$$
Hence $U(s)\le .008e^{-2.6s}$ even after it turns negative.
Integrating the equation for $A$ from zero yields
$$
 -A(s)\le .008\int_0^s e^{1.415(s-t)} e^{-2.6t}\,dt
      \le .008e^{1.415s}/4 .
$$
A second integration bounds the entire drop by
$$
 G(0)-G(s)\le\frac{.008}{4\cdot1.415}
             (e^{1.415\cdot1.5}-1)<.016 ,
$$
since $e^{2.1225}<9/(1-.1225)<11$. This prevents a first fall to
$.98$, and the $r$ barrier excludes a terminal axis before $1.5$.

While $k\ge0$, integrating the preceding linear inequality gives
$$
 .18-k(s)\ge\frac{.03}{3.47}(e^{3.47s}-1).
$$
At $s=.9$ the right side exceeds $.18$, since
$e^{3.123}>20(1+.123)>21.82$ by the Taylor sum for $e^3$
through degree eight. Thus $k$ reaches zero before $.9$.
Thereafter $k_s\le-.98-10k^2$, so
$\arctan(-k\sqrt{10/.98})$ increases at rate at least $\sqrt{9.8}$.
It must reach $\pi/2$ in at most $\pi/(2\sqrt{9.8})<.51$ more
units of time. This is impossible for a finite quotient, and $V$
is strictly positive on this whole interior segment.
