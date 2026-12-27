# Regular center and the data for the null annulus

[Implementation](center.hpp) · [PDE derivation](../../paper/stage4_mass/trapping.tex)

The inputs are simultaneous enclosures of $W=h_r$ and $n_r=\psi_r$ on
the $N$ equal closed cells in $[0,a]$, where $a=1/10$ in restart units.
The outputs are a strict continuation tube for $U=h_r$, the logarithmic
corner coefficient $q_c$, and the scalar derivative $p_c=\psi_z$ at the
seam in every closed time strip through $z_*=57/1000$. The same proof
applies to every phase represented by the input. The verifier uses
no numerical derivatives of the field errors.

## A strictly invariant tube

Write $z=a-r(u,a)$, $H=a-z$, $\xi=r/H$, $k=\psi_r=A_1U$,
$G=g/b(H)$, $B=b/b(H)$ and $D=2A_2(k^2G)$. The fixed-time average is
$A_j f(\xi)=\int_0^1 t^j f(t\xi)\,dt$.
The core equations, in the convention $\psi=\phi/\sqrt 2$, give
along incoming characteristics

$$
\frac{dr}{dz}=-B,\qquad
\frac{dU}{dz}=r F,\qquad
F=D(2U-3k)+2Gk^3,\qquad
\partial_r B=rD.
$$

Suppose $U\in T$ up to a putative first contact. Then $k\in T/2$.
Put $K=\max |T|/2$, $g_+=e^{a^2K^2}$ and $\beta=3/(2+g_+)$.
The radial integral for $g$ and convexity of the exponential give

$$
1\le g(r)\le e^{K^2r^2}\le 1+(g_+-1)r^2/a^2 .
$$

Integrating from zero to $H$ gives $b(H)\le1/\beta$.
Thus $\beta\le B\le1$, $\beta\le G\le g_+$, and
$0\le D\le D_+=2g_+ K^2/3$.
The implementation partitions the interval for $k$ into 16 parts and
takes the hull of the interval expressions for $F$. This retains part
of the cancellation between $-3Dk$ and $2Gk^3$. The computed breakpoints
are shared, ordered and span the entire interval. Their exact placement
is immaterial.

Let $T_0$ be the hull of all initial $W$ and $\mathcal F$ the resulting
force interval. The inclusion to verify is

$$
T_0 + [0,8151/2000000]\mathcal F\ \subset\ \operatorname{int} T.
$$

Indeed $0\le\int_0^z r(t)\,dt\le z_*(a-z_*/2)=8151/2000000$.
The search starts at $T_0$ and enlarges each successive image by
$2^{-16}$ on both sides to propose a new $T$. Acceptance requires
a lower bound greater than $2^{-19}$ on the distance to **both**
endpoints, computed with the force at that very $T$. Convergence of
the search is never assumed. The geometric checks are $\beta>1/2$
and $\alpha=a^2D_+<1$.
The strict inclusion excludes first contact, including on the seam.
While the core exists, all backward characteristics have their foot
on the restart cone. The compact core continuation argument of the
supplement applies since $H\ge0.043$, $dz/du=b(H)\ge1$ and the tube
bounds $h_r$. This gives the full closed interval in $z$.

## Foot bounds and full strips

For $\theta=1-\xi>0$, use $B(1)=1$ and
$0\le\partial_\xi B=H^2\xi D\le H^2D_+$ to obtain

$$
\frac1H-HD_+
\ \le\ \frac{d\log\theta}{dz}=\frac{B-\xi}{H(1-\xi)}
\ \le\ \frac1H .
$$

Integration retains the changing radius $H$ in the left bound.
For the initial coordinate $\xi_0$, this yields

$$
(1-\xi)\frac H a
\le 1-\xi_0 \le
(1-\xi)\frac H a \exp\!\big(D_+ z(a-z/2)\big).
$$

It holds on the seam by $\xi=\xi_0=1$. Both factors multiplying
$1-\xi$ decrease with $z$ because $D_+H^2<1$.
Evaluate the lower factor at the right time endpoint and the upper
one at the left. For cell $i$, the initial location in units of cell
width therefore lies in $N-[N-i-1,N-i]$ times the factor in the
subtracted term, implemented as $N-([N-i-1,N-i]\,Q)$ with $Q$ the
factor interval. Intersect with $[0,N]$. A closed range $[l,r]$
touches precisely cells $\lceil l\rceil-1$ through $\lfloor r\rfloor$,
clipped to $0,\ldots,N-1$. This includes both neighbors at each
interior knot. The range hull is obtained by two overlapping blocks
of the largest power-of-two length fitting inside the selected cells.
Every block was formed by taking the hull of its two halves.

For $0\le t\le z$, the speed estimate gives
$H\xi+\beta(z-t)\le r(t)\le H\xi+z-t$. Consequently

$$
z(H\xi+\beta z/2)\le \int_0^z r(t)\,dt\le z(H\xi+z/2).
$$

Both sides increase in $\xi$ and $z$ throughout the rectangle.
For the lower expression the time derivative is
$(a-2z)\xi+\beta z$, bounded below by the smaller of
$\beta z$ and $a-(2-\beta)z$, both nonnegative here.
Thus corner evaluation gives a full strip bound on the drift.
Adding the drift times $\mathcal F$ to the foot hull and intersecting
with $T$ gives the full interval for $U(z,\xi)$ in this cell.

The scalar derivative on the seam is $\int_0^1 B k\,d\xi$.
Interchange the integrals in $k=A_1U$ to see that the weight of
$U(z,s)$ is $s\int_s^1 B(z,\xi)\xi^{-2}\,d\xi$, between
$\beta(1-s)$ and $1-s$. The limits at zero satisfy the same bounds.
Multiply each value interval by $[\beta,1]$ before integrating the
remaining weight $1-s$, exactly $(2(N-i)-1)/(2N^2)$ on cell $i$.
This handles both signs and every time in the requested strip.

## Initial logarithmic metric coefficient

The corner value is

$$
q_c=\log\left(\frac{4}{a^{-1}\int_0^a
    \exp(-\int_v^a 2s n_r(s)^2\,ds)\,dv}\right).
$$

Use $\Delta=a/N$, $v_i=i\Delta$ and a cell enclosure $f_i$ for $n_r^2$.
Scan from the outside in. The optical depth beyond the cell is the
sum of the full charges $f_j(2j+1)\Delta^2$ for $j>i$.
The partial depth $P(v)=\int_v^{v_{i+1}}2s n_r(s)^2\,ds$ is
nonnegative and bounded by the upper endpoint $p_i$ of the full charge.
Moreover its cell average belongs to $f_i(3i+2)\Delta^2/3$ by exact
integration of $v_{i+1}^2-v^2$. Since
$0\le e^{-P}-(1-P)\le P^2/2$, enclose the cell average of the partial
exponential by

$$
1-f_i(3i+2)\Delta^2/3+[0,p_i^2/2].
$$

Multiply by the exponential of the negative depth beyond the cell
and sum these intervals. Dividing the sum by $N$ encloses the
denominator inside the logarithm. This retains the first moment of
the partial depth and avoids treating every cell as an endpoint
evaluation. All powers, rational weights, exponential and logarithm
enclosures use the directed primitives in [range.hpp](range.hpp).
