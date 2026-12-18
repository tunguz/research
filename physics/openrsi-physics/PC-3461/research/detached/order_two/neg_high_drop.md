# A bound at the first crossing from a high negative-mode end

Assume an inward axis with \(W=G_{xxx}/G<0\) there and \(g=G(0)\ge15/16\).
Normalize \(Q_x(0)=1\). At the first point \(x=d\) with \(G(d)=7/8\),
\[
     \sqrt{13/2}<r(d)<11/4,\qquad A(d)<0,\qquad U(d)>0,\qquad V(d)<0 .
\]
This estimate applies to every positive \(K\) and every order with such
an endpoint. In a sweep based at \(d\) it suffices to take \(40\le16r<44\).
If \(g\ge123/128\) then \(16r<43\) as well.

Use \(dx/ds=\sqrt Q\) and
\[
 r=Q_x/\sqrt Q,\quad A=\sqrt Q G_x,\quad U=QG_{xx},\quad V=Q^{3/2}W.
\]
Here \(x\) increases inwards, which reverses the signs of \(r,A,V\)
if the original coordinate runs towards this axis.
The [matching equations](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
give \(0<G<1,\ \langle G\rangle<1/3\), so \(d\) exists. On \([0,d]\),
\(13/4\le Q_{xx}=6G-2<4\), hence \(Q_x\ge1+13x/4\),
\(Q\le x+2x^2\) and \(r^2\ge13/2+1/Q\) by integration of
\((Q_x^2)_x=2Q_x Q_{xx}\).

## Convexity before the crossing

Set \(j=-V/U\). Near the axis \(U>0\), since
\(G_{xx}(0)=-3W(0)/10>0\). The [physical equations](neg_low_reverse.md#initial-domain-at-the-node)
give
\[
       j_s=10-\tfrac52rj+Gj^2,\qquad
       j\to0,\quad rj\to10/3\quad(x\downarrow0).
\]
At \(j=0\) the derivative is positive, and at \(j=3\) it is at most
\(19-(15/2)\sqrt{13/2}<0\). This keeps \(0<j<3\) up to \(d\).
A first zero of \(U\) would force \(V=0\) as well, contradicting
uniqueness for their homogeneous linear system. Therefore \(G_{xx}>0\).
At the first crossing \(G_x\le0\), and equality is impossible since
it would give \(P=2G(1-G)+U>2G(1-G)\), contrary to the
[bound \(8G^2P\le1\)](../../../FIXED_AXIS.md#2-locating-the-high-orders).
Hence \(G_x<0\) throughout, and
\[
      r^2\ge 12G-4+1/Q
\]
by using the decreasing \(G\) in the same integral as above.

## Distance from the axis

Write \(Y=-G_x(0)=2g(1-g)-p>0\) where \(p=P(0)\).
The [axis formulas](../../../MATCHING.md#2-initial-data-without-a-coordinate-scale)
yield \(G_{xx}(0)=Y+(2g-1)p+K/(2gp)>Y\).
The elementary estimate \(g-7/8\le Yd\) gives
\[
     d\ge D(g):=\frac{g-7/8}{2g(1-g)}.
\]
For \(15/16\le g\le .95\) we improve it to
\[
     d> D(g)+16/25-8/15.                                      \tag{1}
\]

Indeed \(h=rj\) satisfies
\[
    h_s/r=10-3h+\big((6+h)G-2\big)h/r^2 .
\]
We have \(h<H\) on \(0<x\le\min(X,d)\) for
\((X,H)=(1/4,37/8),(16/25,43/8)\). At a contact, multiply the
right side by \(r^2\) and use \(r^2\ge12G-4+1/(X+2X^2)\).
The resulting affine upper bound in \(G\) is negative at both
\(7/8\) and \(1\). The initial value \(10/3\) is smaller than either \(H\).

For \(x\le\min(d,16/25)\), the two bounds give
\[
  -(\log G_{xx})_x=\frac{Gh}{Q_x}
     \le\frac{.95H}{1+13x/4}<\frac{9/2}{1+9x/4}.
\]
Use the smaller \(H\) up to \(1/4\), the larger one thereafter.
It follows that \(G_{xx}(x)>Y/(1+9x/4)^2\). Integrating twice gives
\[
      g-G(x)\le Y\left(\frac59 x+\frac{16}{81}\log(1+9x/4)\right).
\]
At \(x=16/25\) the parenthesis is strictly below \(8/15\),
using \(\log(61/25)<9/10\). Since \(D(g)\ge8/15\), this proves
\(d>16/25\). From there to \(d\) use \(-G_x\le Y\), obtaining (1).

## Weighted average

For \(a\le g\le b\) and \(0<x_0\le d\), the tangent bound
\(G(x)\ge a-2a(1-a)x\) gives
\[
 Q(d)\ge Q(x_0)\ge q_0=x_0+(3a-1)x_0^2-2a(1-a)x_0^3 .
\]
Moreover
\[
 \frac1{Q(d)}\int_0^d\frac{x}{d}\,dQ
 \ \ge\ \frac12+\frac{13d^2}{48Q(d)}
 \ \ge\ \frac12+\frac{13x_0}{48(1+2x_0)}=:\mu.
\]
For the first inequality, integrate \((x/d-1/2)Q_x\).
The term \(Q_x-13x/4\) is nondecreasing, so its contribution
is nonnegative by pairing \(x\) and \(d-x\).

Convexity gives \(g-G(x)\ge(g-7/8)x/d\). Consequently
\[
    r(d)^2=12g-4+\frac1{Q(d)}
              -\frac{12}{Q(d)}\int_0^d(g-G)\,dQ
     \le 12b-4+1/q_0-12(b-7/8)\mu <121/16.
\]
The final strict comparison holds separately on every row below.
Take the lower distance bound at \(a\) since \(D\) increases.

| \(a\) | \(b\) | \(x_0\) |
|---:|---:|---:|
| \(15/16\) | .938 | .64 |
| .938 | .94 | .645 |
| .94 | .945 | .66 |
| .945 | .95 | .70 |
| .95 | .96 | .78 |
| .96 | .98 | 1 |
| .98 | 1 | 2 |

For the refinement when \(g\ge123/128\), take the consecutive
intervals with endpoints \(123/128,.963,.967,.975,.99,1\) and
\(x_0=D(a)\) on each. Substitution in the very same bound gives
\(r(d)^2<1849/256\).

## Ratio bounds for the section

On all of \(0<x\le d\) we also have
\[
        \frac{10}3+\frac5{r^2-3}<h<\frac{47}8.
\]
For the upper bound, use the same upper contact test with \(H=47/8\)
and \(r^2\ge12G-4\).

For the lower bound write \(w=r^2-3>0,\ \alpha=10/3,\ f=\alpha+5/w\)
and \(C=6G-2\). At \(h=f\), substitution of \(r_s=C-r^2/2\)
and the equation for \(h\) gives
\[
 \begin{aligned}
   r w^2(h-f)_s\big|_{h=f}=
   &\ w^2\big((C+G\alpha)\alpha-20\big)\\
   &+5w\big(3C+2G\alpha-15\big)
    +5\big(5G+3(2C-3)\big)=:\mathcal P.
 \end{aligned}
\]
All three coefficients are positive for \(7/8\le G\le1\).
To handle the equal limits at the axis put \(E=Q^3(h-f)\). Then
\[
       E_s=\frac{C+G(h+f)}r E + \frac{Q^3}{r w^2}\mathcal P .
\]
The linear coefficient and the forcing extend continuously to the
axis, where \(E\to0\). The forcing is positive in the interior,
so \(E>0\) by the integrating factor.

All constant comparisons, including the logarithm bound via the
first five terms of the exponential, are checked with exact rationals
by [neg_high_drop.py](neg_high_drop.py). Run from the PC-3461 directory

~~~sh
python3 -B research/detached/order_two/neg_high_drop.py
~~~

This is a written proof with checked arithmetic, outside Lean.
