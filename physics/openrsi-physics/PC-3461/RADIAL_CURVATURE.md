# An effective order bound from one axis

Use the [ordered shooting rays](ADS_RAYS.md), including the regular
affine resonances with their divided modes. At the left axis
\(Q_x=1,\ G=g,\ L=P/G,\ J=K/(GP^2)\). Define
\[
 K_*=32/729,\qquad \lambda=1-(K/K_*)^{1/3},\qquad
 a=\log\frac{8/9}{LJ},\qquad d=4-6g-L-J.
\]
In particular \(0<\lambda<1\) and \(d\) is the negative inward
derivative of \(U=\log(G^2P)\). All estimates apply at the other
axis too, after reversing the interval and normalizing the slope.

**Theorem.** Write \(N=n-1\), where \(n\ge2\) is the order.

* If \(a<0,\ d\ge0\), then \((N^2-17)(-a)<37\).
* If \(a\le0,\ d>0\), then \(N d<29\lambda^{3/4}\).
  For \(d\le 2\lambda\) the constant improves to 27.
* Allowing either sign of \(a\), whenever
  \(d>0,\ a\le d^2/(40\lambda^{3/2})\) we have
  \(N d<44\lambda^{3/4}\).

For a bound entirely in terms of the ray and the order put
\[
 \alpha=6(K_*/(L^2J))^{1/3},\qquad \xi=\alpha+L+J-4,\qquad
 a_+=\max(a,0).
\]
Then every hit satisfies
\[
 \boxed{\displaystyle
 \lambda\le\max\left\{
    \frac{2\xi}{\alpha},\quad
    \left(\frac{160a_+}{\alpha^2}\right)^2,\quad
    \left(\frac{88}{\alpha N}\right)^4
 \right\}.}                                                     \tag{1}
\]
When \(a\le0\), 88 can be replaced by 58. On the critical ray
\((4/3,2/3)\) one has the stronger
\[
            \lambda<(27/(2N))^4.
\]
Indeed \(d=\alpha\lambda-\xi\), so above the first bound one has
\(d>\alpha\lambda/2\), and above the second one also has
\(a\le d^2/(40\lambda^{3/2})\). On the critical ray \(d=2\lambda\).
The quantity \(\xi\) is nonnegative and vanishes quadratically at
the critical ray, by weighted arithmetic-geometric mean with weights
\(1/2,1/3,1/6\) on \(\alpha/2,3L/4,3J/2\).

Thus the theorem excludes a radial range on **every** sufficiently
near ray, with explicit constants. In particular a fixed compact
angular band below \(K_*\) misses a computable neighborhood of
this ray at all sufficiently large orders. For example
\(n\ge101\) on the critical ray gives \(K/K_*>0.999\).
The estimates give no uniqueness inside the surviving range.
See [the oscillator comparison](RADIAL_OSCILLATOR.md) for
complementary uniqueness results with existential cutoffs.

## 1. A change of dependent variable

Let the volume interval be \([0,T]\) with right slope \(-\kappa\).
Use \(F=\log G\) and write \(L(x),J(x)\) for the ratios along the
profile, suppressing the arguments in pointwise formulas. Put
\[
 D=6G+L+J-4,\qquad \Xi=L+2J-8/3,\qquad
 R=Q_x-\tfrac35 Q(2U-F)_x.
\]
By the [log equations](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
and [concavity identity](ADS_VARIATION.md#pointwise-first-variation),
\[
 Q_{xx}=6G-2,\qquad (QU_x)_x=D,\qquad U_{xx}\le0,\qquad
 (Q(2U-F)_x)_x=\tfrac53 Q_{xx}+\Xi.
\]
In particular \(R_x=-3\Xi/5\), \(R(0)=1,\ R(T)=-\kappa\).
Since \(U_x(0)=-d\) and \(L(x)J(x)=K e^{-U(x)}\),
\[
 \log\frac{L(x)J(x)}{8/9}\ge dx-a,\qquad
 \Xi\ge\tfrac83\big(e^{(dx-a)/2}-1\big)\ge\tfrac43(dx-a).
                                                                    \tag{2}
\]

Use proper distance \(s\), with \(q=\sqrt Q,\ x_s=q,\ r=Q_x/q\).
The factor
\[
 H=(3L/4)^{-2/5}(3J/2)^{-1/2}
\]
satisfies \((\log H)_x=3(2U-F)_x/10\). In the rescaled time
\(dt=ds/H\) put \(v=q/H\). Then
\[
 v_t=R/2,\qquad v_{tt}=-\tfrac3{10}\Xi H^2 v.
\]
In particular \(v>0\) on the interior and vanishes at the axes.
The logarithmic derivative \(z=v_t/v\) satisfies
\[
                 z_s=-\tfrac3{10}\Xi H-z^2/H.                      \tag{3}
\]
Only the middle of the interval will require a bound on \(H\).

## 2. Counting oscillations

The [energy equation](MATCHING.md#2-initial-data-without-a-coordinate-scale)
gives \(D\le r^2\) by completing the square in
\(D=rU_s-U_s^2/4-3((\log P)_s)^2/4\). In the region \(|r|\le3\)
we therefore have \(L+J\le13\). If in addition \(dx-a\ge0\), then
\[
 H=(3L/4)^{1/10}((9/8)LJ)^{-1/2}
       \le(39/4)^{1/10}<63/50 .
\]
Also by weighted arithmetic-geometric mean,
\[
 H^{-1}\le\tfrac1{10}+\tfrac25(3L/4)+\tfrac12(3J/2)
             \le\tfrac{11}{10}+\tfrac38\Xi.
\]
Consequently on any such subinterval with \(dx-a\ge u>0\),
(2) and (3) imply
\[
 z_s\le-\left(\tfrac54+\tfrac{11}{4u}\right)^{-1}
              -\tfrac{50}{63}z^2.
\]
By integrating the arctangent, the proper duration of that
subinterval is at most
\[
          \pi\sqrt{\tfrac{63}{50}(\tfrac54+\tfrac{11}{4u})}.
                                                                    \tag{4}
\]

The [regular mode in proper distance](ORDER_PHASE.md#2-a-phase-with-controlled-drift)
satisfies
\[
 Y_{ss}+VY=0,\qquad
 V=\tfrac{35}2G-\tfrac52-\tfrac{35}{16}r^2,\qquad
 r_s=6G-2-r^2/2.
\]
The region \(|r|\le3\) is one interval since \(0<G<1\), and
\(r\) starts at \(+\infty\) and ends at \(-\infty\). In either
exterior part \(V<0\), so there is no interior zero there, by
integration against \(Y\) from the nearest axis where
\(Y\) vanishes to order \(7/2\). Everywhere
\[
 V\le\tfrac{35}2G-\tfrac52-\tfrac{35}{16}(6G-4)<85/8
\]
by \(r^2\ge D\). Consecutive zeros are separated by at least
\(\pi/\sqrt{85/8}\) by the Dirichlet inequality. For \(d\ge0\)
and any \(0\le x_0<T\) with \(dx_0-a\ge u>0\), split the interval
from first to last interior zero at \(x_0\), using (4) on its
portion to the right. We obtain
\[
 N\le\sqrt{\tfrac{85}8}\left[
   \frac{s(x_0)}\pi+\sqrt{\tfrac{63}{50}(\tfrac54+\tfrac{11}{4u})}
                           \right].                                \tag{5}
\]
For \(a<0\), use \(x_0=0,\ u=-a\) to get the first bound.

## 3. Choosing the cut

Now take \(d>0\). In volume coordinates denote averages by bars,
put \(w=3G,\ h=(1+\kappa)/T=2(1-\bar w)\). Minimizing \(L+J\)
at fixed \(L^2J=K/G^3\) gives
\[
 D\ge2\left(w+\frac{1-\lambda}{w}-2\right).
\]
At the first axis this yields
\[
   0<d\le4(1-\sqrt{1-\lambda})\le4\lambda.                       \tag{6}
\]
Since \(\bar D=0\), Jensen gives \((1-\bar w)^2\le\lambda\),
so \(h\le2\sqrt\lambda\). By integration of (2) and the
\(R\) equation,
\[
        dT\le\tfrac52 h+2a\le5\sqrt\lambda+2a.                     \tag{7}
\]

We need only the negative part of \(Q_{xx}\). Its mean square
satisfies
\[
       E=4\overline{(1-w)_+^2}\le8\lambda.                         \tag{8}
\]
This is immediate for \(\lambda\ge1/2\). Otherwise we have
\[
 w+(1-\lambda)/w-2\ \ge\ (1-w)_+^2-2\lambda .
\]
For \(w\ge1\) the left side is at least \(-\lambda\).
For \(w<1\) write \(v=1-w\). Multiplying the difference by \(w\)
gives \(v^3-2\lambda v+\lambda\). The minimum for \(v\ge0\) is
\(\lambda(1-(4/3)\sqrt{2\lambda/3})\ge0\).
Averaging proves (8).

Twice integrating \(Q_{xx}\) and using Cauchy–Schwarz gives
\[
 Q(x)\ge x\left(1-\sqrt{xET/3}\right).
\]
If \(x_0 ET\le3\), then \(x_0\le T\) since \(Q(T)=0\), and
\[
 s(x_0)\le\int_0^{x_0}\frac{dx}{\sqrt{x(1-\sqrt{x/x_0})}}
                   =4\sqrt{x_0}.
\]
The case \(x_0=T\) is also harmless in (5), using just the
first term there.

For \(a\le0\), (7)–(8) allow
\(x_0=c d/\lambda^{3/2}\) with \(c=3/40\), and in (5) use
\(u=e d^2/\lambda^{3/2}\), \(e=c\).
If \(a\le d^2/(40\lambda^{3/2})\), (6) gives
\(a\le(2/5)\sqrt\lambda\), so \(dT\le(29/5)\sqrt\lambda\).
Now take \(c=8/125\) and \(e=39/1000=c-1/40\).
In either case, with \(j=d/\lambda\),
\[
 \frac{N d}{\lambda^{3/4}}
 \le\sqrt{\tfrac{85}8}\left[
 \frac4\pi\sqrt{c j^3}
 +\sqrt{\tfrac{63}{50}\left(\tfrac54 j^2+\tfrac{11}{4e}\right)}
                         \right].                                \tag{9}
\]
For the second choice and \(j\le4\) this is below 44.
For the first choice it is below 27 at \(j\le2\), and below
29 at \(j\le5/2\).

For the remaining part of \(a\le0\), (6) gives
\(d\ge8-16/j\) when \(j\ge5/2\). Use \(x_0=1/2,\ u=d/2\) in (5).
Since \(Q_{xx}>-2\) we have \(Q(x)\ge x(1-x)\), so \(T\ge1\)
and \(s(1/2)\le\pi/2\). At the lower endpoints of the three
ranges below the bound in (5) is respectively less than
\(10,9,8\). Using integrality,
\[
\begin{array}{c|c|c|c}
 j&d\text{ at least}&N\text{ at most}&
 N d/\lambda^{3/4}\le Nj\text{ at most}\\\hline
 [5/2,3]&8/5&9&27\\
 [3,7/2]&8/3&8&28\\
 [7/2,4]&24/7&7&28
\end{array}
\]
This finishes the estimates. The
[arithmetic companion](radial_curvature.py) checks the constants
by rational comparisons.
