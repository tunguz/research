# Two-sided bounds for the proper-distance phase parameter

Let \(B=(\pi/\ell)^2\) and \(b_n=10/(3(n+3)(n+4)-8)\) as in the
[proper-length estimate](ORDER_LENGTH.md). Keep
\(\Lambda=-1,\ c=1\) and the oriented interval \([-1,1]\).
Write \(m_n=(1-b_n)/3\) and \(K_n=8m_n^3(1-m_n)^2(1-2m_n)\).

**Theorem.** Every regular order-\(n\) profile including resonances,
with \(n\ge2\) and \(K\ge K_n\), satisfies
\[
 \boxed{\displaystyle \frac25 b_n<B<\frac{53}{50}b_n.} \tag{1}
\]
At order two the upper bound improves to \(B<(21/20)b_2\).
The lower bound uses only \(K\ge K_2\). The [rational arithmetic
check](verify_order_phase.py) takes no external packages.

## 1. The upper bound by averaging

Use \(b=b_n,\ m=m_n\). Write bars for uniform means on \([-1,1]\).
By the [mean inequalities](MATCHING.md#1-logarithmic-variables-and-necessary-bounds),
\[
 m\overline{G^{-1}}\le
 \left(\frac{1-\bar G}{1-m}\right)^{2/3}
 \left(\frac{1-2\bar G}{1-2m}\right)^{1/3}
 \le 1-a(\bar G/m-1),\qquad
 a=\frac{2m}{3(1-m)}+\frac{2m}{3(1-2m)} .
\]
The last step is weighted arithmetic-geometric mean.
Let \(d=1-x^2\), \(W=4\sqrt d/\pi\), so that
\(\bar W=1,\ \overline{(W-1)^2}=32/(3\pi^2)-1=:V_0\).
Jensen for the arcsine measure and integration by parts twice give
\[
 B\le \frac1\pi\int_{-1}^1 Q d^{-3/2}\,dx
  =-\frac1\pi\int_{-1}^1 Q''\sqrt d\,dx=1-3\overline{W G}.
\]
Indeed \((\sqrt d)''=-d^{-3/2}\), and both boundary terms vanish.

Set \(\theta=(1-a)^{-1}\). Arithmetic-geometric mean applied to
\((W+\theta a)G/m+\theta m/G\) gives
\[
 \frac{\overline{W G}}m
 \ge 2\sqrt\theta\ \overline{\sqrt{\theta+W-1}}-\theta(1+a)
 \ge 1-\frac{V_0}{\theta(1+\sqrt a)^2}.
\]
The latter estimate follows by writing
\(2\sqrt{\theta}\sqrt{\theta+W-1}=2\theta+W-1-
(W-1)^2/(\sqrt\theta+\sqrt{\theta+W-1})^2\).
Now \(m\ge12/41\) implies \(a\ge8/29+8/17>(43/50)^2\), and
\[
 \frac{3m(1-a)}b
  =\frac{(1-b)(4b+5)}{(b+2)(2b+1)}<\frac52 .
\]
Using \(\pi>157/50\) gives
\(3m V_0/(b\theta(1+\sqrt a)^2)<3/50\). At \(b=5/41\) the same
calculation gives \(<1/20\). These are the stated upper bounds.

## 2. A phase with controlled drift

Use proper distance \(s\in[0,\ell]\) and the notation
\[
 R=G^2P,\qquad U=\log R,\qquad H=U_s,\qquad p=Q_x/\sqrt Q,\qquad
 D=6G+R/G^3+KG^3/R^2-4 .
\]
By [the maximum and variation bounds](ORDER_LENGTH.md),
\(0<R<r_0=1/15\), \(\int|R_s|\,ds\le2/15\).
The [energy identity](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
is
\[
 pH=D+\tfrac14 H^2+\tfrac34((\log P)_s)^2 .
\]
Consequently \(D\le p^2\) and for \(D>0\)
\[
 |R_s|\ge \frac{RD}{|p|}\left(1+\frac{D}{4p^2}\right). \tag{2}
\]
Indeed \(|p|\,|H|\ge D+H^2/4\) and \(|H|\ge D/|p|\).

On each nodal interval of
[the conjugated solution](BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
\(Y=Q^{7/4}w\), set \(y=Y_s/Y\). Then
\[
 y_s=-y^2-V,\quad V=\frac{35}2G-\frac52-\frac{35}{16}p^2,
 \qquad p_s=6G-2-p^2/2 .
\]
Define an odd function \(\gamma\) by \(\gamma(0)=0\), continuous
at the two breakpoints and with
\[
 \gamma'(p)=
 \begin{cases}
 5|p|/4 & |p|<3/2,\\[1mm]
 2/(p^2-3/4)& |p|>3/2 .
 \end{cases}
\]
Set
\[
 \alpha=\frac{35}8\operatorname{sgn}(p)(|p|-3/2)_+,\qquad
 z=y+\alpha,\qquad
 F=\frac7{10}\arctan(3z/5)+\gamma(p).
\]
The key inequality is
\[
                  F_s\le -1+12|R_s| . \tag{3}
\]
It holds almost everywhere. The compositions are locally absolutely
continuous between zeros, and at a breakpoint the two calculations
agree if \(p_s=0\). We verify (3) in §3.

At the ends of each nodal interval \(y\) tends to \(+\infty\) on
the left and \(-\infty\) on the right. This follows from simplicity
at interior zeros and \(Y\) proportional to the distance to the
power \(7/2\) to leading order at each axis, with smooth nonzero
factor there. At the axes \(p\) has the same respective divergence
signs, so \(z\) has the same limits. Across an interior zero the
\(\gamma\) endpoint terms cancel. Integrating (3) over the \(n+1\)
nodal intervals yields the sharper length bound
\[
 \ell\le\frac{7\pi}{10}(n+1)+\frac{45}{16}
               +\frac4{\sqrt3}\log(2+\sqrt3)+\frac85 . \tag{4}
\]
The middle two terms give the full change of \(\gamma\) between
the infinite limits. The logarithmic term is
\(\frac83\sum_{i\ge0}3^{-i}/(2i+1)<61/20\), by bounding the tail
from \(i=6\) with a geometric series. Using \(157/50<\pi<22/7\),
the resulting upper bound on \(\ell\), squared and multiplied by
\(4\), is less than \((157/50)^2[3(n+3)(n+4)-8]\). Indeed all
three coefficients of the difference in \(n-2\) are positive.
This proves the lower bound in (1).

## 3. Verification of the phase inequality

The following comparisons involve only the two variables \(g=G\)
and \(p\) or \(1/p\). Let \(k=26/625\), \(\rho=491/500\). We have
\(K\ge K_2>k>(32/729)\rho^3\). In particular
\[
 D\ge 6g-4+2\rho/(3g).
\]
For \(g\ge g_c=19/48\), stronger bounds are
\[
 D\ge D_0(g),\quad RD\ge r_0 D_0(g),\qquad
 D_0(g)=6g-4+r_0/g^3+k g^3/r_0^2>0 .
\]
Indeed \(D_0\) is increasing there by its derivative and convexity.
For fixed \(g\), the minimizer of \(D\) in \(R\) lies above \(r_0\)
since \(2k g_c^6>r_0^3\). The convex function \(RD\) has negative
derivative at \(r_0\) by
\(6g-4+2r_0/g^3-k g^3/r_0^2<0\).
The expression on the left is negative at \(g_c\) and decreasing,
as seen by bounding its derivative separately below and above \(1/2\).

### The region \(|p|\le3/2\)

Here \(\alpha=0\), so
\[
 -F_s\ge \min(7/6,(21/50)V) - \frac{5|p|}4(6g-2-p^2/2).
\]
Consider a rectangular box \(g\in[a,b],\ |p|\in[c,d]\). We start
at \(g=1/10\), since \(D>9/4\) below this.
Use \(D_*=6a-4+2\rho/(3b)\), raised to at least \(D_0(a)\)
when \(a\ge g_c\). If \(D_*>d^2\), the box is empty of solutions.
Otherwise use the lower bound \(V\ge35a/2-5/2-35d^2/16\)
and the upper bound \(6b-2-c^2/2\) for the last parenthesis.
When the resulting bound on \(-F_s\) is insufficient, add
\(12|R_s|\) using (2). Specifically, use
\[
 |R_s|\ge \frac{\max(0,W_*)}d\left(1+\frac{\max(0,D_*)}{4d^2}\right),
 \quad W_*\le\min_{0<R\le r_0}
       \big[(6a-4)R+R^2/b^3+k a^3/R\big].
\]
The expression minimized is a lower bound on \(RD\).
When \(W_*>0\), (2) applies since \(D>0\), forcing \(|p|>0\).
Otherwise the bound is zero, also valid at \(p=0\).
Use the endpoint minimum if the derivative at \(r_0\) is nonpositive.
Otherwise bisect the monotone derivative fourteen times, then bound
each term on the enclosing interval.

### The region \(|p|\ge3/2\)

The shift cancels the \(p^2\) term, giving
\(z_s=-(z-\alpha)^2-V_1\), \(V_1=25/4-35g/4\).
Thus it suffices to check
\[
 \frac76\frac{(z-\alpha)^2+V_1}{25/9+z^2}
    \ \ge\ \frac{12g-4-3/4}{p^2-3/4}-12|R_s| . \tag{5}
\]
When \(g\le g_c\) this follows from signs.
For \(g\ge g_c\), take a box \(g\in[a,b],\ t=1/|p|\in[c,d]\)
and write \(D_*=D_0(a)\). Discard it if \(D_*c^2>1\).
By (2) the right side of (5) is at most \(t^2 T\), with
\[
 T=\frac{12b-4-3/4}{1-3d^2/4}
   -\frac{12r_0D_*}d(1+c^2 D_*/4).
\]
Put \(C=7/6,\ A(t)=(35/8)(1-3t/2)\), so \(\alpha^2=A(t)^2/t^2\).
When \(C-t^2 T>0\), minimizing the cross-multiplied quadratic in
\(z\) leaves the sufficient test
\[
 C\left(V_1-\frac{T A(t)^2}{C-t^2T}\right)-\frac{25}9t^2T>0.
\]
Use \(V_1\ge25/4-35b/4\). In the fraction replace \(t\) in the
denominator by \(d\), an upper bound for the fraction for either
sign of \(T\). Use \(A(c)\) in the numerator if \(T\ge0\) and
\(A(d)\) otherwise. Bound \(t^2T\) from above in the last term
and in the leading coefficient test.

Both rectangle checks use only rational numbers. The program
subdivides any undecided box into two closed children. Running
~~~sh
python3 -B verify_order_phase.py
~~~
verifies the two regions in 5,303 and 213 terminal boxes,
respectively. This completes the proof of (3).
