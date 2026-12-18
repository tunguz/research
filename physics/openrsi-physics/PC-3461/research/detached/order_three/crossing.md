# A sharper flux test from travel time

Use the [first crossing argument](flux.md#first-crossing-bound) in
the central-flux orientation. This refinement works for either sign
and any order. It uses [concavity in the volume coordinate](../../../FIXED_AXIS.md#2-locating-the-high-orders)
to turn a lower bound on the time to the crossing into a smaller
upper bound on \(GH\) at the sample. No derivative of the shooting
map is needed for this exclusion.

## Bound at a sample

Fix an interior sample \(y\) with \(T_s(y)>0,\ R(y)>0\), where
\(H=GP,\ T=\log(GH),\ R=Q_x-Q(\log H)_x\).
Let \(h=\sqrt{K/2}\), \(g_y=G(y)\) and \(Y=(GH)(y)/h\). Define
\[
 p=\max(0,r(y))^2,\quad D=(16+p)/32,\quad B=\min(1,\max(3/5,D)),
 \quad V_0=\max(4,p).
\]
If \(H(y)>h\), let \(c\) be the first contact with \(H=h\) to
the right of \(y\). By the first crossing argument,
\[
 g_y<Y<m=G(c)\le B,\qquad L(c)=h/m^2.
\]
Use any \(\ell\ge0\) with \(\ell\le L(c)\), for example \(h/B^2\).
Then a valid upper bound on **the warp at contact** is
\[
 M=\min\{B,\max(3/5-\ell/5,D-\ell/8)\}.
\]

Choose any \(\theta>\max(1/2,g_y)\). Set
\[
 \gamma=8\theta-4+\ell,\quad
 N=6\gamma(\theta-g_y),\quad
 E=(V_0-\gamma)(11\theta+5g_y).
\]
The strengthened bound is
\[
 \boxed{
 Y\le
 \begin{cases}
 \theta, & 4\gamma\ge V_0,\\[2pt]
 \max\{\theta,\,M E/(E+N)\}, & 4\gamma<V_0.
 \end{cases}}                                                    \tag{1}
\]
When \(H(y)\le h\), only the first term \(\theta\) is needed.
One may take the smallest upper bound on \(Y\) from several choices of
\(\theta\). In each new application \(M\) must still bound \(m\).

## Proof

Suppose \(Y>\theta\), so \(H(y)>h\) and \(m>\theta\).
Write \(a=(\log G)_s,\ z=(\log H)_s,\ t=T_s=a+z\). Throughout
\([y,c]\) we have \(t>0\) and \(G\le m\). Indeed \(T\) increases
to its maximum and \(H\ge h\) up to first contact. The contact
precedes that maximum, since \(R\) must decrease somewhere before
the maximum. Put \(b=\sqrt{V_0}\). We have
\[
 12m-4\le12B-4\le\max(16/5,\,2+3p/8)\le V_0 .
\]
Consequently \(r\le b\) throughout by comparison with the constant
supersolution \(b\) of \(r_s=6G-2-r^2/2\).

**Time to contact.** Wherever \(r\ge0\), the energy identity in
[the flux proof](flux.md) and completion of the square give
\[
 -4<6G-4+L+J
 = r^2-\tfrac34(a-r)^2-\big(z-(r+a)/2\big)^2.
\]
Hence \(a\le b+\sqrt{(4b^2+16)/3}\le8b/3\), since \(b\ge2\).
For \(r<0\) we have \(rt<0\), so the energy is at most
\(-3a^2/4\) and the same upper bound on \(a\) holds.
With \(\Delta s=s(c)-s(y)\), integrate \(a\) to obtain
\[
 \tfrac83 b\Delta s\ \ge\ \log(m/g_y)\
 > \log(\theta/g_y)\ \ge\ 2\frac{\theta-g_y}{\theta+g_y}.
\]
Thus \(b\Delta s>\rho=3(\theta-g_y)/(4(\theta+g_y))\).
The logarithmic inequality follows by differentiating the difference
on \([1,\infty)\).

**Growth of \(GH\).** At first contact \(z(c)\le0,\ J(c)=2m\).
Using \(a=t-z\) there, the energy implies
\[
 \gamma<8m-4+L(c)=rt-t^2+3zt-3z^2
       \le t(b-t)\le V_0/4.
\]
This proves the first case by contradiction. Moreover \(t(c)>\gamma/b\),
so \(t(c)>\gamma b/(V_0-\gamma)\) by substitution into \(b-t(c)\).
Since \(T_x\) is nonincreasing, \(T_s=\sqrt Q\,T_x\), and
\((\log Q)_s=r\le b\), at each intermediate time \(s\)
\[
 T_s(s)\ge t(c)\exp\big(-b(s(c)-s)/2\big).
\]
Integrating and using \(e^u\ge1+u\) gives
\[
 \log(m/Y)>
 \frac{2\gamma}{V_0-\gamma}\frac{\rho}{2+\rho}
 =\frac{N}{E}.
\]
Exponentiating yields \(Y(1+N/E)<m\le M\), proving (1).

## Exact arithmetic and interval use

An implementation may replace \(g_y,V_0,B,M\) in (1) by upper
bounds and \(\ell\) by a nonnegative lower bound. The second case
has \(E>0,\ N>0\). Increasing \(g_y\) or \(V_0\), or decreasing
\(\ell\), increases \(E\) or decreases \(N\), weakening the
improvement. Require the strict \(\theta>g_y\) using the upper
bound. If the first case is uncertain, use a lower bound on
\(\gamma\) and an upper bound on \(V_0\) to decide the cases
for those conservative values. Retain the old bound whenever
the new test is inconclusive. For \(0<K\le1/128\) one can use
\(h\ge8K\) as before.

For example, at \(K=1/128,\ g_y\le1/5,\ r(y)\le2\) use
\(B=5/8,\ \ell=4/25,\ M=121/200\). Taking \(\theta=57/100\)
gives \(Y\le57/100\). These are conditional inequalities at a
sample satisfying the flux signs.

Run <code>python3 -B research/detached/order_three/crossing.py</code>
from PC-3461 for exact checks on the algebra, signs, comparison
constants and example. The differential inequalities above are written
proofs outside Lean. This estimate alone gives no angular count.
