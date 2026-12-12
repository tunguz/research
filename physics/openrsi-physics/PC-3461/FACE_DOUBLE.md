# A quantitative transversality test near the double end

This note gives a purely analytic estimate for the left stable test
on the \(K=0,\ J=0\) faces of
[the zero-end construction](TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles).
The estimate concerns an incoming section. No closeness to an exact
connecting orbit beyond that section is assumed.

As in [the connection problem](TAIL_CONNECTION.md) use
\(t=\sqrt{2}s,\ q=\sqrt Q,\ R=(\log q)',\ \ell=\log L,\ H=\ell'\)
and \(p=(\log(G^3L))'\), primes denoting \(d/dt\) here. Put
\(Z=(p^2+pH+H^2)/3\). Then
\[
 \begin{aligned}
 R'&=\tfrac14-R^2+Rp-(e^\ell-1)/4-Z/2,& p'&=Rp-Z,\\
 \ell'&=H,& H'&=1-e^\ell-RH,\\
 6G&=4-e^\ell+4Rp-2Z .                                      \tag{1}
 \end{aligned}
\]
Take any trajectory tending to \(E_+\), so
\(R\to1/2,\ \ell,H,p\to0\), with \(G\le1,\ 8G^3L\le1,\ p>0\).
In particular \(R>-1\) by \(R'=(3G-1)/2-R^2\) and comparison.

**Incoming test.** At a finite time \(i\) suppose
\[
 R_i\le-0.4,\qquad 10^{-7}\le p_i\le10^{-6},\qquad
                     |\alpha_i|\le10^{-6},\quad \alpha=(\ell,H).
                                                                    \tag{2}
\]
Use Euclidean norms. Write \(Y,P,A,B\) for a variational field in
\(R,p,\ell,H\), respectively. A nonzero field satisfying
\[
 |P_i|\le 10p_i |Y_i|,\qquad |(A_i,B_i)|\le 4|\alpha_i|\,|Y_i|       \tag{3}
\]
is transverse to the stable hypersurface. In fact it cannot even be
a decaying field. We prove this by a positive integral of the angular
oscillation and its first variation.

## 1. Bounds along the entire trajectory

Translate time to the **first** zero of \(R\) after \(i\), so \(i<0\).
Set
\[
 R_c=\tfrac12\tanh(t/2),\quad q_c=\cosh(t/2),\quad q(0)=1,\quad
 r=R-R_c,\quad \Omega^2=1-R_c'/2-R_c^2/4=7/8+R_c^2/4 .
\]
On the negative half \(I_-=[i,0]\), \(p\) decreases and
\(\int_- H^2\le4p_i\), since \(Z\ge H^2/4\). The angular energy
\(H^2+2(e^\ell-1-\ell)\) has derivative \(-2RH^2\), so it stays
below \(8.1\cdot10^{-6}\) and \(|\alpha|\le0.003\).
Thus \(R\ge-0.52\) on this half by (1), since below \(-0.52\)
the derivative would stay negative. Also \(R'\le0.252\) here, so
\(i<-1\). Once \(R\ge-0.4\) one has \(R'>0.088\), while earlier
\(p'\le-0.4p\). Consequently \(\int_- p\le8p_i\).

The equation for \(r\) is
\[
 r'+2R_c r=-r^2+F,\qquad F=Rp-(e^\ell-1)/4-Z/2.               \tag{4}
\]
For the linear equation on the left with zero value at \(t=0\),
the kernel in either direction away from 0 has absolute value
\(q_c(u)^2/q_c(t)^2\) for \(u\) between 0 and \(t\).
Its integral in either variable with the other fixed is bounded
by 2. Indeed integration inward gives
\((|t|+\sinh |t|)/(1+\cosh t)\le2\) and outward gives
\(2/(1+\tanh(|u|/2))\). The kernel is also at most one.
On \(I_-\) we have \(|F|\le0.00076\). The sup estimate and
continuation from zero give \(\|r\|_{\infty,-}\le0.002\).

Put \(m_c=\sqrt{q_c}\ell,\ D_c=(m_c'^2+\Omega^2 m_c^2)^{1/2}\).
With \(N=e^\ell-1-\ell\),
\[
 m_c''+\Omega^2m_c=-\sqrt{q_c}(rH+N).
\]
Since \(\sqrt{q_c}|\ell|\le1.07D_c,
\sqrt{q_c}|H|\le1.3D_c\), we obtain
\[
 |(\log D_c)'|\le \frac{|R_c R_c'|}{4\Omega^2}
                    +1.3|r|+0.55|\ell| .                     \tag{5}
\]
The zero oscillator can be omitted. Indeed \(\ell=H=0\) would
give \(p'=Rp-p^2/3\), incompatible with \(p>0\) tending to zero.
The first term integrates to less than \(0.036\) on each half.
Thus \(D_c(t)\le D_c(0)\exp(0.036+0.005|t|)\) on \(I_-\).
Using \(q_c^{-1/2}\le\sqrt2 e^{-|t|/4}\) gives
\(\int_-|\ell|<0.020\). By (4),
\[
 \int_- |r|\le 2\left(0.002\int_- |r|
       +0.52\cdot 8p_i+0.252\int_-|\ell|
       +\tfrac14\int_-(p^2+H^2)\right)<0.011
\]
after absorption. In particular \(0.98<q/q_c<1.02\) on this half.
Returning to (5) gives
\(D_c(0)\le1.1 D_c(i)\le2\cdot10^{-6}\sqrt{q_i}\).

We also need a rough lower bound on \(p_i\).
If \(h=\|H\|_{L^2[-1,0]}\), then
\(|\ell(0)-\ell(t)|\le h\) there. Integrate
\(e^\ell-1=-H'-RH\) against \(\phi=6(-t)(1+t)\).
This test has integral one and
\(\|\phi'\|_2=\sqrt{12},\ \|\phi\|_2=\sqrt{6/5}\).
It follows that
\(0.99|\ell(0)|\le(\sqrt{12}+0.52\sqrt{6/5}+1.01)h\),
whence \(|\ell(0)|\le5.2h\). From (1),
\(|H(0)|\le h+\int_{-1}^0|H'|\le8h\). Hence
\(D_c(0)^2\le100h^2\). As \(q\le1.3\) on this unit interval
and \((p/q)'=-Z/q\),
\[
 q_i D_c(0)^2\le 520p_i,\qquad
               D_c(0)\le 0.00022.                        \tag{6}
\]
For the second bound multiply the first with
\(D_c(0)^2/q_i\le4\cdot10^{-12}\).

On \(I_+=[0,\infty)\) we have \(R\ge0\), \(|\alpha|<0.00025\)
and \(p\le10^{-5}\). To see this, the angular energy is
nonincreasing while \(R\ge0\), giving the angular bound from
(6). Until \(R=0.4\), (1) gives \(R'>0.088\) and
\(p'\le0.4p\) while \(p\le10^{-5}\), proving that the cut
is reached in time less than 5 with \(p<10^{-5}\). The
derivative at \(R=0.4\) stays positive. For \(R\ge0.4\),
the constraint \(8G^3L\le1\) gives
\[
 1.6p\le 4Rp\le e^\ell-1+3(e^{-\ell/3}-1)+2Z
                         \le |\alpha|^2+p^2,
\]
so \(p\le|\alpha|^2\) there (use the strict margin in
\(1.6-p>1\)). This closes the bounds by continuation.
Also \(R\le0.52\) by (1).

Here are convenient sharpened bounds on the full interval.
Denote the sum of the two half-integrals by \(\int\), and
use \(\|\cdot\|_1,\|\cdot\|_\infty\) for norms on that interval.
We have
\[
 \begin{gathered}
 \|p\|_1\le6.2\cdot10^{-5},\quad
 \|r\|_1,\|r\|_\infty,\ \|r'\|_1,\ \|\ell\|_1,\ \|H\|_1
                      \le 0.004,\\
 0.997<q/q_c<1.003,\qquad
 \|D_c\|_\infty\le0.00024.                               \tag{7}
 \end{gathered}
\]
For details, the kernel in (4) gives \(|r|\le0.002\) on \(I_+\)
as well. On each half (5) again implies
\(D_c(t)\le D_c(0)\exp(0.036+0.005|t|)\).
This gives each of \(\|\ell\|_1,\|H\|_1\le 0.0036\).
The \(p\) bound follows by adding the negative integral, the
first five positive units and the remaining \(\int_+|\alpha|^2\).
Now \(\|F\|_1<0.00095\). Thus \(\|r\|_1<0.002\) by
the kernel bound and absorption, \(\|r\|_\infty<0.00096\)
using the pointwise kernel bound, and (4) bounds \(\|r'\|_1\).
Another application of (5) proves the last assertion of (7).

## 2. The positive angular integral

Set
\[
 \begin{gathered}
 m=\sqrt q\,\ell,\qquad E=m'^2+\Omega^2m^2,\qquad
 M=\sup\sqrt E,\qquad
 D=R'/2+R^2/4,\quad D_* = R_c'/2+R_c^2/4,\\
 N_1=(e^\ell-1)/\ell,\qquad
 \Theta=N_1-R'/2+R^2/4,\qquad W=q^{-2}.
 \end{gathered}
\]
Use the analytic value \(N_1(0)=1\).
We have \(m''+\Omega^2m=(D-D_*)m-\sqrt q\,N\).
By (7), \(\|D-D_*\|_1<0.002\). Applying the same argument
as in (5) gives
\[
 M\le0.00025,\quad E\ge0.85M^2,\qquad
  \Omega^2-0.002\le\Theta\le\Omega^2+0.13,\quad
  \Theta/\Omega^2\le1.15 .                                    \tag{8}
\]
Indeed the difference between the norms of \((\Omega m,m')\)
and \(\sqrt{q/q_c}(\Omega m_c,m_c')\) is at most
\(|r|\sqrt q\,|\ell|/2\). The total logarithmic variation bound
for \(\sqrt E\) is
\(0.072+1.07\|D-D_*\|_1+0.55\|\ell\|_1<0.077\).
Use \(D-D_*=F/2-(R^2-R_c^2)/4\) in (4),
(7), \(|F|\le 0.52p+0.252|\ell|+(p^2+H^2)/4\)
and \(\sqrt q\,|\ell|\le1.07M,\ \sqrt q\,|H|\le1.3M\)
for the coefficient bounds.

Integrating \(p'=Rp-Z\) gives
\[
 \begin{aligned}
 3p_i/q_i&= I+J,\qquad I=\int H^2/q,\qquad
 J=\int(a-1)H^2/q,\quad a(t)=\exp\left(\int_i^t(p+H)/3\right),\\
 2I&=\int W(m'^2+\Theta m^2) - W_i m_i m'_i .                  \tag{9}
 \end{aligned}
\]
In fact \((ap/q)'=-aH^2/(3q)\). For the second identity
subtract the integrand on the right from \(2H^2/q\).
The difference is \(((\ell H+R\ell^2/2)/q)'\), giving the
stated term at \(i\).

Since \(\|a-1\|_\infty<0.002\), \(\int W\le4.03\), the
pointwise bound on \(H\) gives \(p_i/q_i\le 3M^2\).
Also \(M\le2\cdot10^{-6}\sqrt{q_i}\) by (2) and (8)
at \(i\), so \(q_i>90\). Thus \(\int W\ge3.97\), because
\(\int_{\mathbb R}q_c^{-2}=4\) and
\(\int_{-\infty}^i q_c^{-2}\le2q_c(i)^{-2}\).
Now (8) and (9) give
\[
                   q_i M^2\le 2 p_i ,\quad p_i/q_i\le M^2.                          \tag{10}
\]

Multiplying (10) by \(M^2/q_i\le4\cdot10^{-12}\) gives
\(M\le0.000054\). We record the improved estimates
\[
 \begin{aligned}
 &\|\ell\|_1\le0.0007,\quad \|H\|_1\le0.00085,\quad
 \|F\|_1\le0.00022,\quad
 \|r\|_\infty\le0.00023,\quad
 \|D-D_*\|_1\le0.00024,\\
 &0.999<q/q_c<1.001,\qquad \|a-1\|_\infty\le0.0004 .
 \end{aligned}
\]
Indeed \(\int q^{-1/2}\le12\), yielding the first two bounds.
For \(F,r\) repeat (4) as in §1, obtaining also
\(\|r\|_1<0.00045\). This gives the remaining estimates.

## 3. A hypothetical stable field

Suppose a field as in (3) is stable. It decays exponentially
by the local stable graph, and so do its components in (1).
Vary the scale \(q\) by fixing its value at time \(i\)
along the varied trajectories. In the following estimates \(t\) is fixed,
\(K=\delta\log q=\int_i^t Y\), and \(n=\delta m\). The letter
\(K\) in this section denotes only this primitive. The angular
constant remains zero. Put
\[
 \begin{aligned}
 y&=4Y(0),&
 e&=\|Y-yR_c'\|_\infty+\|Y-yR_c'\|_1,&
 D_Y&=|y|+e,\\
 D_n&=M^{-1}\sup\sqrt{n'^2+\Omega^2 n^2},&
 B_*&=D_Y+D_n .
 \end{aligned}
\]
These are finite. In particular \(\|Y\|_1,\|Y\|_\infty,\|K\|_\infty
\le D_Y\). The equation for \(n\) is
\[
 n''+\Omega^2 n=(D-D_*)n+\delta D\,m
                 -\sqrt q\big((e^\ell-1)A+KN/2\big),
 \qquad
          \delta D=(Y'+RY)/2 .                                \tag{11}
\]
Here \(\delta D\) is integrable by the assumed stability.
Since \(\sqrt q A=n-Km/2\), Gronwall with the integrable
coefficients in (11) proves boundedness of \(n,n'\).
In particular
\[
  \sqrt q\, |A|\le1.07M B_*,\qquad
  \sqrt q\, |B|\le1.3M B_* .                                  \tag{12}
\]
For the second, write
\(\sqrt q B=n'-R n/2-Ym/2-K\sqrt q H/2\). The two terms
in \(Y,K\) contribute at most
\((1.07+1.3)M D_Y/2\).

We claim
\[
 \begin{gathered}
 \|P\|_1\le0.00004 B_*,\quad
 \|\delta F\|_1\le0.00022 B_*,\quad e\le0.0021 B_*,\\
 \|\delta D\|_1\le 0.125|y|+0.001 B_*,
 \qquad D_n\le0.19 |y|.                                       \tag{13}
 \end{gathered}
\]
Indeed backward integration of
\[
 P'=(R-(2p+H)/3)P+pY-(p+2H)B/3
\]
using (7) gives
\[
 |P(t)|\le 1.001 q(t)\int_t^\infty
               [p|Y|+(p+2|H|)|B|/3]/q .
\]
On \(I_-\) the integral on the right is at most
\(12B_*p_i/q_i\). For the \(p\) terms use
\(p/q\le p_i/q_i\), \(\|B\|_1\le16 M B_*\) by (12),
and for the \(H B\) term use
\(2(1.3)^2M^2 B_*\int W/3\) and (10).
Also \(\int_- q/q_i\le2.01\). On \(I_+\),
\(q(t)\int_t^\infty W\le2.01/q(t)\) and the first equality
of (9) applied from \(t\) gives \(p(t)\le2 M^2/q(t)\).
Hence there \(|P|\le10 M^2 B_*/q\), with
\(\int_+ 1/q\le4.01\). This proves the first bound.
The variation in (4) is
\[
 \delta F=pY+(R-(2p+H)/6)P-e^\ell A/4-(p+2H)B/6 .
\]
Thus the second bound follows from (7), (12) and
\(\int q^{-1/2}\le12\). The equation
\[
 (Y-yR_c')'+2R_c(Y-yR_c')=-2rY+\delta F
\]
has zero value at 0. Since \(\|r\|_\infty\le0.00023\),
the kernel estimates of §1 prove the third bound.
Finally \(2\delta D=-RY+\delta F\) and
\(\int_{\mathbb R}|R_c R_c'|=1/4\) give the fourth bound.

For the last estimate use (11). At \(i\) we have
\[
 n_i=\sqrt{q_i} A_i,\qquad
 n_i'=\sqrt{q_i}(B_i+R_i A_i/2+Y_i\ell_i/2).
\]
By (3), \(\sqrt{q_i}\,|\alpha_i|\le1.7M\), so the
initial energy norm of \(n\) is at most
\(10M |Y_i|\). Here \(|Y_i|\le0.00004 |y|+e\).
For the terms on the right of (11), their integrated
absolute values divided by \(M\) are bounded by
\[
 \|D-D_*\|_1\,1.07D_n+1.07\|\delta D\|_1
      +2\|\ell\|_1 B_*
       \le 1.07\cdot0.125 |y|+0.003 B_* .
\]
Use \(\|\ell\|_1\le0.0007\) from §2.
The linear energy norm in (11) has propagator bound
\(\exp(0.072)<1.08\) by the frequency variation.
Consequently \(D_n\le0.146|y|+0.027 B_*\).
Together with the bound on \(e\) this gives (13) and
\(B_*\le1.20|y|\). In particular \(y\ne0\), since zero
would force the entire field to vanish.

## 4. First variation of the integral

Normalize \(y=1\). Thus \(\|Y-R_c'\|_1\le0.00252\).
In particular \(\|K-(1/2+R_c)\|_\infty<0.003\)
and \(D_Y\le1.003\). Vary (9) at fixed \(i\).
One may first vary on a finite interval and let the terminal
time go to infinity. The differentiated boundary terms vanish
there by decay of the field and the estimates above.
In the derivative of \(2I\) the term from \(W\) satisfies
\[
 -2\int W K(m'^2+\Theta m^2) < -3.3M^2.
\]
Indeed \(\int W(1/2+R_c)>1.99\) by (7),
\(q_c(i)>89\) and oddness of \(R_c/q_c^2\).
The energy lies in \([0.847,1.15]M^2\) by (8).
The terms from \(m,m'\) have combined absolute value at most
\(2\cdot1.15\cdot0.19\cdot4.01 M^2<1.76 M^2\).
For the coefficient,
\[
              \delta\Theta=N_1'(\ell) A + 3RY/2-\delta F/2 .
\]
Here \(N_1'(\ell)\) denotes an ordinary derivative in its
argument. By (7), (12) and (13),
\(\|\delta\Theta\|_1<0.39\), using
\(\int |RY|\le 1/4+\|r\|_\infty\|Y\|_1+
  \|R_c\|_\infty e\). Since \(W\le1.003\),
\(\big|\int W\delta\Theta\,m^2\big|<0.46 M^2\).
The term at \(i\) is smaller than \(0.0001 M^2\) in
absolute derivative. We have proved \(\delta I<-0.53 M^2\).

Also \(\|\delta a\|_\infty<0.0004\) from
\(\delta a=a\int_i^t(P+B)/3\) and (12)–(13).
The derivative of \(J\) therefore has absolute value at most
\[
 0.0004\int W (1.3M)^2(1+2 B_*+D_Y)<0.013M^2 .
\]
On the other hand \(|Y_i|\le0.0026\), so the derivative of
the left side of (9) has absolute value
\[
           3|P_i|/q_i\le 0.078 p_i/q_i\le0.078 M^2 .
\]
This contradicts the integral estimates, proving the incoming test.
