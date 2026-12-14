# A sharper lower bound on length near the extremal angular constant

**Theorem.** Let \(0<b\le 1/100,\ m=(1-b)/3\), and assume
\(K\ge K_{\rm hom}(m)=8m^3(1-m)^2(1-2m)\). Every regular profile
in the normalization of [the phase estimate](ORDER_PHASE.md) satisfies
\[
 \boxed{\displaystyle
 B=(\pi/\ell)^2\le b\left(1+b^2\log(1+4/b)\right)<1.002\,b.}
\]
In particular \(b=0.000874\) gives \(\ell>106.15\), and
\(b=0.0008731\) gives \(\ell>106.32\). This includes all orders
and the homogeneous profiles. The improvement comes from using
the concavity equation to control a smoothed version of the weight
for length. The [arithmetic check](verify_phase_lower.py) uses
rational bounds. The application is in [the transition
diagram](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion).

## Mean bounds

Use uniform means on \([-1,1]\), set \(\alpha=2(1-m)\),
\(\beta=2(1-2m)\), and write
\[
 F=G/m,\quad f=\log F,\quad L=P/G,\quad J=K/(GP^2),
 \quad U=\log(G^2P/(m^3\alpha)),\quad T=\bar F-1.
\]
The [integrated equations](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
give \(\bar L=2(1-\bar G),\ \bar J=2(1-2\bar G),\ \bar G<1/3\).
Since \(K=G^3 L^2 J\) pointwise, averaging logarithms and using
Jensen yields \(K\le K_{\rm hom}(\bar G)\). This polynomial is
strictly increasing up to \(1/3\), so \(0\le T\le b/(1-b)\).
The Hölder bound of [ORDER_PHASE, §1](ORDER_PHASE.md#1-the-upper-bound-by-averaging)
uses only the assumed lower bound on \(K\). It gives
\[
 \overline{(F-1)^2/F}\le\eta=(1-a)T,\qquad
 a=\frac{2m}{3(1-m)}+\frac{2m}{3(1-2m)},\qquad
 1-a=\frac{b(4b+5)}{(b+2)(2b+1)}\le\tfrac52 b.
\]
Define \(E=\sqrt{1.011\,\eta}\). Since \(\bar F\le 1.011\),
Cauchy–Schwarz yields \(\overline{|F-1|}\le E\). Also
\(\|f\|_2\le\sqrt\eta\) in the mean norm, since
\((F-1)^2/F=4\sinh^2(f/2)\ge f^2\).

Write \(R(z)=z-1-\log z\) for \(z>0\). Then
\(0\le R(z)\le (z-1)^2/z\), so \(\overline{R(F)}\le\eta\).
By the exact product identity and the two flux means,
\[
 \overline{3R(F)+2R(L/\alpha)+R(J/\beta)}
 = 3\eta-\log(K/K_{\rm hom}(m))\le3\eta.
\]
Consequently \(N=2mR(F)+\alpha R(L/\alpha)\) has
\(0\le\bar N\le(3\alpha/2)\eta\le2.01\eta\).

## Testing with a smoothed square root

Let \(d=1-x^2,\ W=4\sqrt d/\pi,\ \tau=b/4,\ A=d+\tau\), and set
\[
 h_0=4\sqrt A/\pi,\quad h=h_0-\overline{h_0},\quad
 S=\sqrt{\log(1+4/b)}.
\]
We have \(\bar W=1,\ \|W-1\|_\infty\le1,\ \|h\|_\infty\le1.28\).
Since \(A\ge1-|x|+\tau\), we have \(\overline{1/A}\le S^2\).
Subtracting a mean can only reduce the mean square. Thus
\[
 \|W-1-h\|_2\le \|W-h_0\|_2
 \le (4/\pi)\tau S\le0.32 b S.
\]
The [differential equations](HIGH_ORDERS.md) give
\[
 (Q f')'=-(3\alpha-2m)f+\alpha U+N,\qquad
 U''=-(U'-3f'/2)^2-3(f')^2/4\le0.
\]
In particular \(\overline{hU}\ge0\). Indeed the even part of \(U\)
is nonincreasing on \([0,1]\) by concavity, as is \(h\). Their
covariance is nonnegative by integrating the product of their
differences at two points.

Set \(\Delta=Q-bd\). It is zero at both ends and
\(\Delta''=6m(F-1)\). Since \(\Delta'\) has mean zero, its
absolute maximum is at most \(12mE\le4E\). Integrating from
the nearer endpoint gives \(|\Delta|\le4E(1-|x|)\le4E d\).
Use
\[
 h'=-\frac4\pi\frac{x}{\sqrt A},\qquad
 h''=-\frac4\pi\frac{1+\tau}{A^{3/2}},\qquad
 (dh')'=-\frac4{\pi\sqrt A}\left(1-3x^2+\frac{d x^2}{A}\right).
\]
The parenthesis lies in \([-2,1]\). It follows that
\[
 \|(Qh')'\|_2 \le 1.28\big(2b+4(2+\tau)E\big)S.
\]
Testing the flux equation against \(h\) and integrating by parts
twice gives \(\overline{h(Qf')'}=\overline{f(Qh')'}\), since \(Q\)
vanishes at both ends and the profiles are regular. Therefore
\[
 \overline{hf}\ge
 -\frac3{10}\left(1.28\cdot2.01\eta+
                      \sqrt\eta\,\|(Qh')'\|_2\right)
\]
by \(3\alpha-2m\ge10/3\).

Now use \(F-1=f+R(F)\) to conclude
\[
 \begin{aligned}
 \overline{WF}
 &\ge 1+T-\eta+\overline{hf}-0.32 b S\sqrt\eta\\
 &\ge 1+(1-4.44b-7.8b S)T-1.73 b S\sqrt{bT}\\
 &\ge 1+0.76 T-1.73 b S\sqrt{bT}
 \ge 1-b^3 S^2 .
 \end{aligned}
\]
In the penultimate inequality \(bS\) is increasing and at most
\(0.01\sqrt{\log 401}<0.0245\). The last step completes the
square using \(1.73^2<4\cdot0.76\). Finally the arcsine Jensen
bound in [ORDER_PHASE](ORDER_PHASE.md) gives
\(B\le1-3\overline{WG}=1-(1-b)\overline{WF}\le b+b^3 S^2\).
