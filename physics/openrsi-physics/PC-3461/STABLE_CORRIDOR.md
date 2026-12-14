# Excluding angular transitions through the canonical range

Use ordered axes and \(\Lambda=-1,\ c=1\). Put
\[
 m_c=\frac{1+(1/16)^2}{3},\qquad
 K_c=8m_c^3(1-m_c)^2(1-2m_c)
      =\frac{562917682741631}{12824703626379264}.
\]
Then \(K_{25}<K_c<K_{26}\) in [homogeneous resonance notation](HIGH_ORDERS.md).

**Theorem, computer-assisted.** For every \(K_c\le K<K_*=32/729\),
every regular stable cap tending to the upper equilibrium has a nonzero
gradient of its stable test in the two regular initial data at fixed \(K\).
Consequently, at **all sufficiently high orders**, the entire order
surface over this strip, with its resonances adjoined, is a disk. It has
one critical point of \(K\), the nondegenerate global maximum. Every
fiber strictly below that maximum in the strip is one circle. Every
non-affine profile in this strip at these orders belongs to a component
whose closure meets Kerr.

The order cutoff remains existential. In particular the inequality
with \(K_{26}\) gives no such cutoff. The length of this angular strip
is more than twenty times that of the previous
[explicit high-order strip](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion).
The proof gives no exclusions below \(K_c\).

The main change is **scalar comparison between successive time cuts**
during the long passage. On a stable trajectory a corrected radial
coordinate obeys an autonomous differential inequality. Its lower
and upper solutions enclose it throughout the passage irrespective of
its accumulated angular phase. Reimposing this comparison at each cut
prevents successive overestimates from growing in the radial direction.
An independent comparison backwards from the equilibrium and a short
transfer from the axis put every possible stable shot in the tested
initial box. The [replay](verify_stable_corridor.py) uses the original
axis recursions in temporary files. This argument is outside Lean.

## 1. Equations and common bounds

Keep [the canonical coordinates](ADS_CANONICAL.md#1-coordinates-and-criterion)
and [inner scaling](ADS_INNER.md#1-a-compact-scaled-domain). Thus
\(\gamma=\sqrt{3m-1}\) on the upper homogeneous branch, and
\(0<\gamma\le1/16\). Take \(\gamma\le d\le1/16,\ z=d^2,\ \lambda=\gamma^2/z\).
In scaled time \(t\), the canonical equations and corrected variables are
\[
 \begin{gathered}
 U=u/z,\quad E=e/z,\quad M=-U,\quad R=q'/q,\quad p=U',\quad Z=dE',\\
 R'=D_U/2-R^2,\quad p'=Rp-3Z^2=D-Rp,\quad
 Z'=-RZ-D_E/(6d),\qquad 2Rp=D+3Z^2,\\
 X=U+\tfrac34 zE^2,\quad N=-X,\quad
 Y=p+\tfrac32 dE(Z+dRE/2),\\
 2RY=D+3(Z+dRE/2)^2+\tfrac34 zR^2E^2,\qquad
 N'=-Y+\tfrac34 zRE^2 .
 \end{gathered}                                                     \tag{1}
\]
Here \(N\) is a radial variable, independent of the order index. The
potential \(D\) is given by the four exponentials in
[the canonical test, §2](ADS_CANONICAL.md#2-the-slow-equations), with
the indicated \(m,z\). On a stable shot \(M,p\ge0\) since
\((p/q)'=-3Z^2/q\le0\) and \(p,U\to0,\ R\to\gamma/d>0\).
We allow the constant profile throughout.

Use the ranges in [the inner proof, (2)](ADS_INNER.md#1-a-compact-scaled-domain)
with \(\eta\le0.803\) replacing \(0.802\). They hold on the larger
box in the physical coordinates
\[
 0\le\gamma^2\le0.00391,\quad -0.0391\le u\le0.00782,\qquad
 |e|\le0.045.
\]
The rational interval check uses 8, 16 and 16 subdivisions respectively.
It includes the derivative values at zero and the bounds
\[
 \begin{array}{c}
 0.73\le D_{UU}\le0.87,\quad 17.3\le D_{EE}\le24,\quad
 |D_{UUU}|\le0.47 z,\quad |D_{UUE}|\le1.1z,\\
 -1.4z\le D_{UEE}\le-0.2z,\quad |D_{EEE}|\le68z,\quad
 |\eta/4-1/5|\le0.00075,\qquad 1.82<\Omega<1.826.
 \end{array}
\]
Here \(\eta=6m(1-m)/(2-m),\ \Omega^2=6-8m\).
Consequently on \(0\le M\le10,\ |e|\le0.045\),
\[
 \begin{gathered}
 D_U\le2\lambda,\quad
 D\ge-2M+8.65E^2,\qquad D\ge-2M+0.36M^2+8.6E^2
                      \ge-2.8+8.6E^2,\\
 |p-Y|\le0.148 d(2RY+2.8).
 \end{gathered}                                                     \tag{2}
\]
Indeed the change in \(D_U\) from \(E=0\) is at most
\(z(1.1M|E|-0.1E^2)\), while \(D_U(U,0)\le2\lambda-0.73 M\).
The linear cost in the lower bound on \(D\) is at most
\(0.55 z M^2 |E|\). Absorb it in \(0.365 M^2\) for the first
bound, or in \(0.005M^2+0.05 E^2\) for the second. The last
inequality follows by the corrected energy and arithmetic-geometric
mean. Wherever \(R'\le1-R^2\) holds up to the positive end,
\(R\ge-1\) by comparison and the positive limit of \(R\).

### The slow error bounds in the larger box

For \(-10\le X\le2\), the differential enclosures in
[the inner proof, §4](ADS_INNER.md#4-differential-enclosures)
still apply. In particular
\[
 |Y'+\lambda N-\eta N^2/4+\tfrac34 zR^2 E^2|
 \le z\left(0.04|N|^3+0.14M^2|E|+2.9|E|^3\right).                \tag{3}
\]
Here are the bounds affected by the enlargement. The half-difference
\[
 B=\tfrac12\left(D_U(U,E)-
            \int_0^1 D_U(U+s(X-U),0)\,ds\right)
\]
has \(|B|\le(0.55 z M+0.52 |e|)|E|\le0.046|E|\).
By differentiating with \(U,E\) independent, both partial derivatives
have magnitude below \(0.07\). Indeed their respective bounds are
\((1.1|e|+0.47 z|X-U|/2)/2\) and
\((1.1z M+1.4|e|+0.75\cdot0.87|e|)/2\).
Thus the term \(3BE^2/4\) in \(H_0\) of that proof fits the same
bounds on \(H_0,(H_0)_U,(H_0)_E\), since
\[
 68/24+0.75(0.046)<2.9,\quad
 0.075+0.75(0.07)<0.14,\quad
 68/8+0.75(0.07+2\cdot0.046)<8.8.
\]
The estimate (5) there uses \(8.65-0.2-9\cdot0.75z>8.4\).
For the \(S=R-1/t\) error, replacing \(M^2\) by \(X^2\) in
\(0.12 zM^2\) adds at most \(0.12\cdot20\cdot0.75 z^2E^2\),
absorbed by the \(0.7zE^2\) allowance since
\(0.35+0.375\cdot0.803+1.8z<0.7\).
The bound \(|D_U|\le2.05+M\) for the angular norm holds when
\(zE^2\le2.2\), using \(D_U\ge-0.87M-1.1z M|E|-0.7 z E^2\).
We will only use that norm with this bound.

## 2. A scalar comparison on the inner box

Set \(d_*=1/16\). Assume initially \(-u_i\le10d_*^2\) and
\(|e_i|\le7d_*^{3/2}/4\) at the regular axis. Choose
\[
 d=\max\{\gamma,\sqrt{-u_i/10},(4|e_i|/7)^{2/3}\},\qquad
 \mu=u_i/z,\quad \nu=e_i/d^{3/2}.
\]
As in the inner proof, either \(\lambda=1\) or the data lie on
one of three exclusion faces in \((\mu,\nu)\). We first bound
the angular state on every such stable shot, including inside the
regular axis germ.

While the hypotheses of (2) hold, \(q''\le q\), so
\(R\le\coth t\) by comparison from the regular zero of \(q\). Then
\(p/\sinh t\) is nonincreasing. At the axis \(p/t\to D_i/2\)
by (1). Taylor's formula gives
\[
  0\le D_i\le 47+36.75/d
\]
using \(0.435 M_i^2+0.55zM_i^2|E_i|+12E_i^2\) and
\(|E_i|\le1.75/\sqrt d\). For \(t\le1/4\),
\[
 \frac{p(t)}{\sinh t}\le D_i/2,\qquad
 8.65 E^2\le 2Rp+2M\le1.04D_i+20 .
\]
For \(t\ge1/4\) the other estimate
\(p(t)\le M_i\coth(t/2)\) follows by integrating the monotonicity
inequality backwards. Hence \(8.65 E^2\le2\cdot4.084\cdot10
\cdot8.042+20\) there. Both estimates imply \(|e|<0.045\)
and \(zE^2<2.2\) throughout, by substitution at \(d_*\) and
continuation. This also ensures \(-10\le X\le2\).

### A stable trajectory must stay in a narrowing region

Now take \(\lambda=1,\ t\ge1\). Then \(R\le1.32\),
\(p\le4M\) by [the half-unit integral argument](ADS_INNER.md#3-uniform-bounds-on-stable-trajectories).
By (1)–(2), \(E^2\le1.46M,\ N\le M\le1.005 N\). Define
\[
 f_\pm(v)=v\sqrt{1\pm0.065-2v/15}.
\]
We claim that for \(0\le N\le6\),
\[
             f_-(N)\le Y\le f_+(N).                            \tag{4}
\]
On both boundaries up to \(N=6.1\), the corrected energy gives
\(E^2\le0.55 N,\ |E|\le1.84\). Indeed \(Y\le1.033N\).
The derivatives satisfy \(|f_\pm'|\le1.1\) on this interval by
direct differentiation. Combining (1) and (3) gives
\[
 |Y'+N-N^2/5|+1.1|N'+Y|<0.04 N\qquad(N>0).
\]
Use \(f_\pm f_\pm'=(1\pm0.065)N-N^2/5\). Thus the derivative
of \(Y-f_\pm(N)\) has the sign of \(\pm1\) on that boundary.
A nonconstant stable shot is between the two boundaries eventually,
since [the canonical slow estimate](ADS_CANONICAL.md#3-forward-bounds-and-weights)
gives \(|Y-g(X)|\le5.91 z M<0.024 N\) and \(g(X)/N\to1\).
Once \(N\le6\), monotonicity of \(M\) keeps \(N<6.1\) thereafter,
so the derivative signs give (4) backwards. The constant case
satisfies (4) directly.

### Comparison at the next cut

Throughout this region \(|N'+Y|\le0.006 N\) by \(E^2\le1.47 N\).
Thus \(N\) decreases at positive \(N\), and for \(h=1/32\) and
\(l\le N(t)\le b<6\), \(l\ge0\), put
\[
 k=\sqrt{0.935-2b/15}-0.0061,\qquad
 j=\sqrt{1.065-2l(1-1.05h)/15}+0.0061.
\]
Then
\[
        l(1-hj)\le N(t+h)\le b(1-hk+h^2k^2/2).                \tag{5}
\]
Indeed throughout the step, \(N\ge l(1-1.05h)\) follows from
\(N'\ge-1.05N\), and \(N\le b\). Inserting these bounds into
(4) gives \(-jN\le N'\le-kN\). Integration and the alternating
exponential bounds give (5). This argument also covers \(N=0\).
The lower endpoint for \(Y\) in (4) is bounded by evaluating
\(f_-\) at both ends and taking the minimum. For the upper endpoint
take the value of \(f_+\) nearest its peak at \(5\cdot1.065\).
These extrema follow by differentiation.

The certificate intersects its enclosures with (4) and (5).
It excludes the three faces and, for \(\lambda=1\), excludes
the input or verifies a regular initial variation violating
[the stable tangent inequality](ADS_CANONICAL.md#1-coordinates-and-criterion).
The full range \(d\le1/16\) is permitted by that inequality.
Thus the scale must be \(\gamma\), both initial inequalities with
\(d_*\) replaced by \(\gamma\) are strict, and the stable test
has nonzero gradient. This last step requires the finite check in §4.

## 3. Every stable cap reaches the inner box

Return to \(d=\gamma\). Use the backward approach of
[the exterior proof](ADS_EXTERIOR.md#1-backwards-estimates),
with the following new quantitative estimates. Start near the
positive end and continue backwards while \(M\le10,\ |e|\le0.045\)
and \(r=dR\le1.7\). We will prove
\[
       M<9.63,\quad |e|<0.025,\quad Y<5.2,\quad p<7.9 .         \tag{6}
\]

### First part of the backward argument

In the part \(R\le3.5\) the upper bound on \(R\) persists forwards
since \(R'\le1-R^2\). We have \(p<6M\) on any nonconstant
trajectory by the half-unit integral test using \(p'\ge-2M-3.5p\).
Indeed a starting value at least \(6M\) would give the lower
bound \(((6+2/3.5)e^{-3.5v}-2/3.5)M\) for the value after time
\(v\), using the starting \(M\) on the right. Its integral to
\(1/2\) exceeds \(M\). Thus by the energy \(E^2\le44M/8.65\),
so \(N\le M\le1.016 N\). Put \(A=1.105\). We claim
\[
       N<7.5 A,\qquad Y\le F(N)=N\sqrt{A-2N/15}.              \tag{7}
\]
This holds at sufficiently late times by the slow estimate in §2.
At \(Y=F(N),\ 0<N<7.5A\), one has
\(Y<3.354,\ Y\le1.052N\) and the corrected energy gives
\(E^2\le1.09N,\ |E|<1.76\). In differentiating \(Y-F(N)\)
the error from \(N'+Y\) is at most
\(0.75 z\cdot3.5\cdot1.052\cdot1.09 N\). For \(N\le6\) use
\(|F'|\le1.052\). For \(N\ge6\), \(D\ge8.6E^2\) and \(D>0\),
so \(E^2/Y\le2R/8.6\). Multiply by
\(|A-N/5|\le A/2\) to bound \(|F'| E^2/N\).
Since \(F F'=A N-N^2/5\), (3) gives
\[
                (Y-F(N))'\ge(A-1-0.1)N>0 .
\]
The arithmetic for the two barrier derivatives is in the driver.
At \(N=7.5A\), \(D>0\) implies \(R,Y>0\), incompatible with
\(Y\le F(N)=0\). This proves (7) by continuation. In particular
\(E^2<1.76^2\) everywhere in this part by (2) and \(Y\le3.354\).
To see this also for \(Y<0\), use \(p\ge0,\ R\ge-1\) in (2)
to get \(-Y\le0.148d(-2Y+2.8)\), whence \(-Y<0.027\).
Hence \(M<8.30\), and (2) gives the remaining bounds of (6).

### Second part of the backward argument

Let \(M_b,N_b,Y_b\) be the values at \(R=3.5\). In reverse time \(v\)
we have \(dR/dv\ge R^2-1\). On this part bootstrap \(Y\le5.4\).
The corrected energy gives
\[
 d|E|\le\sqrt{(2\cdot1.7d\cdot5.4+2.8z)/8.6}<0.368,\qquad
              -0.102\le N\le10 .
\]
This implies \(|e|<0.025\). From (3) we get
\[
 \frac{dY}{dv}\le1.36+(0.125d+0.088r^2)(2RY+2.8).             \tag{8}
\]
Indeed \(N-0.1995N^2+0.04z|N|^3+0.14 z M^2 |E|<1.36\).
For \(N\le4\) use \(M\le4.102\). Otherwise use
\(N-0.1995N^2\le0.808,\ M\le10\). Also
\(2.9 z |E|^3\le2.9\cdot0.368d E^2\).
The right side of (8) follows since
\(E^2\le (2RY+2.8)/8.6\).

The time in this part is less than \(0.294\). Use
\(dv\le1.09\,dR/R^2\) and \(d\log(1.7/(3.5d))<0.129\).
Thus the integral of the coefficient of \(Y\) in (8) is below
\(1.09(0.25\cdot0.129+0.088\cdot1.7^2)<0.313\).
The remaining integral is less than
\(1.36\cdot0.294+2.8d(0.125\cdot0.294+1.09\cdot0.088\cdot1.7)
<0.435\). Consequently
\[
       Y\le (\max(Y_b,0)+0.435)e^{0.313}<5.2 ,
\]
closing the bootstrap. Equation (2) gives \(p<7.9\).
For each positive upper bound \(B\) on \(Y\), integration of
\(p\le B+0.148 d(2RB+2.8)\) gives
\(M\le M_b+0.336 B+0.0078\).
Take \(B=5.2\) when \(M_b\le7.87\). Otherwise
\(N_b>7.86\) by the angular bound at the cut, and (7) gives
\(Y_b<1.88\), so one can take \(B=3.2\).
Both choices give \(M<9.63\). This proves (6) up to
the crossing \(r=1.7\), which exists since \(r\) diverges
at the regular axis.

### Quarter-interval transfer

On this whole backward segment we now have
\[
  -0.0378<u\le0,\quad |e|<0.025,\quad e^{|\chi|}<1.014,\quad
  0\le u_s<0.0021,\quad |e_s|<0.048 .
\]
Here \(s\) is proper distance. Use \(\chi=ae-bu,\ a<0.303,\ b<0.141\)
as in the canonical coordinates, together with \(u_s=e^\chi d^3 p\),
\(e_s=e^\chi z Z\) and \(3Z^2\le2Rp+2.8\).
At the crossing \(x=x_c\), (1) gives
\(Q_x/(2\sqrt Q)=e^\chi r-\chi_s>1.66\).
The [quadratic comparison at this cut](ADS_EXTERIOR.md#2-returning-to-a-fixed-volume-cut)
therefore gives \(x_c\le0.396\sqrt{Q(x_c)}\), hence \(x_c<0.23\).
Indeed \(1-2(1.66)(0.396)+2(0.396)^2<0\) and
\(Q(x_c)\le x_c+2x_c^2\).

At \(x=1/4\), \(Q\ge3/16,\ Q_x\ge1/2\), so
\(\widehat r=Q_x/(2\sqrt Q)+\chi_s>0\), using \(Q\le3/8\).
Since \(G=m\exp((1/2-a/3)u+e)\), we have
\[
 |G-1/3|<0.016,\qquad |G_x|<0.045,\qquad
 6G+L+J-4+3(e_s+\widehat r e/2)^2+\tfrac34\widehat r^2 e^2
                 \le0.00260\,\widehat r.
\]
The last bound multiplies the corrected energy by \(d^4 e^{2\chi}\)
and uses \(2d^3e^\chi Y<0.00260\).
The same [jet estimates](ADS_EXTERIOR.md#3-the-regular-jets-and-the-finite-check)
still put the axis in \([1/8,5/8]\times[1/256,321/256]\) in
\((g,P_0)\). Indeed for \(\ell=G_{xx}(0)\ge0\), use
\(\ell<4.59\) and \(G(1/4)\in(0.317,0.350)\) to get
\(0.317-0.045/4-4.59/32<g<0.350+0.125\).
For \(\ell<0\), \(0.317<2g+0.0225\) and
\(g\le0.350+0.125+2.18/32\). The upper bounds on \(P_0\) and
\(D_g\) are unchanged, and \(K>0.043\) still gives the lower
bound on \(P_0\).

The short transfer certificate now covers the whole jet box for
\(0\le\gamma^2\le1/256\). It either contradicts the necessary
estimates above or proves \(-u_i<0.03906,\ |e_i|<0.02734\).
These are strictly inside the initial bounds of §2. This removes
the inner-box assumption.

## 4. Computation and topology

From the PC-3461 folder run

~~~sh
python3 -B verify_stable_corridor.py
~~~

Use SymPy and Clang C++20 with the
[inner arithmetic assumptions](ADS_INNER.md#6-arithmetic-and-replay)
and [exterior series proof](ADS_EXTERIOR.md#scalar-series).
The driver verifies the SHA-256 digests of its three inputs before
changing constants and adding the scalar comparison in temporary
copies. It runs the original canonical tangent calculation as well.
The exponential-series norm for the inner germ uses weight \(1/32\)
in place of \(1/8\), with the same required test at \(1/4\).
The norm remains submultiplicative. Converting the norm error into
derivative errors divides by the new weight. The tail proof with
weight \(1/64\) is unchanged. The new root boxes cover
\(0\le\sqrt d\le1/4\) by 16 exact dyadic intervals and both
half-ranges in \(\nu\) for \(\lambda=1\), plus the three exclusion
faces over that entire scale range.

The extra scalar comparisons use square roots with arguments at
least \(0.135\) when \(0\le l\le b<6\). The code relaxes the
bounds on \(Y\) and the lower bound on \(N\) by \(10^{-8}\)
relative plus \(2^{-900}\) absolute. For the upper bound on \(N\)
it uses the original outward factor \(1+2^{-38}\) plus \(2^{-900}\).
Here fewer than 40 operations are used per path, the subtraction
inside a square root loses a factor of less than 16 and the factors
in (5) are above \(0.96\). Thus even \(40\cdot32\cdot2^{-52}\)
is within the smaller relative allowance. If an input interval
after clipping to \(N\ge0\) protrudes past zero by rounding, the
upper bound in (4) can be evaluated with the right endpoint
raised to zero. The arguments at zero are interpreted by continuity.
Every failure to certify a box requires both halves or a failed replay.

The completed replay passed the following tests.

| Test | Coverage |
|---|---:|
| Exterior boxes visited | 4,265,115 |
| Direct inclusions | 441,089 |
| Quarter-interval series trials | 3,820,367 |
| Inner tangent tests | 9,376 |
| Inner exclusions | 17,838 |
| Inner trial steps | 3,098,135 |

Finally apply the compact-band argument of
[the transition proof, §9](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion)
from \(K_c\) up to a fixed \(\widehat K\) in the
[upper disk range](NEAR_EXTREMAL.md). A sequence of angular critical
points with orders tending to infinity on that compact band would
give a limiting stable shot with vanishing planar gradient, excluded
by the certificates. The resulting regular product collar respects
the affine arc on each side and attaches to the upper disk.
This proves the stated topology and excludes detached components
in the expanded high-order strip.
