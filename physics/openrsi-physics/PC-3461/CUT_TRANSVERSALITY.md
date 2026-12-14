# A uniform obstruction to criticality at the incoming cut

The subsequent [finite vertex theorem](FINITE_VERTICES.md)
fixes \(a=5\) for any remaining failure of regularity and
reduces the lower-bound problem to two ordinary jet derivatives.

Use the [scaled core](SCALED_CORE.md), [interior coordinates](EFFECTIVE_TRANSFER.md)
and [incoming-axis normalization](EFFECTIVE_INCOMING.md) with
\(m\) the upper root, \(\gamma=\sqrt{3m-1},\ \chi=\gamma^2\),
\(N=n\gamma,\ M=10^{220}\gamma^{-10}\). Assume
\[
                     N\ge10^{18}+10^7\log M.                      \tag{1}
\]
All constants below are independent of \(K\), including as \(K\to0\).

**Result.** Consider a non-affine profile at which one cannot
solve the matching equations smoothly with \(K\) a regular
coordinate. Orient the smaller slope first. Let \(a\) be the
left end in proper distance \(s\) of
\(I=\{s:\operatorname{dist}(s,\partial)\ge5,\ U\ge-100\}\).
Use the cut
\[
 s_c=a+(2\cdot10^{13}+2000\log M)/\gamma.
\]
The axis map at the cut uses **fixed** \(s_c\) when varying the
data of this profile. Write \(Y=R-2,\ \xi=S^{-1}\Gamma\), and
let \(P\) be the scaled derivative of \(U\), using the coordinates
of the interior proof. Then
\[
 \boxed{\quad \|\xi\|>e^{-10^{16}} M^{-100000},\qquad
 |\Phi|+\|d\Phi|_{\mathcal A}\|<e^{-N/4}.\quad}                    \tag{2}
\]
Here \(\Phi=P-P_s(Y,\xi)\) is the stable residual for the
constant reference \(R_c=2\), and \(\mathcal A\) is the tangent
plane to the regular incoming axis surface in \((Y,\xi,P)\)
at fixed \(K\), with Euclidean metric. The lower mode bound
holds without a singularity assumption on the one-sided cases
left after the regularity tests in §1.

The second inequality gives a fixed positive accuracy to target
in a finite-cut tangent calculation. The first removes the loss
from polar differentiation even for a jet tending to zero and
arbitrarily long passages near \(G=1\). The result does not bound
the restriction of \(d\Phi\) from below. The transversality
calculations for [exact stable shots](FULL_PROJECTION.md) do not
by themselves supply such a bound at finite profiles.

For example, on \(\gamma\ge e^{-10^{16}}\) one has
\(\log M<2\cdot10^{17}\). Thus if the sum in (2) is bounded
below by \(e^{-B}\), \(B\ge0\), for the remaining one-sided
axis data throughout this band, then
\[
          n\ge \left\lceil e^{10^{16}}(10^{25}+4B)\right\rceil
\]
suffices for regularity throughout the band. Below this
\(\gamma\) range the [upper-strip bound](BOUNDED_CAP.md#7-a-uniform-order-bound-on-a-larger-strip)
is already numerical. The unknown \(B\) is the essential
missing estimate in this reduction.

## 1. Location of the cut

By [the two-sided theorem](EFFECTIVE_ENDS.md#6-two-terminal-matches-from-a-crossing)
we may omit profiles with both sides of the crossing in the
scaled interval \(J\) at least \(H_*+1=1000\log M+1\) long.
Otherwise the longer side points to the larger slope by
[the slope comparison](EFFECTIVE_STRIP.md#1-balanced-slopes-force-two-long-sides),
also when \(J\) has no crossing. The comparison gives
\(\log(a_R/a_L)>1.44N\), since \(\pi/\omega>1.72\).
From \(I\) to \(J\) the left trim is at most
\(1.23\cdot10^{13}/\gamma\). Thus \(s_c\) is on the positive
side in \(J\), more than 100 scaled units after any crossing.
From this cut to the end of \(J\) there remain more than
\(N/3+2\) scaled units by \(|J|_t\ge N/2\). We have
\(|Y|<10^{-25}\) throughout this segment by the radial estimate
there, including the \(2\tanh\) comparison in the crossing case.
The [actual outgoing match](EFFECTIVE_ENDS.md#4-why-actual-long-profiles-reach-this-graph)
therefore applies with \(R_c=2\), since that argument requires
only such a segment in the transfer ball. Its length \(T\)
from the cut to the normalized outgoing section satisfies
\(T>N/3\).

Normalize the incoming axis to unit slope in volume \(x\).
Write \(\mu=G_{xx}(0)=\chi^3\lambda\). By
[the small-jet dichotomy](EFFECTIVE_INCOMING.md#3-propagation-from-an-arbitrary-smaller-axis)
and its regular matching conclusions, we need only consider
\[
 |\lambda|>M^{-60000}\quad\text{or}\quad
 0<\lambda\le M^{-60000},\quad g=G(0)>.9,\quad 1-g<\mu.
\]
Indeed the other cases in that argument give local coordinates
near the homogeneous graph or a two-sided crossing. In the
second case the [axis bootstrap](EFFECTIVE_INCOMING.md#5-cancellation-of-the-small-jet-near-g1)
gives \(G>.9\) on \(0\le x\le .01/\sqrt{\mu}\).

## 2. Suppressing the loss at small angular constant

Use \(q=\sqrt Q,\ r=2q_s/q,\ p=U_s,\ v=(\log G)_s,\ L=e^U/G^3\).
Put
\[
 A=QG_{xx},\quad B=Q^{3/2}G_{xxx}/G,\quad C=A/G.
\]
The [mode equations](EFFECTIVE_ENDS.md#1-regular-axis-and-volume-coordinate)
and [shell identities](EFFECTIVE_TRANSFER.md#2-uniform-coordinates-on-the-energy-shell)
give
\[
 A_s=rA+GB,\qquad B_s=-10 A-3rB/2,\qquad
 C=2G+L-2+v^2-rv,\qquad B+(2r-v)C=Lp-(2+L)v.                  \tag{3}
\]
The last identity cancels the cubic term. Define
\(b=a+1.22\cdot10^{13}+1\). We first prove
\[
                  \max(|A|,|B|)(b)>e^{-10^{15}} M^{-60001}.   \tag{4}
\]

If \(a>810\), then \(U(a)=-100\). At \(s_*=a-402\) the
[entrance bounds](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros)
give
\[
 G>e^{-10^{-5}},\quad |v|<.05,\quad |r|\le3,\quad
 e^{-5800}< L <10^{-8},\quad .6<p<14.
\]
Indeed \(|p|\le14\) from \(s_*\) to \(a\), and \(U\) is
increasing here by concavity in volume. The energy identity
\(rp=p^2-3pv+3v^2+6G+L+J_{\rm ang}-4\), with
\(J_{\rm ang}>0\), first gives \(p>.6\) by
\((r+3v)p\ge6G-4\), and then \(rp>2.26\).
If \(|B|,|C|\le L/1000\), (3) implies
\[
 |v|\le 8L,\qquad
 rv\ge(2.26-.024)L/(2+L)>1.1L.
\]
But the first formula for \(C\) gives
\(rv\le L+64L^2+L/1000<1.01L\). Thus the mode norm at
\(s_*\) exceeds \(e^{-5900}\) even if the incoming jet
is arbitrarily small. The matrix in the first two equations of
(3) has maximum row sum at most 15 up to \(b\). Integrating
the inverse norm bound gives (4).

If \(a\le810\), then \(b<1.23\cdot10^{13}\). Here
\(G(b)<.9\) since \(|\log(G/m)|<.5\) by
[the first trim](SCALED_CORE.md#1-a-radial-comparison-independent-of-the-order).
Thus in the second jet case of §1 we have
\(.01/\sqrt\mu<x(b)<e^{2b}\), using
\(q\le\sinh(\sqrt2 s)/(2\sqrt2)\). Hence
\(\mu>e^{-10^{14}}\). In the first case
\(|\mu|>M^{-60001}\) since \(\gamma^6>M^{-1}\).
At \(x=.001\), \(Q\ge x-x^2\), and the regular
[initial layer bound](EFFECTIVE_ENDS.md#2-a-polynomial-loss-for-both-propagation-directions)
gives \(|G_{xx}-\mu|\le .012|\mu|\) by integrating the
two mode equations. This is at proper distance between .05
and .1 by the quadratic comparisons \(x-x^2\le Q\le x+2x^2\).
From here up to proper distance 2 the Riccati comparison gives
\(|r|\le 50\), and from 2 to \(b\) it gives \(|r|\le3\).
Apply (3) backwards in norm with bounds 90 and 15 on the
respective pieces. This proves (4) also in this case.

## 3. Polynomial loss from the corrected radial bound

On \([b,s_c]\), \(|\log(G/m)|<.5\) and \(h=U_0-U\le.01\).
Use \(\widehat r=r+\kappa v-3p/2\) of
[the scaled proof](SCALED_CORE.md#2-uniform-control-of-the-scaled-height),
where \(0<\kappa\le1.5\). Put \(u=s-b\).
For \(1\le u\le3/\gamma\) the corrected radial comparison gives
\[
       -6\gamma\le\widehat r\le4.5\gamma+4.5/u .
\]
The lower bound uses the long remaining interval. The upper one
follows by measuring from \(b\), as in
[the slope proof](EFFECTIVE_STRIP.md#1-balanced-slopes-force-two-long-sides).
On \([u/2,3u/2]\), therefore,
\(|\widehat r|\le23/u\) by the same comparison, valid for every
positive distance from \(b\). Over either half the ratios of \(q\)
are at most \((3/2)^2 e^{23/4}<800\) by the corrected primitive.
Since \(p/q\) is nonincreasing, integrating over the preceding
half for \(p>0\), or the following half for \(p<0\), gives
\(|p|\le16/u\). The energy inequality of the scaled proof gives
\[
 3v^2/8\le |\widehat r||p|+3p^2+2\gamma^2 h,
 \qquad |v|\le60/u,\qquad |r|\le140/u .
\]
For \(u\ge3/\gamma\) up to the cut, that proof already gives
\(|v|<2\gamma,\ |r|<10\gamma\).

Now \(E=10A^2+GB^2\) satisfies
\(E_s=20rA^2+(v-3r)GB^2\). Thus the loss in \(\log E\)
from \(b\) is at most
\[
 17+480\log(3/\gamma)+32(2\cdot10^{13}+2000\log M)
 <10^{15}+65000\log M .
\]
The first unit uses \(|v|<8, |r|\le3\).
Since \(G>1/6\) here, (4) and
\(\xi=S^{-1}(C,B)/\chi,\ \|S\|\le5\) give the first
inequality in (2).

## 4. The derivative at finite length

At fixed \(K,s_c\) variations in the two independent incoming
axis data give a plane. Indeed a zero variation of the cut state
would vanish backwards at every positive time by the shell
inverse and ordinary uniqueness. This forces zero variation of
the values of \(G,P_{\rm warp}\) at the regular axis. These are
local coordinates at fixed \(K\) by the regular jet formulas.

By [terminal elimination](EFFECTIVE_ENDS.md#5-solving-the-terminal-equations)
the single residual on this surface is \(\Phi+\Delta\), where
\(\Delta=P_s-P_{\rm matched}\) after imposing the length and
terminal angle. In polar coordinates \(\xi=z e_\theta,\ z>0\),
\[
     |\Delta|<10^{-28}e^{-T},\qquad
     |\partial_j\Delta|<M^{10} e^{-T}\quad (j=Y,z,\theta).
\]
For clarity the fixed length estimates in that proof for the
\(z\) derivative hold also for \(Y\) by Cauchy on the same
complex input disks, and for \(\theta\) by differentiating
\(z e_\theta\). The divided endpoint vector is the normalized
propagator applied to \(e_\theta\), including its derivative.
Thus the bounds \(M^2 e^{-T/2}\) in (9) there apply to all
three inputs. In (10) this gives the same \(M^{84}e^{-T/2}\)
bound on the terminal parameter derivatives. The angle equation
has length derivative \(>1\) and input derivatives below \(M^4\)
by division by the divided vector of length at least
\(e^{-T/2}/40\). The chain rule with (12) there gives the stated
looser bounds. The full argument with all three input derivatives
is also illustrated by [the scaled matching calculation](LONG_CAP.md#5-matching-without-a-loss-in-the-frequency).

A nonzero derivative of the residual restricted to the plane
would make \(K\) regular by implicit functions. Consequently on
that plane \(d\Phi=-d\Delta\). Polar differentiation costs at
most \(1/z\) for the angle, and \(z<10^{-25}\). Thus
\[
 |\Phi|+\|d\Phi|_{\mathcal A}\|
 \le 5M^{10}e^{-T}/z<e^{-N/4}
\]
by (1), the first bound of (2) and \(T>N/3\). This proves (2).
The [scalar checks](cut_transversality.py) audit selected identities
and margins. See [the replay](cut_transversality_replay.txt).
This analytic reduction is outside Lean.
