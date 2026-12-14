# Excluding projected stationary points through \(d=441/4096\)

**Computer-assisted theorem.** In the notation of the
[projected discriminant](PROJECTED_STRIP.md), set
\[
 d_c=(21/64)^2,\qquad K_c=K(d_c)=0.04387351059185859\ldots,\qquad
 K(d)=8m^3(1-m)^2(1-2m),\quad m=(1+d^2)/3 .
\]
Throughout \(K_c\le K<32/729\), both projected counts
\(B^J_+(K),B^J_-(K)\) vanish. Every nonzero signed level \(c\)
has exactly one nonconstant regular stable shot, a simple zero.
This enlarges the width of the
[previous interval](ALL_CONE.md#7-a-larger-strip-with-no-projected-critical-points)
by a factor of \(2.23088\ldots\). The enlarged interval covers about
\(0.05066\%\) of the total angular range. This result alone gives no
exclusion below \(K_c\).

It suffices to treat the closed band
\[
    (19/64)^2\le d\le(21/64)^2,\qquad .0077\le z=d^2\le .0116 .
\]
We use \(\lambda=1\), the [inner solver](ADS_INNER.md) and the notation
of [the incoming cone proof](ALL_CONE.md). In particular
\(u=zU,\ e=zE,\ M=-U,\ N=-X=M-.75 z E^2,\ B=Z+d R E/2,\ Y=p+1.5d EB\).
The key changes are an earlier tangent test, a sharper bound for
\(Y\) before time one, and separate bounds during and after the
regular germ.

## 1. Earlier tangent test

Equations (2) and (3) of [the cone proof](ALL_CONE.md) remain valid
under the following guards and with these constants, where \(K\)
in this display only is a cone width.
\[
 d\le .11,\quad M\le3,\quad p\le3,\quad |E|\le2,\quad R\le1.2,
 \qquad (K,C,a,b,g)=(2.10,5.90,13.50,5.90,2.50).
\]
The function `cone()` in [the replay](next_strip.py) uses 8, 24, 128 bins
in \(d,M,E\). Its state check evaluates the same \(F,A\) with the
scaling \(s=2,\ \mu=M/4,\ x=E/2\) in the Data constructor to bound
intermediate products. This verifies the estimates of
[§1](ALL_CONE.md#1-stable-states) with \(|b_1|<.12\), so
\(b_0+b_1 E>0\). As there \(R\le1.2\) persists, giving
\(p\le 3+1.2\cdot3=6.6\) until a first angular exit.
That exit is impossible since at \(|E|=2\)
\[
 D\ge-6+2.3\cdot3.08\cdot4>2\cdot1.2\cdot6.6.
\]
For the normalized angular radius \(t\) of that section, use
\(R\theta\ge-.14|R|\) and \(0<L\le1\). Even allowing the
term in \(R L\) to have either sign gives
\[
 t^2\le\frac{2+2.4(1+.0121\cdot2.5)}
                {2.3-2.4(.14+.75\cdot.0121/3.08)}<1.7^2.
\]
The remaining barrier signs and all the cone faces are checked
as in §§1–3. For later use,
\[
 L\ge1-.168M,\qquad
 (1-L)/M=h(1.5-1/(1+f))/f
\]
since \(h\le.135,\ f\ge.77\) and the factor multiplying \(h\)
decreases in \(f\) on this interval.

## 2. From the stable end to the axis

Use [§§4–6](ALL_CONE.md#4-an-unconditional-reverse-bound-on-the-upper-angular-band)
on \(5/64\le d\le.11\) with
\[
 A_0=1.055,\qquad B_0=.135,\qquad r_{\rm cut}=1.8.
\]
In particular (6) applies. For late times use the original
\(d_*=.11,\ g=1.90\) row, so \(Y\le1.023M-.75z L E^2\).
With \(E^2\le .67 M,\ L>.9\) eventually, this gives
\(Y<1.025N\), sufficient since \(\sqrt{1.055}>1.026\).
For \(R\le2\) this starts the comparison
\[
               0<N<A_0/B_0,\qquad Y<N\sqrt{A_0-B_0 N}.             \tag{1}
\]
Up to contact \(Y<4,\ |E|<1.66,\ p<5\) as in §4 and
\(M<7.816+.75(.0121)(1.66)^2<7.85\).
The derivative at contact passes in 939 cells. Use the reverse
steps of §5 with size \((.5-d/1.8)/512\) and guess \(T=Y_j+.10\).
The resulting bounds up to \(r=1.8\) are
\[
              M<8.50,\quad Y<5.57,\quad p<9,\quad |e|<1.50d^{3/2}.
\]
Thus \(.98<e^\chi<1.05\) and by the unsheared energy
\(z|Z|\le z\sqrt{(32.4/d+3.23)/3}<.124\). At this crossing
\(Q_x/(2\sqrt Q)>.98(1.8-.33\cdot .124)>1.66\), so \(x<1/4\).
Use the same physical jet bounds at \(x=1/4\) and the axis
transfer of §6 restricted to the new band. Take \(u_s<9.5 d^3\)
and replace \(19.25\) in the energy test by \(11.8\), since
\(2(1.05)(5.57)<11.8\). The axis cover gives
\[
               -10<\mu=-M_i\le0,\qquad |\nu|=|e_i|/d^{3/2}<1.875.
\]

## 3. Two potential bounds

The rational moment checks use the formulas of
[the previous calculation](EXTENDED_STRIP.md#1-the-additional-band-and-the-radial-bounds)
with 6, 8, 12 bins in \(z,u,e\) respectively. The degree-six
exponential error for arguments of magnitude at most .42 is
at most \(2(.42)^7/7!<10^{-6}\).

During the germ, \(-.117\le u\le0,\ |e|\le .08\) suffice.
Here \(D_{UU}>.65\). Also \(D_{UEE}(0,E)/z<.20\), improving
to \(-.22\) as an upper bound on \(|e|\le.04\).
Integrating the second derivative along \(sE\) with weight
\(1-s\) gives a negative coefficient since
\(-.22(3/8)+.20(1/8)<0\). Thus \(D_U(0,E)\le2\) by
\(D_{UE}(0,0)=0\), and \(D_U(U,E)\le2\) by monotonicity.
The order-16 [germ check](ADS_INNER.md#2-the-regular-axis) verifies
\(|e|<.07999\) throughout to \(t=1.5d\) or subdivides.
It allows exponential argument norm \(1/2\) at weight \(1/32\)
and takes terms through degree 22, with factored remainder
\(12(1/2)^{20}/23!<2^{-70}\). Monotonicity gives \(M\le10\),
hence \(e^\chi<1.05\). The proper distance to the germ cut is
at least \(1.5/1.05>\pi/3\), whereas \(Q\ge x-x^2\) bounds
the distance to \(x=1/4\) by \(\pi/3\).

After the germ we can therefore use §2, which gives
\(|e|<1.50d^{3/2}<.055,\ z E^2<1\). On
\(-.117\le u\le.024,\ |e|\le.055\), the replay verifies

| Expression | Enclosure |
|---|---|
| \(D_{UU}\) | \([.69,.88]\) |
| \(D_{EE}\) | \([17,23.4]\) |
| \(D_{UUU}/z\) | \([.39,.48]\) |
| \(D_{UUE}/z\) | \([.85,1.1]\) |
| \(D_{UEE}/z\) | \([-1.42,-.1]\) |
| \(D_{EEE}/z\) | \([-68,-38]\) |

Also \(1.81<\Omega<1.826,\ .801<\eta=6h<.808\).
The bound \(D_U\le2\) continues on the trajectory, giving
\(-1<R\le\coth t\). As in [the inner estimates](ADS_INNER.md#3-uniform-bounds-on-stable-trajectories)
we have \(D\ge-2M+8.50E^2\), since the cost
\(.55|e|M^2\) is absorbed by \(.345M^2\).

## 4. Slow equation and variational bounds

Use [the differential enclosures (5)–(7)](ADS_INNER.md#4-differential-enclosures)
with the following changes.

* In (5) use \(7.5\), since
  \(8.50-.20-9(.75)(.0116)>7.5\). Here \(-10\le X\le2\)
  and \(|D_0'|\le9\) on the relevant interval by the table.
* Write \(B_*\) for half the difference in parentheses defining
  \(H_0\). Taylor's formula gives
  \(|B_*|\le(.55zM+.52|e|)|E|\le.10|E|\).
  The \(U,E\) derivative bounds are \(.04,.13\) respectively,
  from \((1.1|e|+.48(.75)e^2)/2\) and
  \(.55zM+.71|e|+.375(.88)|e|\).
  Thus
  \[
   |H_0|\le.14 M^2|E|+3|E|^3,\quad
   |(H_0)_U|\le.275 M |E|+.22E^2,\quad
   |(H_0)_E|\le.14M^2+10.8E^2.
  \]
  Indeed \(68/24+.75(.10)<3\) and
  \(68/8+.75(.13+2(.10))<10.8\). In the \(U\) derivative
  subtract \(-.76z\) from \(D_{UEE}\) in the integral
  remainder, giving \(.66/8+.75(.04)<.22\).
  The stepper relaxes \(.14,.275,3\) to \(.15,.30,3.6\).
* The cubic and derivative remainder coefficients in the expansion
  of \(D_0/2\) are \(.48/12=.04,\ .48/4=.12\).
  Use \(.80\) in the bound on \(E_S\), since
  \(.355+.375(.808)+1.8(.0116)<.80\).
  For \(E_{\delta S}\) use
  \(|D_{UU}-\eta|\le z(.48M+1.1|E|)\) and
  \(|D_{UE}|\le z(1.1M+1.42|E|)\).
  The angular norm estimate takes \(1.8,79\) in place of
  \(1.4,68\), \(1.80\) as lower bound on \(\Omega\),
  and \(|D_U|\le2.05+M\) since
  \(D_U\ge2-.88M-1.1M|e|-.71zE^2\).

## 5. Intersecting with radial bounds

At \(t\ge.56\), \(R\le\coth(.56)<2\), so intersect with (1).
On an interval \([l,r]\subset[0,7.816]\) for \(N\), bound \(Y\)
above by \(v\sqrt{1.0551-.13499v}\), with \(v\) equal to \(5.21\)
clamped to the interval. To see that this suffices, the exact
maximizer in (1) is \(2(1.055)/(3\cdot .135)\) clamped to
the same interval. If the two clamped points differ they are
both above \(5.209\) and within \(.000124\) of the unconstrained
maximizer. For the square \(1.055N^2-.135N^3\), Taylor's theorem
there bounds the loss by \(3(.000124)^2\), far smaller than
the gain of at least \(.0001\cdot 5^2\). The relaxed radicand
exceeds \(10^{-5}\) throughout.

At \(t\ge1\), \(R\le1.32\). The
[half-unit argument](ADS_INNER.md#a-radial-bound-for-the-full-inner-box)
gives \(p\le4M\), hence \(E^2\le1.48M\le1.50N,\ M\le1.014N\).
Use
\[
       N\sqrt{.880-2N/15}\ \le Y\le\ N\sqrt{1.120-2N/15}
\]
for \(N\le6\). These bounds hold strictly at late times from
the original \(.11\) row, since \(1.90z<.023\) and \(L\to1\).
Once \(N\le6\), monotonicity of \(M\) keeps \(N<6.1\).
At either contact the barrier derivative in \(N\) has magnitude
below \(1.32\), and the corrected energy gives
\(8.50 E^2\le2(1.32)\sqrt{1.120}N+2M\), so
\(E^2\le.58 N,\ |E|<1.89\). Therefore §4 gives
\[
 \begin{aligned}
 (|Y'+N-N^2/5|+1.32|N'+Y|)/N
 &\le .002(6.1)+.0116\big(.04(6.1)^2
      +.14(1.03)(6.1)(1.89)\\
 &\quad +3(.58)(1.89)+.75(1.32)(2.64)(.58)\big)<.105.
 \end{aligned}
\]
Both contact signs follow as \(.105<.120\). For the
[successive-cut comparison](STABLE_CORRIDOR.md#2-a-scalar-comparison-on-the-inner-box),
use \(.018\) for the error in \(N'/N\), since
\(.75(.0116)(1.32)(1.50)<.018\), and
\(1.085>\sqrt{1.120}+.018\) for the upper rate.

## 6. Replay and scope

Use the [projected direction](PROJECTED_STRIP.md#1-direction-tested)
\(\delta\mu=\mu,\ |\delta\nu-\nu|\le.1\sqrt d\,z\mu^2\).
The [uniform curvature estimate](MIDDLE_FLOW.md) gives even \(1/16\)
in place of \(.1\). As in the previous strip the constant cap
is omitted and \(\mu\ge-.00077\) uses the
[upper theorem](UPPER_DISCRIMINANT.md).
For other boxes apply §1, enclosing \(L\) by
\([1-.168M_{\max}-.00001,1.00001]\). For the angular test use
\((A_*+.5d f|\delta R|)/\sqrt t\) as in
[the previous strip](ALL_CONE.md#differential-enclosures-and-tangent-test).

Run the following with assertions enabled, SymPy and Clang C++20.

~~~sh
python3 -B next_strip.py
~~~

The driver generates temporary programs from the earlier checkers
under the same [arithmetic assumptions](ADS_INNER.md#6-arithmetic-and-replay).
The forward cover starts with two dyadic bins in \(\sqrt d\) on
\([19/64,21/64]\), each with \(\mu\in[-10,0]\) and both half-ranges
of \(\nu\in[-1.875,1.875]\). The replay passed with the following counts.

| Test | Count |
|---|---:|
| Cone cells | 51,412 |
| Axis cells | 774,123 |
| Direct inclusions | 70,134 |
| Scalar trials | 689,054 |
| Tangent tests | 144,485 |
| Inner exclusions | 14,869 |
| Inner trial steps | 62,008,331 |

Every box passes the tangent test or is excluded. This proves
the projected claim by [the same properness argument](PROJECTED_STRIP.md).
The [compact-band argument](EXTENDED_STRIP.md#5-replay-and-conclusion)
also extends the previous strip's disk and fiber conclusions to
this enlarged strip for all sufficiently high orders. It gives no
effective order cutoff. This proof and the replay are outside Lean.
