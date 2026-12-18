# An all-order upper strip and an effective finite return estimate

Use \(K=k(m)=8m^3(1-m)^2(1-2m)\), \(1/3<m<1/2\),
\(\gamma=\sqrt{3m-1}\), \(K_*=32/729\), in the ordered
negative cosmological constant problem. Put
\[
 N=10^{16},\qquad M=8\cdot10^{10},\qquad
 K_{\rm long}=k((1+e^{-2N})/3).
\]

**Upper strip.** On \(K_{\rm long}\le K<K_*\) the
[completed fiber diagram](../../../BOUNDED_CAP.md) holds at
**every order**. The completed fiber is one circle below its
maximum, a point at the maximum and empty above. On the part
of this strip below \(K_n\) there are two affine marks with
one open arc of each sign. There is no detached point anywhere
in this strip. In particular \(j=10^{5\cdot10^{15}}\)
can replace \(10^{5\cdot10^{29}}\) in the resonance cutoff and
disk statements of §§6–7 there. The strip still has extremely
small width, of order \(\exp(-4\cdot10^{16})\).

**Larger strip with an order cutoff.** On the larger strip
\[
          \gamma\le e^{-10^{12}}
\]
the same completed diagram and the disk statement hold for every
\(n\ge j=10^{5\cdot10^{15}}\). In the part of the larger strip
below \(K_{\rm long}\) one can use the level-dependent bound
\(n\ge\lceil M/\gamma\rceil\) for the two-mark circle and
attachment. These bounds are numerical, far beyond direct enumeration.

**Finite derivative.** In the same strip with \(n\gamma\le M\),
on either presentation of any non-affine profile, in the left
log jets of [the adaptive criterion](adaptive_limits.md),
\[
 \begin{split}
 \|v\|_\infty\le\gamma^{-1},\quad d\log K(v)=1
     &\quad\Longrightarrow\quad d\tau_R(v)\ne0,\\
 \mathcal D&\ne0,\qquad
 \left|\frac{\dot I_J}{\dot I_L}-\frac12\right|\le\gamma .
 \end{split}                                                     \tag{1}
\]
Below \(K_n\) the selected sign \(W_R\mathcal D<0\) follows.
No slope restriction is needed for (1). This makes the bounded
scaled length part of the [two-Wronskian argument](adaptive_limits.md#2-bounded-scaled-lengths)
effective. For \(n\gamma>M\) we use the full fiber result
directly and make no quantitative return-sign claim.

In particular an order threshold for the [maximum obstruction](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity)
for orders \(n\ge j\) only needs the range \(\gamma>e^{-10^{12}}\). This includes levels
arbitrarily close to zero. The limiting derivative theorem by
itself supplies no numerical threshold there. The arguments
below are written estimates outside Lean. The
[checker](effective_top.py) verifies algebra and numerical margins.

## 1. Lowering the scaled length in the long case

Here \(\gamma\le e^{-10^{12}}\) and \(n\gamma\ge M\).
Use the [long cap proof](../../../LONG_CAP.md) with
\[
 B=200,\qquad I=8\cdot10^7,\qquad H=1\,250\,000,\qquad
 b_*=e^{-b},\quad b=8\cdot10^6 .
\]
We detail the changed estimates to keep track of the dependencies
of the old threshold. Denote total \(\gamma s\)-length by \(T\).
By [axis transfer](../../../AXIS_TRANSFER.md),
\(\left|T-\pi n\gamma/\omega\right|<100\gamma\),
where \(\omega^2=10/3-35\gamma^2/12\). Thus \(T>1.36\cdot10^{11}\).

* The comparison of [§3 of axis transfer](../../../AXIS_TRANSFER.md#3-quantitative-lower-bound-on-the-radial-function-near-both-ends)
  from \(T/2\) can run for \(64\cdot10^9\) time units on the
  side with nonnegative initial corrected height velocity.
  It gives
  \[
   \min u\le4/\cosh(.4\cdot64\cdot10^9)+3\cdot10^{26}\sqrt\gamma
          <e^{-25\cdot10^9}.
  \]
  Hence the [squared axis equation](../../../EFFECTIVE_AXIS.md)
  locates each axis within \(e^{-12\cdot10^9}\) of the oval
  in maximum norm. Indeed truncate the height to \(7.5\),
  use the bound \(10^{60}\gamma^{1/4}\) on the excess and the
  bounded derivative of \(u^2(1-2u/15)\) there, then take a
  fourth root with the same sign for the oscillating datum.
* [The fixed-time estimates](../../../LONG_CAP.md#2-an-effective-axis-map-with-derivatives)
  at the **oval** have errors below \(e^{-2\cdot10^{11}}\).
  Indeed for \(200\le L\le I\) the bound after division and two
  Cauchy derivatives is \(e^{280I+30}\gamma^{1/4}\), which
  still gives the full \(e^{-1000L}\) claimed in (6) there.
  The bound \(\gamma\le10^{-320}\) required for the axis
  and length estimates also holds. The actual axis data are inside the
  \(e^{-60L}\) neighborhoods used at every cut \(L\le I\).
  The extra error for values and first derivatives is bounded by
  \(10 e^{120I-12\cdot10^9}<e^{-2\cdot10^9}\).
  This replaces \(e^{-10^{11}}\) in §3 of the long proof.
  It is smaller than all the required errors there, in particular
  \(e^{-.8I}\) with ample room for the pulse comparison.
* For incoming ends \(I-b=.9I\), so the estimates on
  \(y(I),y'(I)\), the divided mode and its derivatives in
  §§3 and 6 of the long proof apply with the new \(I\).
  The condition \(I-1.5b-40>.8I\) preserves the lower bound
  on the speed derivative. For terminal ends the distance to
  the double end is at most \(10e^{-b/2}\). The pulse error
  \(e^{2t+50-b}\) is less than \(e^{-t-10}\) through \(B+2H\).
  In the terminal coordinates of §4, the actual deviations
  in \(R,P,z_e\) are below \(e^{-3000000}\), by the derivative
  bound \(e^{80000}\). This still lies inside the terminal
  graph and its scalar contraction domain.
* The long transfer with one incoming end has length
  \(T-I-B>10^{11}>300I+300000+20\), sufficient in §6.
  In the two-terminal case both transfers have length greater
  than \(H\). The losses paid by \(e^{-H/2}\) in §§5 and 7
  are bounded in the exponent by
  \[
    \max(500000+101000,\ 210000+333,\ 300000+150+30+10)
    <625000=H/2 .
  \]
  The middle state bounds use the unchanged \(B\). The interior
  contraction in [the transfer theorem](../../../EFFECTIVE_TRANSFER.md#3-contraction-with-explicit-kernels)
  is uniform in length. Only these terminal and derivative
  estimates need the displayed large lengths. The separate
  \(n\gamma\ge10^{14}\) condition at the beginning of the
  transfer theorem concerns finding a suitable segment. Here
  the segment is supplied by the oval estimates and the
  middle comparison of §3 of the long proof itself.

Finally \(3M^4>5\cdot4^2\) gives \(K<K_n\) by the same deficit
comparison as in §8 of the long proof. Its compactness and
continuation argument now applies unchanged. This gives one regular
completed circle with its two marks at each of these levels.

## 2. The bounded case and its derivative budget

Let \(n\gamma\le M\), still with \(\gamma\le e^{-N}\). Use the
[bounded cap proof](../../../BOUNDED_CAP.md) with
\[
 A=3\cdot10^{11},\quad \epsilon=e^{-1500 A}.
\]
The length estimate and \(\omega>1.82\) give \(T<.47 A\).
Also \(T>2\). Indeed \(u\le7.5+10^{60}\gamma^{1/4}\)
by convexity and the two axis heights, and the corrected radial
equation has coefficient at least \(-2.01\) by the pointwise
calculation in [axis transfer](../../../AXIS_TRANSFER.md#3-quantitative-lower-bound-on-the-radial-function-near-both-ends).
This calculation needs only the axis estimates, as in §1 of
the bounded cap proof. Its corrected length is at least
\(\pi/\sqrt{2.01}>2.1\) by Poincaré and the time derivative of
the change of variables lies between .99 and 1.01.
In particular \(1<L=T/2<.235A\). These bounds include the cap
at \(K\ge K_a\).

Here are the adjustments to §§2–4 of the bounded proof.
The time bound \(A/100\) used there needs attention when shrinking
the exponent. We give the details also for a frozen scale variation
needed in §3 below. At an actual profile freeze the scale
\(\gamma\) and put \(m(a)=(1+a\gamma^2)/3\), varying \(a\)
near 1 while keeping \(t=\gamma s\). Use the variables of
[the long proof](../../../LONG_CAP.md#1-two-fixed-times-and-the-axis-data)
with the moving reference \(m(a)\) and **fixed** denominators.
In particular \(d=(U_0-U_i)/\gamma^2,\ \nu=\log(G_i/m)/\gamma^{3/2}\).
The comparison system becomes
\[
 \begin{gathered}
 D_0''=aD_0-D_0^2/5,\qquad D_0(0)=d,\quad D_0'(0)=-C_0\nu^2,\\
 x=a-.4D_0,\qquad x''=(x^2-a^2)/2,\qquad y''=xy,\qquad
 y(0)=0,\quad y'(0)=1/2.                                      \tag{2}
 \end{gathered}
\]

**Midpoint estimates.** Equations (4)–(5) of the bounded proof
hold at the real base, now also for the fixed-time \(a\)-derivative,
using (2). The leading vector \(c_L\) is constant with respect to
\(d,\nu,a\). The shifted axis variable in that proof is denoted
here by \(\nu-\nu_{\rm aff}(d,a)\).

1. The corrected half-length is below \(.24A\).
   Up to corrected time 1 use the original sine comparison.
   From 1 to the midpoint the distance to either end is at least
   1, so the logarithmic derivative of the corrected radial
   solution has modulus at most \(2\coth(2)<3\). The upper
   bound for the solution and derivative follows either by
   integration or by row norm 4. With the unchanged correction
   factors these give \(q/t\ge e^{-.8A}\) and
   \(|q'|,|q/t|\le e^A\), since \(4\cdot.24<1\).
   A sharper bound for \(|q'|\) is unnecessary.
2. The comparison to (2) at the real base uses the same actual
   bounds on \(P,f,V,R\) and middle errors as §2 of the bounded
   proof. Each row-sum-5 propagator on a half costs less than
   \(e^{2A}\). This is below the \(e^{5A}\) allowance of
   [the fixed-segment calculation](../../../LONG_CAP.md#the-rest-of-the-fixed-segment).
   The resulting slow errors are bounded by \(e^{80A}\gamma^{1/4}\).
   Thus the limiting \(y/t\ge e^{-A}\), \(|y'|\le e^{2A}\),
   and \(|D_0|\le8.1,\ |D_0'|<12\). In particular \(|x|\le 2.3\)
   since \(D_0\ge-.01\). These statements at the base require
   no complex perturbation.
3. Use complex polydisks of radius \(e^{-50A}\) in \(d,\nu,a\).
   The comparison solutions and their velocities change by
   less than \(e^{-35A}\), including \(y/t\). Indeed, the two
   successive difference systems have row norm at most 5
   while the changes in height stay below 1, with extra forcing
   bounded by \(10|a-1|\) in the first and
   \(e^{3A}(|a-1|+|\Delta D_0|)\) in the second.
   The original bootstrap \(|q|\ge te^{-3A}, |q'|\le e^{3A}\)
   therefore still improves strictly. For clarity, the changes
   to the Taylor calculations in the long proof are
   \[
     D_1/\gamma^4=-2au+10(f+.4u)^2+.4u^2+\Delta,\qquad
     q''=(a+f+\rho)q .
   \]
   The same Taylor bounds apply with \(10^5\) replacing \(10^4\)
   in the bound on \(\Delta\) and a factor 10 allowed on \(\rho\).
   These follow by expanding the three exponentials at
   \(m=(1+a\gamma^2)/3,\ |a|\le1.01\).
   The \(H_1\) linear part at \(\gamma=0\) and the quadratic
   part of \(D_1\) there are unchanged. Thus the corrections
   \(P_b=P+1.5\gamma(f+.4u)V,\ q_b=q'+.3\gamma Vq\)
   give the same error estimates with \(au\) and \(a-.4u\)
   as the new slow terms. On the initial segment the variation
   of \(3m-1\) is \(O(\gamma^2)\), and its modulus stays below
   \(1.01\gamma^2\). The \(200\gamma^{3/2}\) radial bound,
   the \(10^8\gamma^3(1+s)\) bound on the oscillator numerator
   and the \(10^{10}\gamma^4\) shell remainder of the
   [inner estimate](../../../LONG_CAP.md#the-inner-segment)
   still hold by the displayed expansions and its imposed bounds.
   In particular the reference oscillator frequency is the fixed
   \(\Omega=\sqrt{10/3}\). Neither its time nor its phase varies
   with \(a\).
4. The remaining outer estimates use \(t\le A\), the same
   \(e^{30A}/t^2\) oscillator bound and \(e^{50A}\gamma/t^2\)
   slow error bounds. The real and complex bootstrap improves
   as in the long proof. The affine shift remains
   \(O(10^6\sqrt\gamma)\) including its first derivatives,
   by the axis Taylor formula and implicit differentiation
   on \(|a-1|\le.01\) before evolving. Division by
   \(\nu-\nu_{\rm aff}(d,a)\) and Cauchy differentiation in the
   three coordinates cost less than \(e^{160A}\) after the
   \(e^{130A}\gamma^{1/4}\) estimate before division.
   In particular \(e^{400 A}\gamma^{1/4}<\epsilon^5\).

**Matching estimates.** At \(a=1\), the homogeneous propagator
for \(w''=xw\) on a half and its inverse cost at most \(e^A\)
by the bound \(2.3\) on \(|x|\). The equations at the moving
midpoint give the same four residual estimates (7) in the
bounded proof, including variations at fixed time of size
\(\max_i(|\delta d_i|,|\delta\nu_i|,|\delta a|)\le1\).
The first two residuals now involve \(x=a-.4D_0\), whose
explicit \(a\)-terms cancel between ends. The divided angle
estimate is unchanged since the leading direction is independent
of \(a\). In particular \(|\delta L|\le\gamma e^{300A}\);
the time contributions to the four residuals are smaller than
\(\epsilon^4\). The variation of \(x\) has the additional
forcing \(-\delta a\) at the real base.

In moving to the far axis in §3 of that proof, each of the four
successive error propagations with row bound at most 7 now
costs less than \(e^{4A}\), since \(7T<4A\). The old initial
mismatch \(e^{30A}\epsilon^3\), even with three successive
forcing costs \(e^{40A}\) and one factor \(A\) per propagation,
therefore gives errors less than \(\epsilon^2\). The \(a\)
forcing cancels on subtraction. The endpoint bounds (9)
there follow unchanged. In the comparisons to a solution
started from rest in §4, propagating an initial error \(\eta\)
now costs at most \(e^{4A}\eta\) for \(x,x'\), and
\(Ae^{4A}e^{8A}e^{4A}\eta<e^{30A}\eta\) for \(y,y'\).
The first derivatives satisfy the same bounds. Subtracting
those variational equations costs less than \(e^{100A}\eta\)
by two more propagations, since the additional sources are
products of a value difference and a first variation.
These are the allowances used there.

**Rank and diagram.** For the fixed-level rank calculation set
\(\delta a=0\). Below \(K_a\) the earlier
[lower length gap](../../../BOUNDED_CAP.md#1-which-times-need-a-rank-argument)
\(T>\pi+10^{-7}\) still holds. In the speed case the lower
Wronskian bound \(e^{-1200A}\) exceeds \(e^{50A}\epsilon\).
In the height case the variation bound \(e^{-530A}\) exceeds
\(\epsilon\). Thus the two exclusions of
[§4 of the bounded proof](../../../BOUNDED_CAP.md#4-excluding-the-kernel)
apply. All tolerances used here hold with \(\epsilon=e^{-1500A}\).
The earlier cap handles \(K\ge K_a\). Combining with §1, the
regular product argument in [§5](../../../BOUNDED_CAP.md#5-the-diagram)
proves the claimed full diagram and attachment. The estimate
\(j>2e^N\) and the same deficit calculation as in
[§6](../../../BOUNDED_CAP.md#6-a-cutoff-in-the-resonance-sequence)
give \(K_j>K_{\rm long}\), so the disk proof there also applies.
For the larger strip, if \(e^{-N}\le\gamma\le e^{-10^{12}}\)
and \(n\ge j\) then \(n\gamma\ge j e^{-N}>2^{50}>M\).
Apply §1 on this additional band and adjoin the regular product
with its two marked sections to the previous disk, as in
[the original disk argument](../../../BOUNDED_CAP.md#7-a-uniform-order-bound-on-a-larger-strip).

## 3. Two effective Wronskians for the finite derivative

Assume \(n\gamma\le M\). We use the matching estimates above
without the lower length gap \(T>\pi+10^{-7}\). Suppose that
a left variation \(v\) in (1) is tangent to a regular return.
By the [regular cap coordinates](adaptive_limits.md#1-what-a-bad-normal-would-require)
it is a linearized match, with free opposite slope and axis
position. Multiply it by \(\partial_a\log K\) at the base, so
that \(\delta a=1\) before normalization. Writing \(h=\gamma^2\)
gives the exact identities
\[
 \frac{\partial_a\log K}{h^2}
   =\frac{-3a(5-4ah)}{(1+ah)(2-ah)(1-2ah)},\qquad
 \frac{\partial_a U_0}{h}=\frac{3}{1+ah}-\frac{1}{2-ah}.
\]
Hence \(|\delta d_l-5/2|<40\gamma\) and
\(|\delta\nu_l|<2\sqrt\gamma\) before normalization.
Indeed \(|\delta U_l|\le24\gamma^3\) and
\(|\delta\log G_l|\le8\gamma^3\) by the assumed norm bound.

Divide by the maximum of all four axis variations in modulus
and 1, writing \(\lambda=\delta a>0\) after this division.
Then
\[
 |\delta d_l|\le3\lambda,\quad |\delta\nu_l|\le2\sqrt\gamma\lambda,
 \qquad \lambda>e^{-120A}.                                      \tag{3}
\]
For the last bound suppose the reverse inequality holds. The
left variations of \(x,x',y,y'\) on the first half are then
below \(e^{-110A}\) by the homogeneous propagator bound \(e^A\)
and the forcing terms \(-\lambda,\ y\delta x\). The first two
matching residuals at fixed time carry this estimate to the right
cut within \(\epsilon^3\). Propagating \(\delta x_r\) backwards
gives \(|\delta d_r|,|\nu_r\delta\nu_r|<e^{-100A}\).
The right radial variation from zero initial data is therefore
below \(e^{-90A}\). The fourth matching residual, for
\(\nu_l/\sqrt{y_l}-\sigma\nu_r/\sqrt{y_r}\), now gives
\(|\delta\nu_r|<e^{-75A}\) since
\(e^{-A}\le y_i(L)\le e^{2A}\).
This contradicts the normalization.

Continue the left comparison and its variation to the far
axis in (2). Write \(Z=\delta x,\ Y=\delta y\).
Then
\[
 Z''=xZ-\lambda,\qquad Y''=xY+yZ .
\]
The initial \(Y,Y'\) vanish. The initial \(Z,Z'\) have modulus
below \(200\sqrt\gamma\), by \(x(0)=a-.4d_l\) and
\(x'(0)=.4C_0\nu_l^2\). Let \(J''=xJ+1\) with both initial
data zero. Since \(|x|\le6,\ 7T<4A\),
\[
 |Z+\lambda J|<e^{-1000A},\qquad |J|<e^{5A}.
\]
While \(y>0\), the first Wronskian
\((yJ'-y'J)'=y\) gives \(J>0\), by increasing \(J/y\)
from zero. In fact \(J(t)\ge t^2/4\) for \(0\le t\le1/4\).
Twice integrating gives \(\sup|J|\le(1/32)/(1-6/32)<1/12\)
on that segment, hence \(J''\ge1/2\).

Use (9) of [the midpoint comparison](../../../BOUNDED_CAP.md#moving-the-comparison-to-the-far-axis).
In particular \(y>e^{-10A}\min(t,T-t)\) through
\(T-e^{-100A}\), and \(|y|,|y'|\le e^{8A}\) throughout.
Integrating on \([1/8,1/4]\) and bounding a possible negative
contribution on the last \(e^{-100A}\) units by \(e^{-79A}\)
gives \(\int_0^T y^2J>e^{-24A}\). Thus the second Wronskian
satisfies
\[
 (yY'-y'Y)(T)=\int_0^T y^2 Z
       <-\lambda e^{-24A}+e^{-500A}<-e^{-145A}.
\]
But at the far axis \(|Y(T)|,|y(T)|<\epsilon\) by the same
matching comparison, and \(|Y'|\le e^{40A}\) by direct
propagation. This contradiction proves the first part of (1).

For the other conclusions let \(N_p=\dot I_L-\dot I_J\),
\(N_D=\dot I_J\) be the two entries of the
[return covector](variation.md#all-three-derivatives-from-one-opposite-end-field),
up to the same nonzero factor. Apply (1) to
\((0,1/2+t,1/2-t)\) for \(|t|\le1/(2\gamma)\).
Their evaluations must have the same strict sign, giving
\[
 |N_p-N_D|<\gamma|N_p+N_D|.
\]
In particular the entries have the same sign, so the
positive weighted sum \(\mathcal D=D N_p+2(1-g)pN_D\)
cannot vanish. This also proves the ratio estimate.
When \(K<K_n\), each non-affine arc reaches its two affine marks
at the same \(K\) by the diagram just proved. The
[local sign theorem](jacobi_sign.md) fixes the sign along the
whole arc. This establishes (1) and its stated sign consequence.

## Replay

Run from the project directory with SymPy and assertions enabled.

~~~sh
python3 -B research/detached/general/effective_top.py
~~~

The checker reuses the unchanged identities and verifies the new
length and exponent margins, the angular derivatives and the
Wronskian identities. It does not mechanize the differential
estimates, the compactness arguments or the analytic continuation.
