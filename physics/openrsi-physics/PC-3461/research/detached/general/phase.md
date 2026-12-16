# An order-independent phase bound and a uniform transfer estimate

Take any regular profile, including an affine resonance with the divided
mode. Use the [effective passage notation](../../../EFFECTIVE_BAND.md)
and proper distance \(ds=dx/\sqrt Q\). Write
\[
 K=8m^3(1-m)^2(1-2m),\quad 1/3<m<1/2,\quad
 \gamma^2=3m-1,\quad \omega=\sqrt{25-35m}/2.
\]
Use the upper root even when the profile itself is homogeneous at the
lower root. The interval \(I\) consists of points at least 5 from both
axes with \(U=\log(G^2P)\ge-100\). Set \(S=|I|\), possibly zero.

**Theorem.** At every order \(n\) and angular constant \(0<K<32/729\),
\[
 |n\pi-\omega S|<9\cdot10^6.
\]
Thus the phase error stays bounded as the profile grows, uniformly
even when \(K\) tends to either endpoint. The constant is conservative.
The [earlier bound](../../../EFFECTIVE_BAND.md#3-explicit-order-and-length-estimates)
\(7000+80000\sqrt S\) can still be better on shorter intervals.
The same estimate, with the interior zero count of the subinterval,
applies to every subinterval of \(I\), with its own length in place of
\(S\). Section 6 extends the estimate to the total length and gives a
uniform bound for the log slope ratio with leading coefficient
\(\pi\gamma/\omega\) per node.

The more local assertion in §4 controls the entire oscillation-mode
transfer across a long interval by a single model, with error tending
to zero as the ends are trimmed. The estimates in §5 lower the order
conditions in the [unscaled](../../../EFFECTIVE_CORE.md) and
[scaled](../../../SCALED_CORE.md) interior theorems. They control the
profile and its divided mode. They do **not** yet control the derivatives
of the two end maps with respect to shooting data, or give an effective
order for connectivity.

## 1. A virial identity for the volume deficit

Keep \(X=\log(G/m)\), \(h=\log(2m^3(1-m))-U\ge0\),
\(r=Q_x/\sqrt Q\), \(v=X'\), \(p=-h'\), with primes denoting
\(s\) derivatives. Write \(L=P/G,\ J=K/(GP^2)\) and
\[
 D=6G+L+J-4,\quad Z=p^2-3pv+3v^2,\quad
 r'=6G-2-r^2/2,\quad v'=2G+L-2-rv/2,\quad
 p'=rp/2-Z,\quad rp=Z+D .
\]
The [passage estimates](../../../EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros)
give \(|r|\le3,\ |p|<14,\ L+J\le13,\ \int_I Z\le328\).
The function \(p/\sqrt Q\) is nonincreasing, so \(h\) decreases
then increases, with either part possibly empty.

Let \(t=-3X-h\), and form \(A,B\) by summing the remainders
\(e^y-1-y,\ e^y(y-1)+1\), respectively, with arguments
\((X,t,3X+2h)\) and weights \((6m,2(1-m),2(1-2m))\).
Then
\[
 A=D+2\gamma^2h,\qquad B=-D+(6G-3L+3J)X-(L-2J)h .
\]
Both are at least \(3(G-m)^2\) by the second derivative of \(x\log x\)
on \(0<x<1\), applied to the first term. The remainders are at least
\(y^2/(2+2|y|)\) and \(y^2/(2+2|y|+y^2)\), respectively, by integration
or the exponential series.

Set \(C=3X^2+3Xh+h^2=(t^2-th+h^2)/3\). Differentiating and eliminating
\(rp\) gives the identities
\[
 \Phi=-C'-4p-rh,\qquad
 \boxed{\Phi'=B+Z+hr^2/2+rC'/2},\qquad
 4CZ-(C')^2=3(Xp+hv)^2 .
\]
In particular \(|rC'/2|\le |r|\sqrt{CZ}\). These identities replace
the separate integral estimate for the square of the first flux.

On \(h\ge1\) we have \(h\le100,\ -h-3.3\le t\le2.6\), hence
\(C/h\le h+3.3+3.63/h\le104\) by convexity, first in \(t\), then in
\(h\). Here \(Z\le46,\ |\Phi|\le1740\), and the cross term costs at
most \(hr^2/2+52Z\). There are at most two such intervals. Integrating
gives \(\int B\le4\cdot1740+51\cdot328<24000\). Since \(X\le-.225\)
or \(t\le-.325\), the remainder bound gives \(B\ge1/27\). Consequently
these pieces have total length below 648000 and
\(\int|G-m|\le3\int B<72000\).

On \(h\le1\), \(|X|\le1.2,\ |t|\le4.3\), so
\(B\ge X^2/3+t^2/30\) and \(h^2\le57 B\). For \(X\le0\),
\(C\le3X^2+h^2\). For \(X\ge0\), \(B\ge X^2\) and
\(C\le6X^2+2h^2\). Thus \(C\le9B+2h\). Split the bound on the
cross term as \(3|r|\sqrt{BZ}+|r|\sqrt{2hZ}\) and apply the
elementary product inequality. On any such subinterval we obtain
\[
              \tfrac12\int B\le 2\sup|\Phi|+40.5\int Z .       \tag{1}
\]

## 2. Dyadic reduction

**First seven steps.** Suppose \(h\le H\le1\) throughout an interval.
Remove \(1/2\) at either end. Then \(|p|\le5H\) by monotonicity of
\(p/\sqrt Q\) and the bound \(e^{3/4}\) on the ratio of \(\sqrt Q\)
over this distance. If \(p>0\), integrate on the preceding half unit,
and if \(p<0\), integrate on the following half unit.
Thus \(A+Z=rp+2\gamma^2 h\le16H,\ X^2\le2.2 A\), so
\(C\le6X^2+2h^2\le214H,\ |\Phi|\le142H\).
As \(\int|p|\le2H\), integrating \(p'\) gives \(\int Z\le13H\).
By (1), \(\int B\le1634H\). The length where \(h\ge H/2\)
is at most \(4\cdot57\cdot1634/H\). By the interval property, removing
\(380000/H\) at either end from the original interval suffices for
\(h\le H/2\), including the first trim. Cauchy–Schwarz bounds the
integral of \(|G-m|\) on both removed pieces together by
\[
             1+\sqrt{760000\cdot1634/3}<20401.
\]
Use \(H=1,1/2,\ldots,1/64\). If a trim exhausts an interval, apply
the estimates to what was actually removed and stop.

**All further steps.** Suppose \(0<H\le1/128,\ h\le H\). Put
\(\lambda=\sqrt{\gamma^2+H}<1\). After removing \(3/\lambda\)
from each end,
\[
 |p|\le20\lambda H,\quad |r|\le10\lambda,\quad
 A+Z\le202\lambda^2H,\quad |G-m|\le9\lambda\sqrt H.             \tag{2}
\]
Here are details of the scale choice. After the first half unit
\(A\le16H\) implies \(|X|<.5\) by the first term in \(A\).
Use the [corrected radial flux](../../../SCALED_CORE.md#1-a-radial-comparison-independent-of-the-order)
\[
 \kappa=\frac{6m}{6-8m},\quad B_0=\kappa X+1.5h,\quad
 \rho=r+\kappa v-1.5p,\quad z=e^{-B_0/2}\rho,\quad d\tau=e^{B_0/2}\,ds .
\]
We have \(2/3<e^{B_0/2}<3/2\) and
\(z_\tau\le2\gamma^2e^{-B_0}-z^2/2\le(9\lambda^2-z^2)/2\).
Comparing with the singular hyperbolic cotangent in each orientation
after \(2/\lambda\) gives \(|z|\le3\lambda\coth2<4\lambda\),
hence \(|\rho|<6\lambda\). Over another \(1/(4\lambda)\)
the ratio of \(\sqrt Q\) is below \((3/2)^2e^{3/4}<5\), since
\((\log(\sqrt Q e^{B_0/2}))'=\rho/2\). This gives the bound on \(p\).
Substitute \(r=\rho-\kappa v+1.5p\) in the energy. Completing the square,
\[
 A+3v^2/8\le6\lambda|p|+3p^2+2\lambda^2h
           \le142\lambda^2H .
\]
Thus \(|v|<2\lambda\), giving (2) directly.

On this trimmed interval \(|t|,|3X+2h|\le1.52\).
Hence \(A\ge X^2/2,\ B\ge X^2/2+t^2/8,\ h^2\le26 B\).
Also \(A\le5B\) by the two integral remainders, whose positive
exponential factors have ratio at most \(e^{1.52}<5\).
We have \(C\le6X^2+2h^2\le2426\lambda^2 H\), so
\(|\Phi|\le1500\lambda H\). Integrating \(p'\) and using the energy,
\(\int Z\le50\lambda H,\ \int|D|\le70\lambda H\). Thus (1) gives
\[
       \int B\le10100\lambda H,\qquad
       2\gamma^2\int h\le\int (A+|D|)\le51000\lambda H .
\]
On \(h\ge H/2\) bound \(\gamma^2\) times the length using \(\int h\),
and \(H\) times the length using \(\int h^2\). Adding gives
\[
 \lambda^2\,|\{h\ge H/2\}|
      \le (51000+4\cdot26\cdot10100)\lambda<1110000\lambda .
\]
So **removing \(1200000/\lambda\) at either end halves the height**.
The same step works with \(\lambda=\gamma\) when \(H\le\gamma^2\)
by using just the first length estimate and \(H^2\le\lambda^2H\).

## 3. The phase estimate

On the pieces removed in such a step, excluding its initial
\(3/\lambda\) trims, Cauchy–Schwarz gives
\[
 \int |G-m|\le \sqrt{2400000\cdot10100H/3}<90000\sqrt H .
\]
The two initial trims for any subsequent step contribute at most
\(108\sqrt H\) by (2) at the preceding height \(2H\), since the
two scales differ by at most a factor \(\sqrt2\). The initial trims
at \(H=1/128\) cost at most \(6\sqrt{128}\). Summing this geometric
series and the earlier pieces gives
\[
 \int_I|G-m|\le72000+7\cdot20401+6\sqrt{128}
             +91000\cdot3.5/\sqrt{128}<250000 .
\]
The trims eventually exhaust any finite interval.

Set \(w=r^2-4\gamma^2\). Multiply \(r'=6(G-m)-w/2\) by
\(\operatorname{sgn}w\) and integrate. A primitive of
\(\operatorname{sgn}(r^2-4\gamma^2)\) in \(r\) is 1-Lipschitz, so
\(\int_I|w|\le12\int_I|G-m|+12\). For the Liouville mode
\(Y=Q^{7/4}W\), or its divided version, \(Y''+VY=0\) with
\[
 V-\omega^2=\tfrac{35}2(G-m)-\tfrac{35}{16}w .
\]
The lifted angle of \((Y',\omega Y)\) therefore has derivative
within \(|V-\omega^2|/\omega\) of \(\omega\). It crosses multiples
of \(\pi\) positively. Use \(\omega>1.3\), allow two endpoint turns
and at most [2200 omitted zeros](../../../EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros)
to prove the theorem. For any subinterval the same argument omits
only the two endpoint contributions.

## 4. One reference equation on the entire core

On an interval with \(h\le H\le1/128\), take the interior \(J_0\)
after trimming \(3/\lambda\) at both ends. The tail of the series
in §3 gives
\[
 \int_{J_0}|G-m|\le320000\sqrt H.
\]
There is a solution \(r_*'=2\gamma^2-r_*^2/2\) on this whole interval
for which
\[
 \int_{J_0}|r^2-r_*^2|\le(12\cdot320000+1200)\sqrt H,\qquad
 \int_{J_0}|r_*^2-4\gamma^2|\le20\lambda.                     \tag{3}
\]
If \(\gamma^2\le27\lambda\sqrt H\), then \(\lambda<30\sqrt H\)
and the sign integration in §3 with \(|r|\le10\lambda\) proves
(3) with \(r_*=2\gamma\). Otherwise (2) gives \(r'>0\) at any zero.
If \(r\) crosses zero, use the model \(2\gamma\tanh(\gamma(s-s_*))\)
through the crossing. If there is no zero, reverse if necessary so
\(r>0\) and start the model at the actual left value. It stays positive,
and is constant or a translate of \(2\gamma\tanh(\gamma s)\) or
\(2\gamma\coth(\gamma s)\). On each positive part,
\[
 (|r-r_*|)'\le6|G-m|-|r^2-r_*^2|/2 .
\]
The initial difference vanishes, and the negative part uses the
same argument in reversed time. This proves the first inequality
in (3). The second is twice the total variation of \(r_*\).

Use \(V_*=\omega^2-35(r_*^2-4\gamma^2)/16\) for the reference
equation. Then \(\int|V-V_*|\le1.5\cdot10^7\sqrt H\).
Let \(T,T_*\) carry \((Y',\omega Y)\) across any subinterval
of \(J_0\) for these two equations in the same orientation.
In Euclidean operator norm,
\[
 \boxed{\|T_*^{-1}T-\mathrm{Id}\|\le
       \exp(1.2\cdot10^7 e^{34}\sqrt H)-1 .}                  \tag{4}
\]
Indeed the symmetric part of the model generator has norm
\(|V_*-\omega^2|/(2\omega)\). Thus both the model transfer and its
inverse have norm at most \(e^{17}\) by (3). Variation of constants
and the integral inequality for the relative transfer give (4),
since the two generators differ by norm \(|V-V_*|/\omega\).
The bound is independent of the interval length and the number
of intervening zeros. It concerns the two-dimensional linear
oscillation equation along the profile.

## 5. Effective orders for interior control

**Unscaled.** For \(0<\epsilon\le1\) and \(n\ge2\cdot10^{10}/\epsilon\),
a single interval of length at least \(n/2\) omits at most
\(6\cdot10^9/\epsilon\) interior zeros and satisfies throughout
\[
 |X|,\ |v|,\ |p|,\ h,\ |r-\bar r|<\epsilon ,
\]
where \(\bar r=\pm 2\gamma\) or \(2\gamma\tanh(\gamma(s-s_*))\).
This gives the same five errors as the [unscaled comparison](../../../EFFECTIVE_CORE.md).

Indeed the cost per end to reach \(H=1/128\) is below \(49\cdot10^6\)
by §§1–2. Continue until the first dyadic \(H\le(\epsilon/512)^2\).
The earlier inverse scales sum to at most
\(3.5\cdot512/\epsilon\), and \(3/\lambda\le 3\sqrt2\cdot512/\epsilon\)
at this last step. Now (2) and \(A+Z\ge X^2/2+3v^2/4\)
give the first four errors, and
\[
 |r'-2\gamma^2+r^2/2|\le E=54(\gamma+\epsilon/512)\epsilon/512.
\]
Trim another \(32/\epsilon\) at both ends for scalar comparison.
When \(\gamma\le\epsilon/8\), the upper comparison
\(u\coth(ud/2)\le u+2/d\), with \(u=\sqrt{4\gamma^2+2E}<.31\epsilon\),
bounds \(|r|\) at distance \(d\) or more from the ends by reversal.
Use \(\bar r=2\gamma\).
Otherwise \(u_\pm=\sqrt{4\gamma^2\pm2E}\) are positive and within
\(E/\gamma<.11\epsilon\) of \(2\gamma\). Every zero of \(r\) is
increasing. Compare on both sides of a zero with the two hyperbolic
tangents through that zero, using
\(|\partial_u(u\tanh(ud/2))|\le2\). Without a zero orient so \(r>0\)
and bound \(r\) between \(u_-\tanh(u_-d/2)\) and \(u_+\coth(u_+d/2)\),
using distance from the left end. Both differ from their limiting
values by at most \(2/d\). These comparisons use the interval
*before* the last trim.

The total removed per end of \(I\) is below \(2.21\cdot10^9/\epsilon\).
Use \(S\ge3(n-2201)/4\), with omitted zeros bounded by 2202 plus
\(4/3\) times the removed length, by zero spacing. The assumed
order ensures the interval survives every trim.

**Scaled.** For \(n\gamma\ge4\cdot10^9\) the conclusion of the
[scaled comparison](../../../SCALED_CORE.md) holds with at most
\(10^9/\gamma\) omitted zeros and length at least \(n\gamma/2\)
in \(\gamma s\). In particular \(h<10^{-76}\gamma^2\),
\(|X|,|v|<10^{-36}\gamma^2,\ |p|<10^{-74}\gamma^3\) and after
possible reversal \(r/\gamma\) differs from 2 or a translate of
\(2\tanh(\gamma s)\) by less than \(10^{-30}\). On this interval
(4) is less than \(10^{-16}\).

From \(1/128\) halve to \(H\le\gamma^2\). If any steps are needed,
the sum of the inverse scales used is at most \(3.5/\gamma\).
Then take 260 further steps at scale \(\lambda=\gamma\) and
trim \(3/\gamma\) more. Now \(H\le2^{-260}\gamma^2\), so (2)
gives the stated estimates and
\(|r'-2\gamma^2+r^2/2|/\gamma^2<10^{-35}\).
Apply the [last scalar comparison](../../../SCALED_CORE.md#4-the-radial-trajectory-and-the-order-count)
with at most another \(100/\gamma\) removed per end.
The cost per end is below \(370000000/\gamma\). The same zero
spacing argument gives the scaled length and omitted count.
In either regime the dyadic proof works also if the height
already lies below the target on a larger interval.

## 6. Total proper length and a global bound on slope ratios

Write \(\ell\) for the entire proper length, \(k_L,k_R\) for the
positive inward slopes and \(T=\max(0,\log(169/(4e^{100}K)))\).
For every regular profile as above,
\[
 \begin{aligned}
 |\pi n-\omega\ell|&< 9010000+7T,\\
 |\log(k_R/k_L)|&\le\frac{\pi\gamma}{\omega}n+15000000
       +2500000\log\min(1/\gamma,1+S)+5T .
 \end{aligned}                                                    \tag{5}
\]
One may use \(1+S\le 7000000+3n\) in (5). These deliberately loose
constants give a uniform asymptotic estimate. On compact angular
bands the slope result has the same leading term as the
[fixed-\(K\) theorem](../../../FIXED_K_TAIL.md), with an explicit
remainder for every order. It does not count the profiles at a
given slope ratio.

On the part at distance at least 5 from the axes, \(L+J\le13\)
gives \(e^U=K/(LJ)\ge4K/169\). Thus \(S=\max(0,\ell-10)\) for
\(T=0\). In general, [the passage argument](../../../EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros)
bounds the omitted length by 1614 except where \(U<-100,\ G>.99999,\)
\(|v|<.05,\ |r|\le3\). There
\((r+3v)p\ge6G-4\) implies \(|p|>.6\). Since \(U\) first increases
and then decreases, the total variation where \(U<-100\) and the
distance from the axes is at least 5 is at most \(2T\).
Consequently \(\ell-S\le1614+10T/3\), proving the first bound.

For the second, \(q=\sqrt Q\) satisfies \(q''=(3G-1)q\) with
endpoint vectors \((q',q)=(k_L/2,0),(-k_R/2,0)\).
In the norm of \((q',bq)\) with constant \(b>0\), the absolute
logarithmic growth rate is at most
\[
 \frac{|3G-1+b^2|}{2b}
 \le\gamma+\frac{(b-\gamma)^2}{2b}+\frac{3|G-m|}{2b}
\]
by the symmetric part of the generator. Use \(b=1\) outside \(I\),
where the first expression is at most \(3/2\). On \(I\) put
\(d=\max(\gamma,1/(1+S))\). Choose \(b\) on nested subintervals.

1. Through the first seven steps, including the outer pieces with
   \(h\ge1\), take \(b=\max(d,1/12)\). Their length is below
   \(98\cdot10^6\) in total. Their contribution beyond \(\gamma S\)
   is at most \(98\cdot10^6/24+1/2+18\cdot250000\), by §3.
   Here and below \(b=d\) costs at most \(1/2\) for the middle
   term integrated over the entire interval, since either \(d=\gamma\)
   or \(d S<1\).
2. For dyadic steps \(H>d^2\) starting at \(H=1/128\), use
   \(b=\max(d,\sqrt H/3)\) on the two strips removed at that step.
   Their combined length is at most \(2400000/\sqrt H\), and
   \(\int|G-m|\le91000\sqrt H\) by §3, including the initial
   trims since \(6\sqrt{128}<1000\sqrt{1/128}\). The excess
   per step is at most \(2400000/6+1/2+(9/2)\cdot91000\).
   There are at most \(3\log(1/d)\) such steps, since the starting
   height is \(2^{-7}\) and \(2/\log2<3\).
3. On the remainder \(H\le d^2\), take \(b=d\). The summed bound
   \(\int |G-m|\le320000\sqrt H\) now includes the initial trims,
   by the preceding step estimate and the same geometric series.
   This costs at most \(1/2+480000\) in excess.

At switches the product of norm changes is at most \(1/d\) in
either orientation, since the weights decrease then increase.
Use \(\gamma S\le\pi\gamma n/\omega+9000000\gamma/\omega\) and
\(\gamma/\omega<.55\) to obtain (5).

Run the [symbolic and rational checks](phase.py) from the project
root with Python, SymPy and assertions enabled.

~~~sh
python3 -B research/detached/general/phase.py
~~~

The differential comparisons, integration and geometric deductions
are written proofs outside Lean.
