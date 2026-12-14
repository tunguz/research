# An explicit interior interval of log slope ratios

Use ordered axes, \(\Lambda=-1,c=1\), and define
\[
 \gamma=\sqrt{3m-1},\quad M=10^{220}\gamma^{-10},\quad
 N=n\gamma,\quad \mathfrak r=\log(a_R/a_L)
\]
where \(m\) is the upper homogeneous root for \(0<K<32/729\),
\(n\) the mode order, and \(a_L,a_R\) the positive inward slopes
of \(Q\). The convention for \(\mathfrak r\) fixes the sign in
the derivative below.

**Theorem.** At every \(K,n\) satisfying
\[
       N\ge\max(10^{15},50000\log M),                              \tag{1}
\]
write \(\omega=\sqrt{25-35m}/2,\ A_n=\pi N/\omega\). For
every prescribed log ratio in
\[
          |\mathfrak r|\le A_n-2\cdot10^{14}-4000\log M,            \tag{2}
\]
there are **exactly two** profiles of that order and slope ratio, one of each sign.
Neither is affine. The pair \((K,\mathfrak r)\) gives smooth local
coordinates at every one of them. Thus each sign gives a single
regular arc in this interval at fixed \(K\), with no stationary
point of \(K\) or fold of the slope ratio there.
The interval contains \(|\mathfrak r|\le N/3\).
Every actual profile, including the affine marks, satisfies
\[
           |\mathfrak r|\le A_n+7\cdot10^{13}+2|\log K|+\log M .
                                                                    \tag{3}
\]
Thus at fixed \(K\) any exceptional behavior at these orders
is confined to two intervals of bounded width independent of \(n\).

This makes a central part of the [interior count](FIXED_K_TAIL.md#existence-and-uniqueness-away-from-the-extremes)
quantitative, uniformly down to \(K=0\) from above. The bound
still depends on the angular level as \(K\) approaches \(32/729\).
The [continuation paths](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
then give attachment throughout (2). In fact \(K<K_n\) under
(1), so the two affine marks have reciprocal ratios. They are
excluded from (2), hence lie on opposite sides of it. A path
of either sign joining them must realize every value in (2),
and uniqueness identifies the profile there. The extreme ratios
remain open.

For the seed comparison, put \(b_n=10/[3(n+3)(n+4)-8]\) and
\(f(v)=(1+v)^3(1-v/2)^2(1-2v)\). Then \(K/(32/729)=f(\gamma^2)\)
and \(K_n/(32/729)=f(-b_n)\).
On \(|v|\le1/2\), \(2v^2\le1-f(v)\le6v^2\) by expanding
the polynomial and bounding the terms after the quadratic one.
Now \(\gamma^2=N^2/n^2>2b_n\), proving \(K<K_n\).

We use [effective outgoing matching](EFFECTIVE_ENDS.md), including
its conventions at affine resonances. Let \(H_*=1000\log M\),
\(k=\omega/\gamma,\ y=10^{-30}\).
All lengths denoted by \(T\) use scaled time \(t=\gamma s\);
\(s\) itself is proper distance. Section numbers and equation
numbers referring to the end proof belong to that note.

## 1. Balanced slopes force two long sides

Let \(J\) be the interval constructed in [the scaled core](SCALED_CORE.md),
of scaled length at least \(N/2\). Write \(q=\sqrt Q\).
At the left edge of \(J\) we claim
\[
 -6\cdot10^{13}<\log(q/a_L)<6\cdot10^{13}+2|\log K|+\log M .      \tag{4}
\]
The same bound holds inward from the right. The key point is that
the long outer regions possible at small \(K\) cannot decrease
\(q\) unboundedly in the incoming direction.

Indeed \(q_{ss}=(3G-1)q\), with \(q_s(0)=a_L/2\), whence
\(q(1)\ge a_L\sin(1)/2>.4a_L\) by comparison with the sine.
Write \(r=2q_s/q,\ p=U_s,\ v=(\log G)_s\) as in
[the passage estimates](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros).
From distance 1 to the left edge of their \(I\), \(r\ge-3\)
by comparison from the right. If there is a portion before \(I\)
at distance at least 5 with \(U<-100\), \(p\ge0\) there by
concavity of \(U\) in volume and \(U\ge-100\) on \(I\).
Except for at most 401 units at each edge of that portion the
passage proof gives \(G>e^{-10^{-5}},\ |v|<.05\) and
\[
        (r+3v)p\ge p^2+6G-4 .
\]
This forces \(r>0,\ p>.6\) on the remaining part. It has length
at most \(|\log K|\). Indeed \(G\ge e^{-26}\) there and
\(KG^3e^{-2U}\le13\) by the same passage estimates. Hence
\(U\ge(\log K)/2-41\), and we integrate \(p\) up to \(U\le-100\).
The total loss in the logarithm up to \(I\) is below
\(1+1.5(4+802)<1300\). Since \(q_{ss}\le2q\) gives \(q(1)<a_L\)
and \(q(2)<4a_L\), while \(r\le3\) from distance 2 on, the
total gain is below \(1300+1.5|\log K|\).

Use \(r\ge-3\) for the first \(1.22\cdot10^{13}+1\) units of
proper distance in \(I\). From there up to the edge of \(J\),
the [corrected radial comparison](SCALED_CORE.md#1-a-radial-comparison-independent-of-the-order)
gives \(\widehat r=r+(B_0)_s\ge-6\gamma\).
Only the **lower** comparison is being used. It follows by measuring
distance from the right in that argument, so the additional
\(2/\gamma\) trim is needed on the right only. Also
\(2/3<e^{B_0/2}<3/2\) there and the total trim up to \(J\)
is less than \(1.23\cdot10^{13}/\gamma\). Integration of
\((\log q)_s=(\widehat r-(B_0)_s)/2\) now proves the lower bound in (4).

For the upper bound use \(r\le3\) for the same first trim.
Writing \(u\) for unscaled distance thereafter, we have
\(\widehat r<16\) on the first unit by the passage bounds and
\(|p|<.05\). At larger distances, the forward comparison in the
corrected time \(\tau\ge 2u/3\) gives
\[
 \widehat r\le(3/2)3\gamma\coth(3\gamma\tau/2)
                   \le4.5\gamma+4.5/u .
\]
The integral contribution from \(1/u\) is at most
\(2.25\log(1.23\cdot10^{13}/\gamma)<\log M\) for the log of \(q\).
These estimates prove (4).

Let \(T_J\) denote the scaled length of \(J\). The scaled core
retains all but at most \(4\cdot10^{13}/\gamma\) mode zeros.
Apply the [transfer zero count](EFFECTIVE_TRANSFER.md#3-contraction-with-explicit-kernels)
to the interval or to each of the two halves at its crossing.
For a half of scaled length below 15 simply use the zero spacing
\(3/4\) in proper distance, which costs at most \(1+20/\gamma\)
zeros. Allowing zeros at the edges or the crossing gives
\[
       T_J\ge A_n-10^{14}
\]
since \(\omega>1.3\) and
\(\pi(4\cdot10^{13}+30)+20 <1.3\cdot10^{14}\).

If \(J\) has no crossing, orient it so \(R=r/\gamma>0\) and set
\(h=0\). Otherwise orient the longer side rightwards and let \(h\)
be the scaled length of the shorter side. Suppose \(h<H_*+1\).
At the start of the longer segment, either the left edge or the
crossing, \(\log(q/a_L)>-6\cdot10^{13}-2h\), since \(|R|<3\)
on \(J\). By [entry into the terminal graph](EFFECTIVE_ENDS.md#4-why-actual-long-profiles-reach-this-graph)
the actual length \(T\) from there to the normalized right cut
is at least \(A_n-10^{14}-h-1\). The log gain in \(q\) is at least \(T-1\)
by the transfer estimate. At the cut \(a_R=q\gamma/\sqrt{L(X_c)}\)
with \(L(X_c)<1\). Thus in the chosen orientation
\[
 \log(a_R/a_L)> A_n-1.6\cdot10^{14}-3h-2+\log\gamma
                  > A_n-2\cdot10^{14}-4000\log M
\]
by (1), since \(-\log\gamma<(\log M)/10\). This contradicts
the prescribed range (2). We have two sides of lengths at least
\(H_*+1\), so [the crossing analysis](EFFECTIVE_ENDS.md#6-two-terminal-matches-from-a-crossing)
applies. In particular the profile is non-affine and has a unique
upward crossing.

To prove (3), take either type of \(J\) and the longer oriented
segment as before. The log gain to its right cut is at most \(T+1\)
and the transfer zero count gives \(T\le A_n+10/\!k\).
At the start of this segment \(q\) is no larger than at the left
edge of \(J\) by monotonicity up to the crossing, or equality in
the one-sign case. Since \(\sqrt{L(X_c)}>y/2\), the upper bound
in (4) gives
\[
        \log(a_R/a_L)< A_n+7\cdot10^{13}+2|\log K|+\log M .
\]
For the opposite direction, if there is a crossing, the loss
in log \(q\) from the left edge to the crossing is at most
\(h+30\). For \(h\ge15\) this follows from the transfer on that
half, and otherwise from \(|R|<3\). This bound also suffices
when \(h=0\). We have \(T\ge h-1\), so the lower estimate
from (4) and the longer transfer gives
\(\log(a_R/a_L)>-6\cdot10^{13}-32+\log\gamma\). This proves (3).

## 2. Counting the lifts

Use the outward coordinates on each side and a central rightward
mode \(\Gamma=r_0(\cos\eta,-\sin\eta)\), with \(r_0>0\).
The two initial vectors \(\xi=S^{-1}\Gamma\) are obtained by
applying the inverse transfer matrix \(S^{-1}\) to the vectors
of angles \(\eta,-\eta\) on the right and left, respectively.
Write their radii and lifted clockwise angles as
\[
 z_i=\alpha_i(\eta)r_0,\qquad
 \theta_R=\Theta(\eta),\qquad\theta_L=\Theta(-\eta).
\]
The matrix is upper triangular with positive diagonal and condition
number at most 10. Take \(\Theta(0)=0\). It fixes all multiples
of \(\pi\) on the lift and
\[
 |\Theta(\eta)-\eta|\le\pi,\quad
 .1\le\Theta'\le10,\quad 1/5\le\alpha_i\le2,\quad |\alpha_i'|\le2 .
\]
These follow from the singular values and the angle derivative
formula (determinant divided by squared image norm).

Choose the terminal lift \(\theta_e\) at the cut by transport
from angle zero at the regular axis for the positive divided
vector of §3 of the end proof. Denote its value at the reference
cut by \(\theta_*\). Then
\[
                       |\theta_*|<1200/\gamma .                   \tag{5}
\]
Indeed the reference cap has proper length
\(\gamma^{-1}\log((1+\sqrt{1-y})^2/y)<72/\gamma\) with \(y=10^{-30}\).
The [mode separation](EFFECTIVE_BAND.md#1-one-interval-containing-almost-all-zeros)
bounds the number of interior zeros by \(1+96/\gamma\).
They are exactly the interior crossings of multiples of \(\pi\),
all in the positive direction toward the axis. The separation
estimate uses the local differential equation and applies also
to the regular divided solution on the cap. These facts imply (5).
The nearby lifts use this same choice by continuity.

Let \(j_i\) be the terminal integers in §5 of the end proof.
The outward angle at the axis tends to \(j_i\pi\) from below,
since \(\Gamma_1\) has the sign of the axis \(G_{xx}\) and
\(\Gamma_2/\Gamma_1\) tends to zero through positive values
in the outward frame. It is negative in the inward frame by
the axis equation. Reversing the third derivative changes its
sign, and the angular convention is clockwise. Thus the number of
mode zeros strictly inside each wing is
\(j_i-1-\lfloor\theta_i/\pi\rfloor\).
The floor sum is \(-1\) unless the center is a zero, when the
sum is 0 and the center contributes one more zero. Hence
\[
     j_R+j_L=n+1,\qquad \operatorname{sign}W_{\rm left}=-(-1)^{j_L}.
                                                                    \tag{6}
\]
For the sign use \(W=-10G_{xx}/3\) in inward unit-slope coordinates
at the left axis. Changing the central lift by \(2\pi\) changes
the two integers by \(+2,-2\) in right, left order. Fix \(j_L\)
of the required parity nearest \((n+1)/2\), taking the smaller
in a tie. Then (6) determines \(j_R\). Every possible profile of
the required sign has a unique real central lift with these integers.

## 3. Construction for the central lifts

Set
\[
 \bar T=\frac{\pi(n+1)+2\theta_*}{k},\quad
 \Delta=\frac{(j_R-j_L)\pi-2\eta}{k},\quad
 T_R^0=(\bar T+\Delta)/2,\quad T_L^0=(\bar T-\Delta)/2 .
\]
At every match the phase estimates of the end proof give
\[
                   |k(T_i-T_i^0)|<12 .                             \tag{7}
\]
Indeed \(|\varphi(T)-\theta_i-kT|<6\),
\(|\theta_e-\theta_*|<1\) by (7), (9)–(10) of that proof,
and the initial angle correction is at most \(\pi\).
The same error bound compares the angle equation with its linear
model at every tested \(T\ge H_*\) before solving for length. The cut lift obtained by transport
from the regular axis agrees throughout this neighborhood with
the continuous lift in the end proof, since they agree at the
reference point.

Take the full interval
\(|\Delta|\le A_n-10^{14}-3000\log M\).
Since \(\bar T>A_n-2000\) by (5) and \(1.3<\omega<2\),
both comparison lengths exceed \(H_*+100\).
For any \(0\le r_0\le M^{-100}\) and either side, the target
angle lies above the value at \(H_*\) by (7). Therefore (10)–(11)
of the end proof solve the terminal equations uniquely on that
wing, for \(T_i\ge H_*\). In fact \(T_i>H_*+80\).
For fixed \(\eta\) impose the remaining scalar equation (14)
of the end proof. Its left side minus right side is negative
at \(r_0=0\) by the signed errors (12), and positive at \(M^{-100}\)
by (13) and \(e^{-T_i}\le M^{-1000}\).
At every zero its radial derivative is positive by the proof
of §6 there. That argument only uses the matching equations and
small initial data. There is exactly one zero, smooth in \(\eta\).

The matching solutions give actual regular profiles. On the
interior transfer interval the inverse coordinates belong to
the positive local state near the upper homogeneous solution.
The homogeneous mode transport and scalar equations there are
the vector field of the energy shell in those coordinates.
The terminal graph matches a regular axis germ by (5) of the
end proof. The two volume scales are chosen for a common positive
central \(q\), then normalized to the required interval.
The scalar matching condition and reversal identify the two central
states. The resulting solution has order and sign given by (6).
Its upward crossing is unique, since at any zero of \(R\) in
the transfer ball the derivative is positive and the two cap
polynomials have only the maxima described in the end proof.

## 4. Inverting the slope ratio

Fix the common central \(q=1\). With \(L_i=L(X_c)\) in the
inward unit-slope normalization on side \(i\), set
\[
 B_i=\log a_i=\log\gamma+\log\cosh T_i+
               \tfrac12\int_0^{T_i}Y_i(t)\,dt-\tfrac12\log L_i .
\]
The end graph has \(L_i/L_0(X_c)\) within \(10^{-10}\) of 1 by
(3) of that proof. The integral has modulus below \(10^{-14}\).
Consequently for all solutions of the two matches, including
the ones forced in §1, (7) gives
\[
                |\mathfrak r-\Delta|<20 .                         \tag{8}
\]
Here \(k>1.8\) and
\(|\log\cosh T_R-\log\cosh T_L-(T_R-T_L)|<1\).
This already puts every possible solution of the prescribed
problem strictly inside the constructed lift interval,
since its central radius is below \(M^{-100}\) by §6 of the
end proof.

We verify strict decrease along that interval. Write
\(\epsilon=\max_i e^{-T_i/2}\le M^{-500}\).
At fixed \(r_0\) the length derivatives in \(\eta\) are bounded
by \(M^4\) from (11) of the end proof. In (12) there, the
\(\partial_z D_T\) bound holds for \(\partial_\theta D_T\)
as well, by the same incoming Cauchy estimate since
\(\|\partial_\theta\xi(0)\|=|z|\). For the stable scalar,
\(|S_z|\le10^{12}|z|\) and \(|S_\theta|\le10^{13}z^2\) in the
present range. Indeed the quadratic bound (13) there holds
for complex initial vectors as a bound by \(10^{11}\|\xi(0)\|^2\).
Apply Cauchy on vector radius \(|z|\).
Thus the derivative in \(\eta\) of the scalar residual at fixed
\(r_0\) has modulus at most \(M r_0^2+M^6\epsilon^2\).
Its radial derivative is above \(10^{-23}\gamma r_0\) at the
root and \(M^{-2}\epsilon\le r_0\le M^2\epsilon\). We get
\[
             |dr_0/d\eta|\le M^{12}r_0,\qquad
             |dz_i/d\eta|\le M^{13}r_0 .
\]
Differentiate the two phase equations along the constructed curve.
The contribution from \(\Psi_z\,dz_i/d\eta\) is bounded by
\(M^{16}r_0\), whereas \(\Psi_\theta>1/3000\) and the angle
derivatives have opposite signs and moduli at least .1.
As \(1<\Psi_T<3/\gamma\), this yields
\[
           -dT_R/d\eta,\ dT_L/d\eta > 10^{-6}\gamma .
\]

For clarity the derivatives in the slope formula require more
than a uniform value bound. Before solving for length but after
the terminal scalar match, the one-wing function \(B\) satisfies
\[
 .9<B_T<1.1,\qquad |B_z|\le M^2,\qquad
 |B_\theta|\le M^2 |z|+M^{140}e^{-T/2}.
\]
Here are details. For \(\log q(T)\) at fixed terminal \(P\)
the input derivatives in the initial vector and in terminal \(P\)
are bounded by \(10^{10}\), by the holomorphic integral estimate
of the interior transfer and Cauchy on radius \(10^{-25}\).
The initial-angle variation costs an extra \(|z|\).
The fixed-data length derivative equals \(R(T)/2\) minus
\(P'(T)\partial_\pi\log q(T)\), by the same length variation
as in the transfer proof. Use \(|P'(T)|\le20y\) and
\(|R(T)-2|<10^{-20}\).
The terminal scalar derivatives from (10) of the end proof
are at most \(M^{84}e^{-T/2}\).
For the cap term, the first derivative of \(\log L_i\)
in the terminal graph variables is below \(M^{30}\):
use \(L_i>.5y^2\), Cauchy's estimate on the forward shooting
parameters and the graph inverse derivative bound \(2M^{15}\).
Those variables have derivatives in \(T,z,\theta\) below
\(M^{90}e^{-T/2}\) by (9)–(10) of the end proof.
These estimates give the three displayed bounds.

It follows that \(d(B_R-B_L)/d\eta<0\), since the errors from
the radius and initial angle are below \(M^{145}\epsilon\)
on each wing and \(M^{145}\epsilon<10^{-8}\gamma\).
At the two endpoints of the \(\Delta\)-interval the slope values
bracket (2) by (8). We have existence and
uniqueness at each prescribed ratio, for either choice of sign.
The nonzero slope derivative and smooth local \((K,\eta)\)
coordinates prove the coordinate claim.

## Checks

See [the end proof and its checks](EFFECTIVE_ENDS.md) and the
[additional rational margins](effective_strip.py).
Run the latter with Python 3 and assertions enabled.
The [recorded arithmetic checks](effective_strip_replay.txt) accompany
the proof. The analysis, including the angle count and matching, is
outside Lean.

~~~sh
python3 -B effective_strip.py
~~~
