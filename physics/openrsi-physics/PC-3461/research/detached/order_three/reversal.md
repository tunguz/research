# Axis selection for order three and a sharper flux test

Use \(\Lambda=-1,\ c=1,\ K>0\) and ordered axes. At order three
\(W=G_{xxx}/G\) has three simple interior zeros. Under reversal,
the interior values change sign and the axes interchange. Thus
the **inward endpoint signs agree**. The two ordered signs require
separate proofs. Within either sign the
[one-end argument](../README.md#only-one-end-needs-to-pass-the-test)
applies with \(F=I-4\). The successful choice of end may change
from profile to profile.

The [reflection-fixed count](../positive_orders/symmetric.md) already
accounts for every profile fixed by reversal. At an odd order a
component could be exchanged with another one or preserved without
a fixed point. Counting only the fixed profiles cannot settle this.

## Flux-selected axis

At the selected axis of any regular profile, of **any order**, one
has
\[
                         g=G(0)<3/4 .                           \tag{1}
\]
The earlier [central flux proof](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
gave \(g<7/8\). In the negative inward orientation (1) saves the
last 16 rows of a mesh in \(128g\). For positive inward \(W\) the
stronger existing bound \(g<1/2\) still applies.

To select the axis, take a maximizer \(x_*\) of
\(T=\log(G^2P)\) and orient so that
\[
             R=Q_x-Q(\log(GP))_x\le0\quad\text{at }x_* .
\]
In case of equality either orientation is allowed. Normalize
\(Q_x(0)=1\). The following quantities use \(dx/ds=\sqrt Q\).
\[
 r=Q_x/\sqrt Q,\qquad A=G_s,\qquad a=A/G,\qquad
 z=(\log(GP))_s,\qquad U=QG_{xx},\qquad L=P/G,\qquad J=K/(GP^2).
\]
By [the equations](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
and [concavity](../../../FIXED_AXIS.md#2-locating-the-high-orders),
\(T_{xx}\le0,\ 0<G<1,\ \langle G\rangle<1/3\), and
\[
\begin{aligned}
 T_s&=a+z,& R&=\sqrt Q(r-z),& R_x&=2G-J,\\
 r_s&=6G-2-r^2/2,& J/G^3&=K e^{-2T},\\
 6G-4+L+J&=r(a+z)-a^2+az-z^2, &
 L&=2(1-G)+ra-a^2+U/G .
\end{aligned}                                                    \tag{2}
\]

### A restriction at every interior sample

Write \(v\) for an interior point and put
\[
 B(v)=\max\left\{2/3,\frac{16+\max(r(v),0)^2}{32}\right\}.
\]
If \(T_s(v)>0\) and \(R(v)>0\), then
\[
                  2(G^2P)^2(v)< K B(v)^2 .                     \tag{3}
\]
Moreover if \(G(v)\ge2/3,\ r(v)>0\), then (3) holds even without
assuming either derivative sign, and
\[
                         r(v)^2>32G(v)-16 .                    \tag{4}
\]
In particular (4) requires no sign assumption on \(A\).

To see this, \(T_s(v)>0\) places \(v\) before \(x_*\). In the
second case this sign follows from the energy equation in (2).
We have \(G(x_*)<2/3\). At an interior maximizer this follows by
setting \(a+z=0\) in (2). If \(x_*\) is the right endpoint use
\(T_s\ge0,\ r<0\) nearby in (2) and pass to the endpoint, where
\(L,J\) remain positive.

Set \(M=\max_{[v,x_*]}G\). When \(M<2/3\) we only need the
case \(R(v)>0\). If \(J(v)/G(v)^3\le2/M^2\), monotonicity of
\(T\) gives \(J\le2G\) on the whole interval. Then \(R(x_*)>0\),
a contradiction. Thus \(K e^{-2T(v)}>2/M^2\), which gives (3).

When \(M\ge2/3\), let \(w\) be a maximizing point for \(G\).
It precedes \(x_*\), satisfies \(a(w)\le0\), and has
\(T_s(w)>0\) by concavity and the energy identity. The energy
thus forces \(r(w)>0\) and \(0<z(w)<r(w)\). Indeed
\(a+z>0,\ a\le0\) imply \(z>0\), and
\(rz\ge r(a+z)>a^2-az+z^2\ge z^2\). Consequently \(R(w)>0\).
The same monotonicity argument from \(w\) to \(x_*\) gives
\(J(w)>2M\). At \(w\) complete the energy square in \(z\) to get
\[
 8M-4 < 6M-4+L+J
 \le r^2/4+3ra/2-3a^2/4\le r^2/4.
\]
On \([v,w]\), comparison in the \(r_s\) equation gives
\[
 32M-16<r(w)^2\le\max\{12M-4,\max(r(v),0)^2\}.
\]
Since \(12M-4<32M-16\), necessarily \(r(v)^2>32M-16\)
and \(r(v)>0\). This proves (4) if applicable. Finally
\(K e^{-2T(v)}\ge K e^{-2T(w)}>2/M^2\) and \(M<B(v)\), giving (3).

The exclusion (3) strengthens the elementary selection test when
\(r<4\). An interval calculation can retain the elementary test
elsewhere. In particular (4) allows the safe rejection
<code>G.lo() >= .667 && r.lo() > 0 && (32*G-16-sq(r)).lo() >= 0</code>.

### Proof of the axis bound

Suppose \(g\ge3/4\), and let \(d\) be the first point with
\(G(d)=2/3\), which exists by the mean bound. On the prefix
\(Q_{xx}=6G-2\ge2\), hence \(r>0\), \(Q\ge x+x^2\) and (4)
holds. The [axis formulas](../../../MATCHING.md#2-initial-data-without-a-coordinate-scale)
and \(8g^2p\le1\), with \(p=P(0)\), give
\[
 G_{xx}(0)=K/(2gp)+2(1-g)(g-p)>0,\qquad W(0)=-10G_{xx}(0)/3<0 .
\]
For \(Y=Q^{7/4}W\) the
[mode equation](../../../BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
has the form \(Y_{ss}+\Omega^2Y=0\), where
\[
 \Omega^2=35G/2-5/2-35r^2/16
          <65/2-105G/2<0 .
\]
Both \(Y,Y_s\) start strictly negative in the interior and stay
negative by the equation. Therefore \(W<0\). Also \(U>0\), since
at a zero of \(U\) the equation \(QW_x+3Q_xW=-10G_{xx}\)
would give \(Y_s/Y=-5r/4<0\). Thus \(G\) is strictly convex,
with \(G_{xx}\) decreasing. It decreases up to \(d\), since
\(G_x(d)\le0\) at a first drop.

Write \(f=-G_x\). It is nonnegative, decreasing and convex.
From \(f(0)=2g(1-g)-p<3/8\) we obtain
\[
 d\ge2/9,\qquad g\le2/3+3d/8,\qquad
 f(d)\ge 2(g-2/3)/d-f(0)>1/(6d)-3/8 .
\]
The last comparison integrates the chord bound on \(f\).
Since \(\sqrt{Q(d)}\ge\sqrt{d+d^2}>1/2\), this implies
\[
                  a(d)\le\min(0,9/32-1/(8d)).
\]
For \(r(d)\), integrate \((Q_x^2)_x=(12G-4)Q_x\).
The weighted mean of \(G\) against \(dQ\) is at most
\((g+2/3)/2\), using the upper chord bound on \(G\) and the
increase of \(Q_x\). Thus
\[
 r(d)^2\le 1/(d+d^2)+6g
          \le 1/(d+d^2)+\min(6,4+9d/4).
\]

Apply (3) and (4) at \(d\), where \(B=(16+r^2)/32\).
Eliminating \(L\) from the last two identities of (2) yields
\[
 2/3+16/(27B^2)<2/3+J+U/G=z(r+a-z)\le(r+a)^2/4 .              \tag{5}
\]
Here \(r+a>0\) since \(z>0\). For \(d\ge1/3\) one has
\(r^2\le7\), by convexity of \(1/(d+d^2)+4+9d/4\)
up to \(2/3\), and the bound \(g<1\) afterwards.
Then (5) fails even with \(a=0\). For the remaining range use
consecutive intervals with endpoints
\[
            2/9,\quad 29/125,\quad 1/4,\quad 7/25,\quad 1/3.
\]
The upper bounds on \(1000r\) are respectively
\(2861,2833,2787,2725\). Bound \(B\) using the upper estimate for
\(r^2\) at the left endpoint, and \(a\) at the right endpoint.
In every case the left side of (5) exceeds the right by more than
\(9/1000\). This proves (1).

## An explicit shrinking strip for small \(K\)

For the same flux-selected axis we also have the **uniform bound**
\[
                           g^6<131072 K .                       \tag{6}
\]
There is no angular regularity hypothesis and no dependence on
the order or the opposite slope. For positive inward \(W\) the old
flux test with \(p>g\) already implies \(g^6<K/2\). The issue is
to control the negative inward sign when \(p\) is small.

Let \(d\) be the first zero of \(R\). It exists, since \(R(0)=1\)
and \(R(x_*)\le0\). It is interior since at the other endpoint
\(R\) is strictly negative. On \([0,d]\) we have \(T_x\ge0\), and
\(J(d)\ge 2G(d)\) from \(R_x(d)\le0\). Thus
\[
            G^3L=e^T\le e^{T(d)}\le G(d)\sqrt{K/2}<\sqrt{K/2}.
\]
Suppose \(\sqrt{K/2}\le g^3/512\). Until a first drop to \(g/4\),
or through \(d\) if earlier, this gives \(L<1/8\).
Write \(F=\log G\). Since \(g<3/4\), the equation
\((QF_x)_x=2G-2+L\) makes \(G\) strictly decreasing there.

Use the [integrated inequality](../positive_orders/axis_warp.md#integrated-bound-on-the-two-end-intervals)
\(\int_0^x J\le1+\int_0^x L\). From (2) we have
\[
 R\ge\int_0^x(2G-L),\quad
 Q_x=QT_x-QF_x+R\ge2x-2\int_0^xL\ge 7x/4 .
\]
Two consequences are
\[
 \frac1x\int_0^xG\ge5/8-1/(6x),\qquad
 Q\ge 7x^2/8+2/15\quad(x\ge4/15).
\]
Use \(Q_x=1+6\int_0^x G-2x\) for the first, and \(Q\ge x-x^2\)
through \(4/15\) followed by integration of \(Q_x\ge7x/4\)
for the second. In particular \(xG\) is increasing. Indeed
\(-QF_x\le2x\) suffices up to \(4/15\), and thereafter
\[
 -3QF_x=1+4x-Q_x-3\int_0^x L\le1+2x,\qquad
 3Q-x(1+2x)\ge (5x-4)^2/40 .
\]

At a first drop \(G(x)=g/4\), monotonicity of \(yG(y)\) gives
\(G(y)\le g\min(1,x/(4y))\) on \(0<y\le x\). Consequently
\[
             5/8-1/(6x)\le\frac1x\int_0^x G
                    \le g(1+\log4)/4 <3g/5 .
\]
For \(0\le y<1\) up to the drop, integration of \(-QF_y\le2y\)
gives \(G(y)\ge g(1-y)^2\). Thus \(x\ge1/2\), and using the
point \(y=1/3\) in the bound for \(yG(y)\) yields \(x\ge16/27\).
The mean inequalities now contradict \(g\le9/16\).

For \(g\ge9/16\) substitute the same lower bound on \(G\) in
the integrals for \(Q\) and \(QF_y\). For \(y\le1/2\) this gives
\[
 -F_y\le\frac{2-2g(1-y+y^2/3)}{1-y+g(3y-2y^2+y^3/2)}
       \le 4/3.
\]
The fraction decreases in \(g\). At \(g=9/16\), four thirds of
the denominator minus the numerator is a concave polynomial
positive at both endpoints. Thus \(G(1/2)\ge g e^{-2/3}>g/2\)
and \(x>1\). The mean inequalities now contradict \(g<3/4\).

We conclude \(G>g/4\) and \(G_x<0\) throughout the prefix to \(d\).
Then \(G(x)\ge G(d)\) improves the original bound to
\(L\le\sqrt{K/2}/G(x)^2<g/32\). Hence \(R(d)\ge\int_0^d(2G-L)>0\),
a contradiction proving (6).

For small enough \(K\) the [square-root estimate](reversal_jets.md)
is stronger. It gives \(g^2<2^{30}K\) at either sign and
\(g^2<2^{27}K\) for positive inward \(W\). For example at
\(K\le2^{-44}\) only the first row of the \(128g\) grid is needed
at either sign.

## A separate choice at the middle node

As an alternative to the flux selection, put
\(\lambda=G_{xx}(0),\ u=QG_{xx}/\lambda,\ v=-Q^{3/2}W/\lambda\).
The order-three quadrant sequence of \((u,v)\) is
\[
         ++,\ -+,\ --,\ +-,\ ++,\ -+,\ --,\ +- .
\]
Indeed \(v_s=10u-3rv/2\) fixes the sign of \(u\) at each node,
and \(G_{xxx}=GW\) gives monotonicity of the curvature between
nodes. Choose the end where \(\lambda G_x\le0\) at the middle
node. At any earlier sample with \(u>0,\ v<0\), the product
\(\lambda G_x\) is strictly increasing up to that node, hence
\(\lambda A<0\). This is the order-three instance of the
[node selection rule](../positive_orders/README.md#1-choosing-the-end-by-the-interior-mode-zero).
An observed \(+,-\) pair could also occur after the third node.
To distinguish them, count zeros using the
[separation and parity bound](../positive_orders/symmetric.md#3-keeping-the-nodal-order).
Consecutive samples of definite \(v\) sign less than \(4/5\)
apart in \(s\) have at most one intervening zero. Start with
\(v>0\) at \(r=32\), since the negative potential up to that cut
prevents a first zero by the same argument for \(Y\).

The flux choice and the middle-node choice can be made independently.
Neither gives the other without a further argument.

## Checks and scope

Run <code>python3 -B research/detached/order_three/reversal.py</code>
from the project directory to verify the rational comparisons in (1), (6) and the square-root bound.
This analytic reduction is outside Lean. It supplies necessary
conditions for the selected presentation. It does not by itself
prove angular regularity.
