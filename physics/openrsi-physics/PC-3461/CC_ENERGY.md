# Angular energy at both axes and a smaller unresolved C–C rectangle

Work at \(K=0\) on the non-affine C–C locus. As in the
[minimizing endpoint theorem](CC_MINIMUM.md), let
\(\lambda_i\) be the endpoint values of \(L=P/G\),
\(f_i=\min(\lambda_i,1/\lambda_i)\) and \(f=\min(f_L,f_R)\).
In particular \(0<f<1\).

**Theorem.** At every order and sign, if \(f\le255/256\), every
endpoint attaining \(f\) gives regular local coordinates \((f_i,K)\).
Each such match is transverse and lies on the component with two
unbounded log-slope ends. Every sufficiently nearby positive profile
is regular for projection to \(K\) and attached to Kerr at its own level.
A compact C–C component, a nontransverse C–C point, or a C–C limit
of detached profiles at a fixed order must satisfy
\[
                255/256<\lambda_L,\lambda_R<256/255.
\]
This reduces the width left in the \(f\) coordinate by a factor of
20 from the [previous result](CC_MINIMUM_EXTENSION.md). It does
not exclude all C–C limits or components confined to positive levels.

The [two-sided zero count](CC_TWELVE_ZEROS.md) and
[radial extension](CC_ORDER_ELEVEN.md) subsequently settle the
C–C problem through order eleven and extend the all-order radial
interval to \(511/512\).

At order seven the [fixed-order bound](#3-an-explicit-distance-from-the-affine-corner-at-fixed-order)
excludes \(f\ge8999/9000\) as well.

For a fixed allowed order and sign let \(M\) be the maximum of \(f\)
on the two-ended component. At each \(0<c\le255/256\) the count on
the entire signed locus at \(f=c\) is two for \(c<M\), one for
\(c=M\), and zero for \(c>M\). This counts matches at a prescribed
endpoint value, distinct from counting branches at positive \(K\).

## 1. A bound on the entire profile

Use [proper time](CC_MIDDLE_BOUNDS.md#1-equations-and-orientation)
\(dt=\sqrt{2/Q}\,dx\). Write \(q=\sqrt Q,\ R=(\log q)_t,\ a=L-1\),
\(H=(\log L)_t,\ p=(\log(G^3L))_t,\ Z=(p^2+pH+H^2)/3\).
The equations we need are
\[
 \begin{aligned}
 R_t&=(3G-1)/2-R^2=(1-a)/4-R^2+Rp-Z/2,\\
 6G&=3-a+4Rp-2Z,\qquad 3G_t/G=p-H,\\
 p_t&=Rp-Z,\qquad H_t=-a-RH.
 \end{aligned}
\]
Define \(E=H^2+2(a-\log(1+a))\). Differentiation and integration give
\[
 E_t=-2RH^2,\qquad H^2+a^2/\max(1,L)\le E\le H^2+a^2/\min(1,L).
\]

**Uniform estimate.** For every integer \(236\le i\le255\),
\[
        f\ge i/256 \quad\Longrightarrow\quad E<(256-i)/160
        \quad\text{everywhere}.                                      \tag{1}
\]
In particular the unresolved rectangle has \(E<1/160\),
\(|H|<.08\) and \(|L-1|<.083\). The last conclusion follows
from \(.083^2/1.083>1/160\) and monotonicity on the positive side.

At either axis \(H=0\) in the limit. The upper bound on \(E\)
there is \(((256-i)/i)^2<(256-i)/160\), using the formula on
each side of \(L=1\). An interior maximum must have \(R=0\).
Indeed \(H\) cannot vanish identically on any open interval
by non-affinity, so the energy is strictly monotone wherever
\(R\) has a fixed strict sign. At a proposed maximum, orient
the profile so \(p\ge0\) there. Then \(p\ge0\) all the way from
the starting axis since \((p/q)_t=-Z/q\).

The [energy sweep](cc_energy.cpp) covers both types of starting
axis, for each \(236\le j\le255\) with
\(j/256\le f_L\le(j+1)/256\). For \(f\ge i/256\) one can choose
\(j\ge i\). With \(p_0,D\) the axis jets and \(\lambda_L=D/(2p_0)\)
the two boxes have the following data. Here
\(\theta\in[j/d,(j+1)/d]\).

| Pair | \((p_0,D)\) | \(d\) | \(f_L\) | \(r\) |
|---|---|---:|---|---|
| 4 | \((r,r\theta)\) | 128 | \(\theta/2\) | \([0,8]\) |
| 5 | \((r\theta,r)\) | 512 | \(2\theta\) | \([0,64]\) |

The jet inequality \(3p_0/16+D/48\le1\) allows the exclusions
\(r\ge5.34,48.01\), respectively. In unit inward slope distance
\(y\), the series cut has \(0<y\le1/2\). Before and through it,
\(Q_y=1-2y+6\int_0^y G>0\) for \(y>0\), so no maximum was missed.
Both pairs use the \(a=L-1\) coordinate. The proper-time advance,
splitting and earlier exclusions are those of the
[middle calculation](CC_MIDDLE_BOUNDS.md). A strict negative upper
bound on \(p\) ends this orientation. The other stops and the tests
between samples are given below. Put \(b_j=6(256-j)/1024\).

* If \(R>1/4,\ p<1/2,\ |a|,|H|<.15\), the
  [first invariant estimate](CC_MIDDLE_BOUNDS.md#2-two-tests-covering-arbitrarily-long-segments)
  keeps \(R\ge1/4\) until the end of the nonnegative \(p\) segment.
* If \(p<.00585,\ |a|,|H|<1/16\), additionally require the interval
  upper bound on \(H^2+a^2/\min(1,L)+8p\) to be below \(b_j\).
  The second invariant estimate in the same proof starts with
  \(E+8p<1/16\). While \(R\le0\) one has \(R\ge-1\), so
  \((E+8p)_t\le0\) by \(Z\ge H^2/4\). In \(0\le R\le1/4\)
  the energy decreases and \(R_t>1/32\) until arrival at \(1/4\)
  or the end of the segment, since \(p\le.0059\exp(2)<1/2\).
  The first invariant region then applies. Every zero of \(R\)
  still to be considered has \(E<b_j\).

For a remaining step from \(u\) of length at most \(1/4\), let
\(\tau\) be any zero of \(R\) on the step. Since \(G<1\), \(R_t\le1\),
so \(R(t)\ge-(\tau-t)\) for \(u\le t\le\tau\). Also \(R(u)\le1/4\).
A descent from \(1/4\) to zero within \([0,1/4]\) would require
time at least \(4/9\) by \(R_t\ge-1/2-R^2\). Thus every possible
step containing a zero has \(R(u)\in[-1/4,1/4]\). On each such
box the code requires \(L\ge1/2\) and certifies \(E(u)\le b_j\).
Using \(H^2\le E\) gives
\[
 E(\tau)\le E(u)\exp((\tau-u)^2)
       \le b_j e^{1/16}< (16/15)b_j=(256-j)/160 .
\]
Here \(e^x<1/(1-x)\) for \(0<x<1\). The estimate includes a zero
at the final sample of a step. This proves (1) from the 40 successful
sectors. Crucially this sweep needs no derivative of the shooting map.

## 2. The shape of the central portion

For \(f\ge252/256\) we have \(E<1/40,\ |a|<.18,\ |H|<.16\).
Then \(G=1/3\) has exactly two crossings. Between them \(|R|<3/5\),
and \(Q\) has exactly three interior critical points, all simple,
two maxima separated by a minimum. In the whole interior,
\[
       R>3/5\ \Longrightarrow\ p>1,\qquad
       R<-3/5\ \Longrightarrow\ p<-1.                              \tag{2}
\]

Indeed \(p/q\) decreases strictly since \(Z\ge0\) and \(H\)
cannot vanish on an interval. The positive function \(G^3L\)
vanishes at both ends, so \(p\) has one zero. On its nonnegative
side \(R\ge-1\), by the [necessary inequality](SIMPLE_RAYS.md#3-earlier-exclusions)
\(6R^2-pR-RH/2\le9/2\) for \(R<-1\). For \(0\le p\le.16\),
\[
             6G\ge3-.18-4(.16)-2(.16)^2>2 .
\]
Thus wherever \(G\le1/3\) on this side, \(p>.16\) and \(G_t>0\).
At \(p=0\) the value of \(G\) exceeds \(1/3\). Reflection proves
the two-crossing assertion since \(G\) vanishes at the axes.

On the closed middle portion, suppose \(R,p\ge0\) at a point.
Then these signs persist from there to \(p=0\), using
\(Q_{xx}=6G-2\ge0\) and the sign of \(R\). In fact \(p<.1\)
at the starting point. Otherwise start again at the last \(p=.1\)
before the zero. From there \(Z\le(.01+.016+.025)/3=.017\),
so \(p_t\ge-.017\). While \(R\le1/4\) we have
\(R_t\ge(1-.18)/4-1/16-.017/2>1/8\). Within two time units
\(R\) reaches or exceeds \(1/4\) and cannot descend through it,
with \(p\) still at least .066. But for \(.06\le p\le.1\) there,
\[
             p_t\ge(1/4-.26/3)p-.025/3>0.
\]
This contradicts arrival at \(p=0\).

The left crossing of \(G=1/3\) therefore has \(R<0\), since there
\(p>.16\). The right one has \(R>0\) by reflection. The signs of
\(Q_{xx}\) are successively negative, positive and negative and
\(Q_x\) points inward at the axes. This proves the critical point
count. At \(R=.6\) in the middle, \(p<.1\) even if \(p\) is
negative, giving \(R_t\le1.18/4-.36+.06<0\). This precludes
an upward crossing. Reflection gives the other bound. Hence
\(R>.6\) can occur only on the left outer portion, where \(p\ge0\).
If \(p\le1\) there we would have
\(6G\ge3-.18-2(1+.16+.025)/3>2\). This proves (2).

A stronger bound near the middle minimum is
\[
            |p|< E\qquad (G\ge1/3,\ Rp\ge0).                       \tag{3}
\]
In particular \(|p|<1/160\) at the middle minimum in the remaining
rectangle. To prove (3), orient so \(p,R\ge0\), which persists up
to \(p=0\). The energy is strictly positive by uniqueness for
the \(a,H\) system. Set
\[
 b(R)=\begin{cases}1-2R+2R^2&0\le R\le1/3,\\
                   5/9&R\ge1/3,\end{cases}\qquad D=p-b(R)E.
\]
At any zero of \(D\), \(p=bE\le.025\). Hence
\(Z\le(.025^2+.025\cdot.16+.025)/3<.01\),
\(R_t>.2-R^2\), and \(Z\le.062p+H^2/3\). We obtain
\[
 D_t\ge (R-.062)bE-b'R_t E+(2bR-1/3)H^2 .
\]
If \(2bR\ge1/3\), then \(R\ge1/6\), and the right side is
positive since \(b'\le0\) where \(R_t>0\) and \(b'=0\) elsewhere.
Otherwise \(R<1/3\). Using \(H^2\le E\) gives
\[
 \begin{aligned}
 D_t/E&\ge (3R-.062)b+(2-4R)(.2-R^2)-1/3\\
      &=.4-.062-1/3+R(2.324-8.124R+10R^2)>0.
 \end{aligned}
\]
The quadratic has negative discriminant. Both one-sided derivatives
are positive at a zero at the join. Since \(D<0\) at \(p=0\), no
earlier point can have \(D\ge0\). This proves (3) by reflection.

## 3. An explicit distance from the affine corner at fixed order

For every C–C match of order \(n\) we have
\[
       1-f\ \ge\ \min\{1/256,\ .61\exp[-1.075(n+1)]\}.             \tag{4}
\]
In particular **there are no order-seven matches with**
\(f\ge8999/9000\). Thus at order seven the part left by this argument alone
is contained in
\(255/256<f<8999/9000\). The exponent in (4) is weaker than
the [large-order asymptotic](CC_BALANCED.md), but its constants
and order range are explicit.

Assume \(f\ge255/256\), using (1) with \(i=255\). On each side
start time at the middle minimum of \(Q\), increasing towards the
adjacent maximum, so \(R\ge0\). Write \(T_i\) for the elapsed time
and \(E_0\) for the energy at the minimum. We have \(E\le E_0\).
On the middle portion (3) gives \(p\le E\) even when \(p\) is
negative. After crossing \(G=1/3\), \(p<0\). Consequently
\[
       R_t\le .2745-R^2,\qquad 0\le R<\sqrt{.275}<.525 .
\]
Indeed on the central portion \(R<.6\) by §2, so the terms
\((1-a)/4+Rp\) sum to at most \(1.083/4+.6/160=.2745\).
On the outer portion \(Rp\le0\). This rules out a first
arrival at \(\sqrt{.275}\) anywhere before the maximum.

**Time bound.** In a single orientation between the two maxima,
\(|R|<.525\) and the same upper bound on \(R_t\) holds, since
reflection preserves that derivative. Use the
[corrected angle](CC_ORDER_SIX.md#2-correcting-the-angular-increment)
with \(h=\sqrt q H,\ \omega=.99,\ \phi=\arg(h_t+i\omega h)\).
Since \(h_{tt}+(L-R^2/4+R_t/2)h=0\), the continuous lift satisfies
\[
 (\phi-R/(2\omega))_t\ge
 \min\{\omega-R_t/(2\omega), (L-R^2/4)/\omega\}>.85 .
\]
Both endpoint corrections vanish. An increase of \((n+1)\pi\)
or more in \(\phi\) would require at least \(n+1\) distinct
zeros of \(H\) between the maxima, counting the maxima themselves.
There are only \(n\) in the whole interior by
[interlacing](SIMPLE_ENDS.md), since \(d\) is a positive
multiple of \(H\). It follows that the shorter time satisfies
\[
               T=\min_i T_i < (n+1)\pi/1.7 .
\]

**Energy needed to reach the maximum.** On this shorter half,
at time \(T\) we have \(R=0,\ 6G<2,\ p<0\). Thus \(u=-p>1\),
since otherwise \(6G\ge3-.083-2(1+.08+1/160)/3>2\).
Start at time zero if \(p(0)\le0\), or at the intervening zero
of \(p\) otherwise. On the remaining segment \(u\ge0\), with
starting value at most \(E_0\) by (3). Then
\[
 u_t=Ru+Z\le .552u+u^2/3+E_0/3 .
\]
For \(v=u+.61E_0\) we get \(v_t\le .552v+v^2/3\).
Consequently \(w=v/(1+v/(3\cdot.552))\) satisfies \(w_t\le.552w\).
Its starting value is at most \(1.61E_0\) and its final value
exceeds \(1/(1+1/(3\cdot.552))\). Hence
\[
                  E_0>.38\exp(-.552T).
\]

**Energy transmitted to the axis.** To bound the loss more
closely than \(E_t\ge-2RE\), introduce \(F=E+RaH\) on \([0,T]\).
By integrating \(-2s^2/(1+s)\) from 0 to \(a\) and using
\(|a|<.083\), we have
\[
 |2(a-\log(1+a))-a^2|\le.061a^2,\qquad E\ge.939a^2+H^2.
\]
Thus \(F\ge(2\sqrt{.939}-.525)|aH|\), with \(F>0\) also when
\(aH=0\). In particular \(|aH|\le.71F\). Differentiate to get
\[
 F_t=-RF+R_taH+R[2(a-\log(1+a))-a^2+aH^2].
\]
The bracket has absolute value at most \(.083E\le.115F\).
Since \(R\) starts and ends at zero,
\[
 \int_0^T|R_t|\,dt=2\int_0^T\max(R_t,0)\,dt
                   \le2\int_0^T(.275-R^2)\,dt .
\]
Now \(1.115R+1.42(.275-R^2)<.61\) by completing the square.
Integrating the logarithmic derivative and again using the two
zero endpoint values of \(R\) proves \(E(T)\ge E_0 e^{-.61T}\).
From that maximum of \(Q\) to the axis, \(R<0\), so the energy
can only increase. On arrival, the endpoint bound therefore gives
\[
        ((1-f)/f)^2\ge E_{\rm axis}>.38\exp(-1.162T).
\]
Using \(f\ge255/256\) and the time bound gives the strict
exponential inequality in this range, proving (4).
For \(n=7\) the last rational comparison uses
\(e^{8.6}<(1-8.6/8192)^{-8192}<.61\cdot9000\).

## 4. Testing the radial derivative

The [derivative sweep](cc_confined.cpp) now orients the minimizing
endpoint first. In sector \(236\le i\le254\) the other endpoint
also satisfies \(f_R\ge i/256\). In addition to the
[earlier all-order tests](CC_MINIMUM.md#2-two-sheared-rectangles-and-the-long-passage)
we may reject a box at any sample if the interval lower bound on
\(H^2+a^2/\max(1,L)\) exceeds the upper-rounded \((256-i)/160\).
Sector 254 also uses (2), with weaker thresholds .60001 and .5.
The code selects this sector by the upper bound being at most .013.

The rows with \(i\le252\) use the angular intervals of §1. Sector 253 uses
eight equal parts and sector 254 uses sixteen. For \(m\) parts
the index is \(mi+s,\ 0\le s<m\), with denominator \(md\).
The shear slope remains bounded by 8 and the displacement by
\(8/256\). The changes to subdivision preference affect only the
order of testing. The transverse derivative, terminal chart and
gates are as in [the first sweep](CC_MINIMUM.md). The two coarse
probes at 253 exhausted their budgets. All subintervals were tested
afresh. No unsuccessful probe contributes to the proof.

All 82 rows pass. Together with the previous sectors this proves
regularity through \(255/256\). The [descent and counting argument](CC_MINIMUM.md#3-reaching-the-outer-charts)
now applies with that cutoff, including both endpoints at a tie.
There is no assumption on the number of oscillations. The final
sector \(255/256<f<1\) has the restrictions in §§1–3. The
radial derivative sweep does not cover it.

## 5. Replay and scope

Run with assertions enabled and SymPy available.

~~~sh
python3 -B cc_energy.py
python3 -B cc_energy.py --replay --jobs 6
~~~

The first command checks source digests, rational margins, coverage
and stored logs including the earlier angular intervals. The second
also recompiles both new sweeps and compares every row. See
[the arithmetic assumptions](SIMPLE_RAYS.md#7-arithmetic-and-replay)
for strict IEEE binary64, gradual underflow and the validated
enclosures. The proof depends on the previous axis, advance and
terminal estimates. The interval arithmetic and these new analytic
arguments are outside Lean.

| Sweep | Rows | Trial steps |
|---|---:|---:|
| [Energy](cc_energy_replay.txt) | 40 | 5,955,333 |
| [Radial derivative](cc_confined_replay.txt) | 82 | 172,466,587 |

The columns after pair and index are boxes visited, boxes propagated,
analytic stops or terminal transfers in successful propagations, and
trial steps. The trial-step totals include probes subsequently subdivided.
