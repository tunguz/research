# First-node comparison from the opposite end

Take a non-affine order-two match with \(\Lambda=-1,\ c=1\) and
\(0<K\le1/8192\). Suppose the [central flux rule](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum)
selects the positive inward \(W=G_{xxx}/G\) end. Call it the left
end and measure the global variables
\[
  (G,A,b,U,V)=(G,\sqrt Q G_x,-Q_x/\sqrt Q,QG_{xx},Q^{3/2}W)
\]
from left to right. Let \(*\) be the **first** interior zero of \(W\)
from the left. The hypothesis is
\[
             G_*\ge .82,\qquad b_*\ge1.88,\qquad A_*>0.     \tag{1}
\]

**Computer-assisted result.** There is a cut \(R\) strictly between
the two zeros of \(W\) with
\[
 G_R>.82,\quad 2.35<b_R<2.83,\quad -2<V_R<0,\qquad
 Z_R^\top M_R Z_R<0.                                           \tag{2}
\]
Here \(M\) is the [extended matrix](../positive_orders/limit_cone.md#the-test).
\(Z_R\) is the variation in the global coordinates at fixed \(Q\)
induced by \(\chi=(\delta g,\delta p,\delta D)=(-g,2p,-D)/16\)
at the right axis with unit inward slope. The endpoint slope ratio
is free. The subscript \(R\) denotes an interior cut.

For a left cut \(L\) **before** \(*\) with
\[
 b_L\ge2.35,\quad G_L\ge.65,\quad
 0<A_L\le.17,\quad0<U_L\le.14,\quad V_L>0,
 \qquad Z_L^\top M_L Z_L>0
\]
this proves angular regularity, under (1). Indeed there is exactly
one zero of \(V\) on the segment and its signs there are \(+\), then
\(-\). This is precisely the situation of the
[extended bounds](../positive_orders/positive_end.md#extended-bounds),
whose proof uses only this segment. It requires no sign on \(U_R\).
If the angular differential vanished in both presentations, the
[two-cap rank argument](../positive_orders/positive_end.md#the-same-infinitesimal-field-from-both-ends)
would give a single nonzero variation up to a constant factor.
The [160 strict matrix inequalities](../positive_orders/limit_cone.md#exact-verification)
force the weighted quadratic form to increase from \(L\) to \(R\),
contrary to the two strict signs.

## Necessary tests from the right

For the rest of the proof use the **right inward** coordinate,
\(Q_x(0)=1,\ dx/ds=\sqrt Q\), and
\[
 (G,A,r,U,V)=(G,\sqrt QG_x,Q_x/\sqrt Q,QG_{xx},Q^{3/2}W).
\]
Thus \(r\) is the global \(b\), and \(A,V\) have reversed signs.
Condition (1) now refers to the **second** inward zero of \(V\)
with \(A_*<0\). The signs of \(V\) are \(-,+,-\).
Use the [physical equations and energy](neg_low_reverse.md#initial-domain-at-the-node)
and the notation
\[
 \begin{aligned}
 H&=GP=G(2G(1-G)+rA+U)-A^2,\\
 S&=H_s=2G(A+rU)+G^2V-AU,\qquad T=\log(GH),\\
 a&=A/G,\quad z=S/H,\quad L=P/G,\quad J=K/(GP^2),\\
 r(a+z)-a^2+az-z^2&=6G-4+L+J .
 \end{aligned}                                                \tag{3}
\]
Everywhere \(0<G<1,\ H>0,\ 8GH\le1\). At \(*\), the right side
of the last equation is strictly positive. Since \(r_*>0\) this
forces \(T_s=a+z>0\). By [log concavity](../../../FIXED_AXIS.md#2-locating-the-high-orders)
the same sign holds all the way from the right axis to \(*\).
This gives the effective exclusion \(GS+AH\le0\) whenever a sample
is known to precede \(*\). Also \(r\le-3\) there is impossible as
\(r_s=6G-2-r^2/2\) prevents recovery.

Between the two zeros \(G_{xx}\) increases. At any sample there
with \(U>0\) or \(A<0\), the derivative \(G_x\) must be negative
up to and including \(*\). In the first case it increases towards
a negative value. In the second case it may first decrease and then
increase. Thus \(G\ge.82\) at the sample. Also \(r<1.88,\ r_s<0\)
is impossible as \(r_{ss}=6A-r r_s<0\) at a zero of \(r_s\).
Before the first zero, if \(U<0,A<0\), then \(G_{xx}\) continues
decreasing up to that zero, so the same lower bound on \(G\)
already holds.

The programs recognize the middle interval directly by \(V>0\).
To certify that the second zero has not passed in other situations,
use the angle of \(\sqrt{10}U-iV\). It crosses each axis with
positive velocity, and its derivative is bounded above by
\(\sqrt{10}+5|r|/4\). Starting from the last verified \(V<0\)
before either zero, a total upper bound smaller than \(3.14\)
allows at most one crossing of \(V=0\). A new \(V<0\) in this
budget therefore resets it. Once a positive \(V\) is observed
that reset is disabled. For a step of length \(d\) the code charges
\[
 d\big(3.2+1.25\max(3,r_{\rm start},-r_{\rm finish})\big).
\]
This bounds the entire step because \(r_s<0\) for \(|r|\ge3\).
The start at \(r=32\) is in the initial regular cap by the
[cap comparison](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section).
The second integration below starts before either zero by an
independent ratio estimate.

## The ordinary right-axis sweep

The [right-axis verifier](neg_low_first.cpp) covers \(0\le128g\le123\)
in the usual \(g=G(0),\ w=p+D,\ q=D/w\) coordinates. It uses the
positive initial \(G_{xx}\) series, the [flux exclusions](bridge.md),
the preceding necessary tests, and (2). With positive amplitude
\(\lambda\), its variables satisfy \(U=\lambda u,\ V=-\lambda v\).
For the matrix evaluation it uses the same fixed-\(Q\) correction
and reversal as [the other orientation](bridge.cpp), here at
\(V>0\). In particular the right inward \(V\) is the nonnegative
coefficient of \(C_1\) in the global matrix. The 56 starting
intervals, series order 22 and step numerator .334 are unchanged.
Giving \(q\) a bisection weight equal to the upper bound on
\(|w|\) avoids needless subdivision when \(w\) is tiny.

## Starting instead at the first drop to \(7/8\)

For \(g\ge123/128\) we prove that (1) is impossible. This change
of section avoids the singular corner \(g=1,\ p=D=0\) of the
closed parameter box.

As long as \(G\ge7/8\) from the right axis, \(r\ge\sqrt{13/2}\)
by its equation and initial behavior. Write \(j=-V/U\), initially
positive with limit zero. Then
\[
 j_s=10-5rj/2+Gj^2 .
\]
At \(j=3\) the derivative is at most \(19-15\sqrt{13/2}/2<0\).
At zero it is positive. Thus \(0<j<3\) and \(U>0,\ V<0\) throughout
this prefix. Simultaneous vanishing of \(U,V\) would contradict
uniqueness. Since there are two interior zeros of \(W\), the first
drop to \(G=7/8\) must occur before the first inward zero.
Write \(d\) for its volume distance from
the right axis. The warp is strictly convex and decreasing up to
that drop. Indeed \(G_x=0\) at the drop would force
\(P>2G(1-G)\), contrary to \(8G^2P\le1\).

We have \(Q_{xx}=6G-2\), hence
\(x+13x^2/8\le Q(x)\le x+2x^2\) and \(r^2\ge12G-4\)
on the prefix, the latter by integrating \((Q_x^2)'=(12G-4)Q_x\).
Convexity, \(G_x(0)=p-2g(1-g)\), and the chord through the endpoints
give
\[
 d\ge\frac{g-7/8}{2g(1-g)}\ge\frac8{15},\qquad
 G(x)\le g-(g-7/8)x/d .
\]
Since \(Q_x\) increases, \(\int_0^d xQ_x\,dx\ge dQ(d)/2\).
Integration of the same identity gives at the drop
\[
 13/2\le r^2 \le 6g+5/4+1/Q(d)<8 .
\]
The final inequality follows by splitting at \(g=19/20\), using
the lower endpoint for \(d\) and the upper endpoint in \(6g\).
From \((Q(\log G)_x)'=2G-2+L\ge-1/4\) it follows that
\(A\ge-(7/8)d/(4\sqrt{Q(d)})>-3/16\).

We use the sharper [first crossing estimate](neg_high_drop.md)
\(r<43/16\) at the drop for \(g\ge123/128\) to reduce the size of
the interval cover. The ratio \(h=rj\) has limit \(10/3\) and satisfies
\[
 h_s/r=10-3h+((6+h)G-2)h/r^2 .
\]
At \(h=47/8\) the expression is bounded above by \(-137/3328\)
by replacing \(r^2\) with \(12G-4\) and then \(G\) with \(7/8\).
The fraction decreases with \(G\). For the lower bound put
\(w=r^2-3,\ f=10/3+5/w\). At \(h=f\),
\[
 w^2 r(h-f)_s =
 (10-3f)(w+3)w^2+((6+f)G-2)fw^2+
 10(w+3)(6G-2-(w+3)/2).
\]
This is a quadratic in \(w\) with coefficients affine and increasing
in \(G\), all positive at \(7/8\). The right side of the differential
equation for \(h\) is decreasing as a function of \(h\) below \(47/8\)
since \(6+2(47/8)-2<3(13/2)\). Hence \((h-f)_s>0\) throughout
\(h\le f\), which is impossible starting from zero limiting difference.
Thus \(10/3+5/(r^2-3)<h<47/8\).

For the logarithmic velocities in (3), integrate
\((QT_x)'=6G-4+L+J\ge5/4\). Also
\(R=Q_x-Q(\log H)_x\) has \(R(0)=1,\ R'=2G-J\).
The [integrated estimate](../positive_orders/axis_warp.md#integrated-bound-on-the-two-end-intervals)
\(\int_0^d J\,dx\le1+\int_0^d L\,dx\) applies on any prefix.
Since \(L\le 1/(8G^3)\le64/343\), we obtain
\[
 a+z\ge \tfrac54 d/\sqrt{Q(d)}>5/8,\qquad
 r-z\ge(7/4-64/343)d/\sqrt{Q(d)}>3/4
\]
using \(d^2/Q(d)\ge8/31\). At the drop, (3) gives
\(J\le r^2/4-5/4\le3/4\) since \(a\le0\).

To keep the small-\(P\) terms together, complete the square with
\(t=z-(r+a)/2\). Then
\[
 J=r^2/4+3ra/2-3a^2/4-t^2-5/4-P/G .
\]
In particular \(t^2\le3/4\). The [section verifier](neg_low_first_drop.cpp)
starts in the four coordinates
\[
 r\in[5/2,43/16],\quad A\in[-3/16,0],\quad
 P\in[0,3/16],\quad t\in[-7/8,7/8].
\]
These closed ranges include every possible drop by the preceding
bounds and \(P\le8/49\). At \(G=7/8\) it computes
\[
 U=P-7/32-rA+A^2/G,\qquad
 -V=\big(2(A+rU)-AU/G-Pz\big)/G .
\]
The verifier tests \(0<J,\ GP^2J\le1/8192\) and the preceding
bounds, then propagates the four parameter columns as in the
[reverse-node sweep](neg_low_reverse.md), with step numerator .34.
In particular the fourth column carries the radius of \(t\), and
all tangent radii are zero. The mode amplitude is fixed to one
so the last two propagated variables are \(U,-V\).
It uses only the necessary tests, with no derivative or matrix gate.

## Reproduction

The direct calculation covered 15,744 squares in 2,994,897 terminal
boxes with 29,238 strict matrix tests and 208,792,919 sampled states.
Its maximum depth was 21. The drop calculation excluded the 36 initial
boxes in 567,820 terminal boxes with 45,188,323 sampled states, reaching
depth 31.

The [driver](neg_low_first.py) checks the algebra, the extended
matrix inequalities, the [right-axis cover](neg_low_first.txt)
and the [drop cover](neg_low_first_drop.txt). In the latter, each
initial cell has \(16r\in[i,i+1]\), \(-64A\in[j,j+1]\) with the
whole \(P,t\) box. Counters are cumulative in each run of adjacent
\(j\) cells. Exact bisection retains both endpoints. The maximum
depth and binary64 safety guards abort a run on unresolved boxes.

From the PC-3461 folder run

~~~sh
python3 -B research/detached/order_two/neg_low_first.py --records-only
python3 -B research/detached/order_two/neg_low_first.py --jobs 6
~~~

Only the second command compiles and repeats every integration.
This comparison is outside Lean and needs separate left-hand tests.
