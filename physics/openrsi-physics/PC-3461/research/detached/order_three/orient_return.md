# Optional variation tests in the angular cap

These [six additional sections](orient_return.hpp) apply to the positive
inward sign at order three, with \(\lambda<0\). They are independent
of the choice of shooting axis. The [angular barrier](orient_energy.md)
is the only sign test needed here. The formulae are adapted from the
[order-two return argument](../order_two/upper_cone.md).

Write \(b=-r,\ B=b_s=b^2/2+2-6G,\ U=\lambda u,\ V=-\lambda v\).
At the initial cut require
\[
 b\ge 2,\qquad 24G<8+b^2.
\]
These imply \(B>b^2/4>0,\ 9G<1+b^2\), so take \(z=0\)
in the angular barrier. On a match the whole remaining segment has
\(U,V<0\), \(u>0,\ v<0\), and \(2<h=bV/U<6\). This argument does
not require the interval enclosures of the two mode coordinates
to separate from zero.

## Persistence and ratio

Assume \(48A<b^3\) at the cut. While \(B\ge b^2/4\), the equation
\(A_s=-bA/2+U\) keeps \(48A<b^3\). On the boundary
\((B-b^2/4)_s=b^3/8-6A>0\), so \(B\ge b^2/4\) persists.
Consequently
\[
  G\le\min(1,1/3+b^2/24),\qquad G/b\le1/4
\]
using \((b-2)(b-4)\le0\) for \(2\le b\le4\).

For \(b\ge b_0\ge2\) the equation
\[
 h_s/b=3h-10+h(2-(6+h)G)/b^2
\]
gives \(L<h<H\) if \(0<L<10/3<H\) and
\[
 3L-10+2L/b_0^2<0,\qquad
 3H-10-H((6+H)/24+H/(3b_0^2))>0.
\]
Indeed the derivative has opposite signs at these two barriers
and \(h\to10/3\) at the regular axis. The basic choice
\((b_0,L,H)=(2,11/4,19/4)\) needs no size bound on \(U\).

## Variations

Each row of the header specifies \(b_0,a,d,L,H,c_G,c_A,c_U\).
At the cut require \(b\ge b_0,\ |A|\le a,\ |U|\le d\).
Every row has \(48a<b_0^3,\ 2d\le b_0 a\). Put
\(j=V/U,\ m=1/24+1/(3b_0^2)\). The same ratio bounds hold
with the row's constants. Then \(Gj/b\le mH<1\),
so \(U_s=(-b+Gj)U\) decreases \(|U|\), and the equation
for \(A\) preserves \(|A|\le a\).

Use the [fixed-\(b\) variation equations](../order_two/upper_cone.md#variations)
and set
\[
 Z=\max(c_G|\delta G|,c_A|\delta A|,c_U|\delta U|),\qquad
 T=\max(5H/2-10,10-5L/2+mL^2).
\]
One has \(|j_s|\le T\), by monotonicity of \(5h/2-mh^2\)
throughout the ratio interval. In the cited calculation use
\(|A_s|/b\le a/2+d/b_0\) since \(A\) can be positive with negative
\(U\). On \(|\delta j|=Z>0\), upper rates for the three active
terms of \(Z\) and a lower rate for \(|\delta j|\), in units of
\(bZ\) with derivative \(B\,d/db\), are then
\[
 \begin{aligned}
 R_G&=24a/b_0^3+c_G/(c_A b_0),\\
 R_A&=-1/2+24c_A(a/2+d/b_0)/(c_G b_0^2)+c_A/(c_U b_0),\\
 R_U&=-1+mH+c_Ud(H+24)/(c_G b_0^2)+c_U d/4,\\
 R_j&=5/2-2mH-(H^2+24T)/(c_G b_0^3).
 \end{aligned}
\]
The [exact arithmetic check](orient_return.py) verifies
\(R_j>\max(0,R_G,R_A,R_U)\) using the actual binary64 row entries.
A strict violation \(|\delta j|>Z\) therefore persists and gives
growth at least \(R_j b|\delta j|\) toward the right axis.
This contradicts boundedness of a regular variation since
\(\int b\,ds= -\log Q+\mathrm{const}\to\infty\).

The implementation compares \(bv+[L,H]u\) with zero and tests
\(\lvert b\,\delta v+h\,\delta u\rvert>b|u|Z\), with
\(\delta U=\lambda\,\delta u+u\,\delta\lambda\) and the usual
section-time adjustment. The header may be included inside the
sample loop of [middle.cpp](middle.cpp) after the state and its
tangent have been enclosed. For the rational checks run
<code>python3 -B research/detached/order_three/orient_return.py</code>.
These tests alone give no angular coverage theorem.
