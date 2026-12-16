# Two comparisons for the positive inward orientation

Use the [physical variables](neg_low_reverse.md) for an order-two solution
with positive inward \(W\) at the left axis. Set
\[
 b=-r,\quad B=b_s=b^2/2+2-6G,\quad X=2-b^2/4.
\]
The interval sweep uses divided variables \(U=\lambda u,\ V=-\lambda v\)
with constant \(\lambda<0\). The equations are
\[
 G_s=A,\quad A_s=U-bA/2,\quad
 U_s=GV-bU,\quad V_s=3bV/2-10U .
\]
Where \(U\ne0,\ b>0\) let \(h=bV/U=-bv/u\). Then
\[
 \frac{h_s}{b}=3h-10+\frac{h(2-(6+h)G)}{b^2}.                  \tag{1}
\]

## Earlier entry into the terminal cap

Suppose a sample satisfies \(b\ge\sqrt8\), or
\[
 b\ge b_0,\qquad B\ge kX,\qquad
 (b_0,k)\in\{(2,7/10),(8/5,3/4),(1,1)\}.                     \tag{2}
\]
A stronger version also permits
\[
  (b_0,k)\in\{(1,11/16),(9/8,2/3),(2,5/8)\}.                \tag{2a}
\]
Then at this sample and all later points before the right axis,
\[
 b_s>0,\qquad u<0,\qquad v>0,\qquad 2<h<6 .                   \tag{3}
\]

First, for \(b\ge\sqrt8\) we have \(B>0\) by \(G<1\).
Below this threshold consider a boundary \(B=kX\) in (2).
There
\[
 (B-kX)_s=b(1+k/2)kX-6A .
\]
This is positive when \(A\le0\). For \(A>0\), the
[energy inequality](neg_low_reverse.md#initial-domain-at-the-node)
gives
\[
 \frac{3bA}{2G}< b^2/4+4-6G=(1+k)X,\qquad
 \frac{6A}{b}<\frac{1+k}{3}X\left(1+\frac{2-kX}{4-2X}\right).
\]
The parenthesis is nondecreasing in \(X\) for each listed \(k\).
At \(X=2-b_0^2/4\) the coefficient of \(X\) on the right is
\(187/200,\,791/768,\,1\), respectively. These are strictly less
than \(k(1+k/2)=189/200,\,33/32,\,3/2\). Thus (2) persists while
\(b<\sqrt8\), and \(b\) increases.

For (2a) keep the quadratic term in the energy inequality. At a
downward contact with \(B=kX\), put \(d=6G=6-(2+k)X\) and
\(c_0=k(1+k/2)\). Then \(6A\ge bc_0 X\), so
\(a=A/G\ge bc_0 X/d>0\) and
\[
 (1+k)X > 3ba/2+3a^2/4 .
\]
On inserting the lower bound on \(a\), this would give
\(3(2-X)c_0(2d+c_0 X)-(1+k)d^2<0\). But this expression is,
in the order of (2a),
\[
 \frac{3(12943X^2-306590X+503808)}{262144},\qquad
 \frac{4(27-16X)}{27},\qquad
 \frac{9(1024-266X-539X^2)}{16384}.
\]
Each decreases on \(0\le X\le2-b_0^2/4\) and is strictly positive
at the upper endpoint, respectively \(7/4,431/256,1\).
Thus every one of these six tests gives \(B\ge 5X/8\) through the
rest of \(X\ge0\).

On the right the signs are \(U,V>0\) since \(V\) has two simple
interior zeros and a regular axis has
\(Q_x W=-10G_{xx}/3\) there. Hence \(h\to10/3\).
At \(h=2\) the right side of (1) is
\(-4+(4-16G)/b^2<0\). At \(h=6\) it is
\[
 2+\frac{12(B-1)}{b^2}
 \ \ge\ \frac18+\frac{3}{b^2}
 \ \ge\ \frac12
\]
for \(1\le b\le\sqrt8\), and is \(8+(12-72G)/b^2>8-60/b^2\ge1/2\)
for \(b\ge\sqrt8\). These strict signs keep \(2<h<6\) backwards.
A first zero of \(U\) in this backward continuation would force \(V=0\)
as well, impossible by uniqueness of the homogeneous two-dimensional
system. This proves (3).

Consequently any of \(u\ge0,\ v\le0,\ bv+6u>0,\ bv+2u<0\) rules
out a match under the entry hypothesis. One may also exclude a sample
there if a separate phase estimate allows at most one preceding zero
of \(v\), since (3) precludes any more. For that argument the sign
\(u<0\) follows directly from (3), even if the interval for \(u\)
straddles zero. The code uses \(b>2.83\)
as a sufficient test for \(b\ge\sqrt8\). Its strict floating comparison
with \(1.6\) also implies the exact lower bound \(8/5\).

## Between the two zeros

Suppose \(A<0,\ u>0,\ v<0,\ b>0,\ B>0\) at a sample.
For any \(z>10/3\), an order-two match is impossible if both
\[
 bv+zu<0,\qquad (3z-10)b^2+z(2-(6+z)G)>0                    \tag{4}
\]
hold. Indeed \(U,V<0\) at the sample and \(V<0\) until the required
second zero of \(V\). The equations of \(U,A\) keep both strictly
negative up to and including that zero. Hence \(G\) decreases and
\(B_s=bB-6A>0\) keeps \(B,b\) increasing. The second inequality in
(4) persists and makes \(h_s>0\) at \(h=z\) by (1). The first gives
\(h>z\) initially, contradicting \(h=0\) at the second zero.

The tests in (4) use only the dyadic values
\(4,17/4,9/2,19/4,5,11/2,6,13/2,7\). Both comparisons in this note
are independent of the angular interval and of any flux choice.
