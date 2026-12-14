# Slope and curvature tests at all angular levels

Use the negative-Λ normalization on \([0,1]\), with \(c=1\),
\(a=Q'(0)>0,\ b=-Q'(1)>0,\ d=x(1-x)\). We have \(Q>0\) on
the open interval and \(Q''=6G-2\). These tests use no angular
cutoff. They restrict profiles on any component, including a
hypothetical detached one. They do not settle global connectivity.

## 1. A slope-only exclusion at every order

At order \(n\), every non-affine profile satisfies
\[
                 a+b<1+\frac{7}{3n+10}.
\]
In particular \(a+b\ge17/10\) excludes every non-affine profile
at every positive angular constant. Using the profile gives the
stronger necessary condition
\[
 n+1<\int_0^1 d\left(\frac{16G-2}{Q}-2(Q'/Q)^2\right)_+\,dx.
\]
Indeed \(Y=Q^2 G'''/G\) solves the [mode equation](ORDER_TWO.md#2-the-trial-space-and-its-integrated-matrix)
\(Y''+VY=0\) with the potential in parentheses. On each nodal
interval \(I\) extend \(Y|_I\) by zero. For \(x\in I\),
\[
 |Y(x)|^2\le d(x)\int_I |Y'|^2 .
\]
Apply Cauchy–Schwarz to the derivative against the centered
indicator of \([0,x]\). Equality for nonzero \(Y(x)\) would require
a piecewise linear tent with a corner inside \(I\), impossible
by smoothness. Integrating the mode equation against \(Y\) gives
\(\int_I d V_+>1\), hence the claim by summing.

Only \(a+b>1\) needs further consideration. Put
\(m=\int G=(2-a-b)/6\). The Dirichlet kernel
\(D_x(t)=\min(x,t)(1-\max(x,t))\) is bounded above by \(d(x)\).
Thus \(Q=d-6\int D_x G\ge (a+b-1)d\). Since \(0<G<1\),
\((16G-2)_+\le14G\), whence \(n+1<14m/(a+b-1)\), as required.

## 2. Curvature integral and comparison with the affine cubic

Every regular profile has the exact identity
\[
             I(Q):=\int_0^1 Q(Q'')^2\,dx=\frac{a^3+b^3}{3}.
                                                               \tag{1}
\]
Indeed \((Q^3W)'=-10Q^2G''\) with \(W=G'''/G\) gives
\(\int Q^2 Q''''=0\). Integrate by parts twice and use
\(\int (Q')^2Q''=-(a^3+b^3)/3\).

Let \(A=d[a+(b-a)x]\) be the cubic with the same four boundary
data and let \(u=Q-A\). Define
\[
       B(Q)=\frac{(Q'')^2}4+\frac{Q'Q'''}3+\frac{QQ''''}6
           =(1-3G)^2+2Q'G'+QG'' .
\]
The first variation of \(I\) in a direction vanishing with its
derivative at both ends is \(12\int B(Q)\,\delta Q\).
The cubic itself satisfies (1) since \(A''''=0\). Expanding the
difference exactly and integrating \(2\int u A''u''\) by parts gives
\[
  -12\int B(A)u=\int Q(u'')^2-2\int A''(u')^2 .                 \tag{2}
\]
For \(1/2\le b/a\le2\) the right side is strictly positive on
every non-affine solution, since \(A''\le0\) and \(u\ne0\).

Here is an order-zero consequence. Orient the solution so \(W>0\).
Then
\[
 \begin{aligned}
 \frac1{3-\sqrt3}\le b/a\le2
 &\quad\Longrightarrow\quad G(0)<\frac{1-2a+b}{3},\\
 1\le b/a\le2
 &\quad\Longrightarrow\quad
          \int_0^1 Q<\frac{a+b}{12},\qquad
          \int_0^1 x(1-x)G\,dx>\frac m6 .
 \end{aligned}
\]
In particular these tests exclude a whole range of left-axis
data at all angular levels, including if the regular cap is far
from the homogeneous seed.

To prove this, \(u/d^2\) is strictly increasing. It is the fourth
divided difference of \(Q\) at \(0,0,x,1,1\) by Hermite interpolation,
and \(Q^{(5)}=6GW>0\). Equivalently, its difference between two
interior nodes divided by their separation is the fifth divided
difference with both nodes included, which is positive by repeated
Rolle. Its left limit is \(u''(0)/2\).

Now \(B(A)'=5A'' A'''/6\) and direct polynomial integration gives
\[
           \int_0^1 d^2 B(A)=\frac{2a^2+3ab+2b^2}{210}>0 .
\]
When \(a\le b\le2a\), both \(B(A)\) and \(u/d^2\) are nondecreasing.
Their covariance in weight \(d^2\) is nonnegative by averaging the
product of differences at two points. Thus (2) forces
\(\int u<0\), in particular \(u''(0)<0\). We have
\(\int A=(a+b)/12\) and \(\int Q=1/6-3\int x(1-x)G\,dx\).
When \(b\le a\le(3-\sqrt3)b\), the minimum of \(B(A)\) is
\(B(A)(1)=a^2-6ab+6b^2\ge0\). In this case (2) directly forces
\(u<0\) somewhere, so again \(u''(0)<0\). This is precisely the
stated initial warp inequality. Reflection gives the result for
the opposite orientation.

## 3. A further test on the necessary regular variation

By [the support theorem](INTERIOR_SUPPORT.md#6-an-unconditional-regular-variation-fixing-both-slopes),
a compact detached component requires a nonzero regular variation
fixing the length, slopes and \(K\). At such a profile let
\(p=\delta Q\). Then
\[
                   \int B(Q)p=0.                              \tag{3}
\]
This does not require an integrable variation. Differentiate the
differential identity for \(Q^3W\) to first order and integrate as
in (1). Since the endpoints are fixed double zeros of \(p\), all
the varied boundary contributions vanish. In fact (3) only uses
the length and slopes.

If \(B(Q)>0\) in the open interval, \(p\) must change sign.
It cannot vanish identically by the [scalar reconstruction](SLOPE_INDEX.md#1-a-symmetric-system-from-the-cumulative-densities).
Therefore **both \(\delta G\) at fixed \(x\) and
\(\delta(6G/L)\) at fixed \(v=\int_0^x L\) must have at least
three sign changes**, where \(L=P/G\). For \(\delta G\), use
\(p''=6\delta G\). For the other variation the second primitive
is \(Tp\) in [the slope equations](SLOPE_INDEX.md#1-a-symmetric-system-from-the-cumulative-densities).
It changes sign by the positive multiplier in
[the scalar estimate](SLOPE_INDEX.md#2-a-positive-lower-bound-for-the-scalar-equation)
on each nodal interval of \(p\). Both primitives vanish with
their derivatives at both endpoints. A function with those
boundary conditions and a sign change has a derivative with
at least two changes and a second derivative with at least three,
by applying the mean value theorem between alternating values.

The outstanding obstacle is that (2) is one-sided and (3) is
only a moment constraint. A fifth derivative of fixed sign on
an order-zero profile controls the shape of \(Q-A\), but supplies
no such sign for the fifth derivative of \(p\). These tests
therefore cannot yet rule out the required variation.
