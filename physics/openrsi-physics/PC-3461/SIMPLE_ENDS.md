# The two-simple-end problem at zero angular constant

Let \(K\to0\) at a fixed order \(n\). Here we consider ordinary
simple limiting axes with \(L=P/G>0\) in the interior, so \(J=0\).
The [compactness and endpoint results](ADS_COMPONENTS.md) reduce all
limits with comparable slopes to these and the two isolated sectors
with \(L=0\). This note deals with the remaining \(L>0\) limit.
The zero-constant limits are auxiliary boundary problems. Only
positive \(K\) gives regular AdS horizons in this normalization.

Use the cases A, B, C of [the jet table](ADS_ARCS.md#2-what-every-link-must-visit).
At least one axis is C. Put that one on the right and distinguish
the left axis. In A both \(G,P\) start positive, in B only \(G\) does,
and in C both have simple zeros. For a non-affine profile define
\[
 R=Q_x,\qquad d=\tfrac12 Q(\log L)_x,\qquad
 z=Q(L-1)+Rd+d^2,\qquad W=G_{xxx}/G .
\]

**Theorem.** All interior zeros of \(z,d,L-1\) are simple and
each consecutive pair in that list strictly interlaces. The
end values of \(L\) differ from 1. The exact numbers of interior
zeros and the allowed first signs are as follows.

| Ends | \(z\) | \(d\) | \(L-1\) | Sign of \(W\) at the left |
|---|---:|---:|---:|---|
| A to C | \(n\) | \(n+1\) | \(n+2\) | \(\operatorname{sgn}(L_L-1)\) |
| B to C | \(n\) | \(n+1\) | \(n+2\) | negative |
| C to C | \(n-1\) | \(n\) | \(n+1\) | \(\operatorname{sgn}(1-L_L)\) |

In particular C to C is **impossible at order zero**.
At order one C to C must have **positive** sign at the first
axis, without any symmetry hypothesis. Thus among negative-sign
order-one solutions approaching \(K=0\) with comparable slopes,
the only possibilities are the previously classified symmetric
sector with \(L=0\) and the A-to-C or B-to-C cases in either
orientation, allowing the affine limit on A to C.

[Exact symbolic checks](verify_simple_ends.py) accompany the
argument. No numerical continuation is used.

## 1. The relative logarithmic flux and its zeros

Translate \(x\) as in (8) of
[the limit equations](ADS_COMPONENTS.md#2-the-possible-limits), so that
\(Q(\log (GP))_x=2(R-x)/3\). Put \(t=(R-x)/3\),
\(A=Q(\log G)_x=t-d\) and \(Y=G_{xx}\). The equations give
\[
 R_x=6G-2,\quad d_x=1-L,\quad d_{xx}=-2Ld/Q,\quad
 z_x=6Gd,\quad
 H:=\frac{3Q^2}{2G}Y=z+(x-R)d=Q(L-1)+(x+d)d .                 \tag{1}
\]
For the last equality use the energy
\(Q(6G+L-4)=R(A+2t)-A^2+2t A-4t^2\). Another useful form is
\[
             6QG=3Q+t(2R+x)-z .                           \tag{2}
\]
We have \(0<G<1\) in the interior by the maximum test, and \(g<1\)
at a left axis of type A or B. For B with \(g=1\), the flux
\((Q(\log G)_x)_x=2G-2+L\) first increases strictly, by the
positive first derivative of \(L\) and the zero first derivative
of \(G\) at the axis. This would immediately give \(G>1\).

In A and C the limiting \(L\) is positive,
\(d=0\), \(z=0\). The value \(L=1\) there forces \(L=1\)
throughout by the integrated equations for \(\log L,d\). Indeed
on a short segment the sup norm of \(\log L\) would be bounded
by a constant times the segment length times that norm.
Then (1) gives \(Y=0\), excluded. Thus at a left A or C axis,
\(d\) starts with sign \(1-L_L\), and \(z\) has that same sign
just inside. At a left B axis of slope \(k\), \(L=0\),
\(d=k/2\), \(z=3k^2/4\), all by the simple zero of \(L\).
At the right C axis \(z\) has sign opposite to \(d\) just inside.
The real analytic end germs and uniqueness in the interior
preclude any accumulation of zeros.

If \(d=0\) in the interior then \(L\ne1\), by uniqueness, and
\(z=-Qd_x\ne0\) there. Hence there is one zero of \(d\)
in each interval of constant strict sign of \(z\). Indeed there
is at least one by \(z_x=6Gd\) and the end behavior just given,
and its crossing orientation is fixed by the sign of \(z\).
A zero of \(z\) is simple by the same equations. Likewise on
each interval of strict sign of \(d\), the function \(d_x\)
is strictly monotone, with one zero, using \(d_x=1\) at B
and the simple end behavior in A and C. This proves the two
interlacing statements.

## 2. Transfer to the geometric mode

At **every** interior zero of \(H\) one has
\[
                Q H_x=Z d,\qquad Z=3Q-3t(x+d)>0 .             \tag{3}
\]
Indeed (1) gives \(QH_x=3Qd+(x-R)Q(1-L)\). To see the
strict sign, put \(a=x+d\), so \(a+A=(R+2x)/3\). At such
a zero the energy and (1) give
\[
           QL=a A+Z/3,\qquad 6Q(G-1)=6t A-Z .
\]
If \(Z\le0\), then \(ta>0\) by \(Q>0\), and \(a A>0\) by
\(QL>0\). This contradicts \(G<1\) in the second equality.

At a zero of \(d\), one has \(H=z\), with the sign of \(d\)
just **before** that zero. At the first axis, \(H\) starts
with the sign of \(d\) in A and B, and with the opposite sign
in C. At the last axis it ends with the sign of \(d\).
For C this follows from \(x=-2R\) at the axis and (1),
since \(z=o(d)\). In A and B use the left unit-slope jets
\[
    Y_L=2g(1-g)(1-L_L)\quad\text{in A},\qquad
    Y_L=D_0+2g(1-g)>0\quad\text{in B}.
\]
Here \(D_0\) is the positive jet in
[the face parametrization](TAIL_FACES.md).

By (3), on each interval between consecutive zeros of \(d\)
there is exactly one zero of \(H\), and likewise after the last
zero. Before the first zero there is one in C and none in A
or B. Finally \(Y\) has exactly \(n+1\) zeros by
\(Y_x=GW,\ (Q^3 W)_x=-10Q^2Y\). Indeed \(Y\) is strictly
monotone on each sign interval of \(W\) and has weighted
integral zero there, including on intervals meeting the ends.
The endpoint signs follow from \(W_L=-10Y_L/(3k)\) with
left slope \(k\). This proves the table.

## 3. The negative order-one obstruction without reflection

Suppose both ends are C and \(n=1,\ W_L<0\). Then \(z<0\)
throughout, by the table and the left sign. Also \(G''\) has
exactly two zeros, with successive signs \(+,-,+\), by §2.
Write the interval as \([-a,b]\), where the positive slopes
are \(a/2,b/2\). We have \(G(-a)=G(b)=0\).

There is an interior point \(s\) where \(R(s)=s\), since
\(R-x\) starts positive and ends negative. At any such point
(2) gives \(G(s)>1/2\). We will show this is impossible.

Consider the piece from either axis to \(s\), with coordinate
\(y\) running from the axis to \(c\) and mean warp factor
\(\mu\) on that piece. Write \(k\) for its inward slope at
the axis. We claim that if \(G_{yy}\) is initially positive
and has at most one sign change there, then
\[
                             G(s)<2\mu .                       \tag{4}
\]
In fact if \(G(s)\ge2\mu\), subtract the line \(2\mu y/c\).
The difference has zero integral and can change sign only
from negative to positive. To see this, the derivative of
\(yG_y-G\) is \(yG_{yy}\), so \(G/y\) first increases and
then possibly decreases, ending no lower than \(2\mu/c\).
The difference is not identically zero. Its integral against
\(c-y\) is therefore strictly negative. This gives
\[
 Q(s)=kc-c^2+6\int_0^c(c-y)G\,dy
            < kc-c^2+2\mu c^2=0.
\]
For the last identity use
\(k+(6\mu-2)c=Q_y(c)=c-2k\), since \(R(s)=s\) in the
common orientation and the axis position is fixed by its
slope. This proves (4).

If \(s\) is on either outer convex piece, take the corresponding
axis. Convexity gives \(G(s)\ge2\mu\), already impossible.
Otherwise apply (4) from both sides. Since the full mean
is \(1/4\), one of the two means is at most \(1/4\). This
contradicts \(G(s)>1/2\) and completes the exclusion.
