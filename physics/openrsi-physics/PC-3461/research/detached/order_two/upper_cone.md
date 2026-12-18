# A return test starting at \(b=2\)

This is the optional early test in [upper.cpp](upper.cpp) for
[order two](upper.md). At the cut the last zero of \(W\) must
have passed and \(W>0\) must hold up to the right axis. Write
\(dx/ds=\sqrt Q\) and
\[
  A=\sqrt Q G_x,\quad b=-Q_x/\sqrt Q,\quad U=QG_{xx},\quad
  V=Q^{3/2}W,\quad B=b_s=b^2/2+2-6G .
\]
We require \(A,U>0\) and \(B\ge b^2/4\) at the cut. Set
\(j=V/U,\ h=bj\). All variations below are taken at fixed \(b\).

**Claim.** Use either row whose first four conditions hold at the cut.

| Row | \(b\ge b_0\) | \(A\le a\) | \(U\le d\) | \(V\) | \([L,H]\) | \((c_G,c_A,c_U)\) |
|---|---:|---:|---:|---|---|---|
| Large | 9/4 | .23 | .23 | unrestricted | [23/8,9/2] | (36,32,14) |
| Small | 2 | .15 | .14 | \(\le .55\) | [11/4,19/4] | (60,54,25) |

Then \(h\in[L,H]\) and every regular right variation satisfies
\[
 |\delta j|\le Z=\max\{c_G|\delta G|,c_A|\delta A|,c_U|\delta U|\}.
 \tag{1}
\]
The implementation uses slightly tighter input guards.

## Persistence of the cut estimates

Use the [polynomial equations](../zero_slope_cone.md#2-forward-bounds-to-the-axis)
\[
 G_s=A,\quad A_s=-bA/2+U,\quad U_s=-bU+GV,\quad
 V_s=3bV/2-10U,\quad j_s=-10+5bj/2-Gj^2 .
\]
Both \(G_x,G_{xx}\) remain positive since \(G_{xxx}=GW>0\).
At a zero of \(B\) one has \(B_s=-6A<0\), so \(B>0\) throughout
by the required divergence \(b\to+\infty\).

For \(b\ge 9/4\), the [ratio barrier](../zero_cone.md#forward-bounds-on-the-matched-solution)
gives \(j<3,\ Gj<b\), hence \(U_s<0\). Indeed at
\(j=12b/(b^2+4)\) up to \(b=\sqrt8\), use \(12G<b^2+4\) to get
\(j_s>-10+18b^2/(b^2+4)>0\). Beyond \(\sqrt8\) use the constant
barrier \(\sqrt8\). The barriers join, do not increase and lie
above the terminal value zero. This argument needs no size bounds
on \(A,U\). In the large row, \(A\le .23\) now persists by
\(A_s=-bA/2+U\). On the boundary \(B=b^2/4\),
\[
                (B-b^2/4)_s=b^3/8-6A>0.
\]
This proves the required persistence in the large row.

For the small row with \(2\le b<9/4\), work up to \(9/4\) or the
first loss of \(B\ge b^2/4\). The duration is at most
\(4(1/2-4/9)=2/9\). Here \(G\le1/3+b^2/24<.545\).
Since \(V_s\le 3bV/2\), integrating with \(ds\le 4\, db/b^2\)
gives \(V\le.55(9/8)^6<1.12\). Thus
\[
 U\le .14+(.545\cdot1.12/2-.14)(1-e^{-4/9})<.21,
 \qquad A\le .15+(.21-.15)2/9<1/6 .
\]
For the first estimate use the cubic Taylor lower bound for
\(e^{-4/9}\), and for the second use \(A_s\le.21-A\).
This makes the boundary derivative above strictly positive, so
the estimates reach \(9/4\). From there the large row applies.

In both rows, therefore, \(G\le\min(1,1/3+b^2/24)\) for all
remaining times. In particular \(G/b\le 1/4\) by considering
\(2\le b\le4\) and \(b\ge4\). Write \(m=1/24+1/(3b_0^2)\).
The evolution
\[
 h_s/b=3h-10+\{2h-(6+h)Gh\}/b^2
\]
is negative at \(L\) and positive at \(H\). Indeed the bounds are
\(3L-10+2L/b_0^2<0\) and
\(3H-10-H((6+H)/24+H/(3b_0^2))>0\), respectively.
As \(h\to10/3\) at a regular right axis, this proves the stated
interval. Thus \(Gj/b\le mH<1\) everywhere. This recovers the
original small-row bounds \(U\le.14,\ A\le.15\) by monotonicity
of \(U\) and the sign of \(A_s\) at \(.15\).

## Variations

Differentiate the equations for \(d/db\) and multiply by \(B\).
Primes on variations mean \(B\,d/db\) on the reference profile.
Then
\[
\begin{aligned}
 (\delta G)' &=\delta A+6A\delta G/B,\\
 (\delta A)' &=-b\delta A/2+\delta U+6 A_s\delta G/B,\\
 (\delta U)' &=(-b+Gj)\delta U+UG\delta j+
                 U\big(j+6(-b+Gj)/B\big)\delta G,\\
 (\delta j)' &=(5b/2-2Gj)\delta j+(-j^2+6j_s/B)\delta G .
\end{aligned}
\]
Use
\[
 T=\max\{5H/2-10,\ 10-5L/2+mL^2\}.
\]
Then \(|j_s|\le T\), since \(5h/2-mh^2\) is increasing on
\([L,H]\). At \(|\delta j|=Z>0\) the first three weighted
absolute derivatives from above, divided by \(b Z\), are bounded by
\[
\begin{aligned}
 R_G&=24a/b_0^3+c_G/(b_0 c_A),\\
 R_A&=-1/2+24c_A\max(a/2,d/b_0)/(c_G b_0^2)+c_A/(b_0c_U),\\
 R_U&=-1+mH+c_U d(H+24)/(c_G b_0^2)+c_U d/4 .
\end{aligned}
\]
Each bound is used only for an active coordinate of the maximum.
The corresponding lower derivative bound for \(|\delta j|\)
is
\[
 R_j=5/2-2mH-(H^2+24T)/(c_G b_0^3).
\]
In both rows \(R_j>1.05>\max(R_G,R_A,R_U)\). In fact the same lower
bound holds relative to \(b|\delta j|\) for \(|\delta j|>Z\).
A strict violation of (1) therefore persists, forcing divergence
since \(\int b\,ds=-\log Q+\mathrm{const}\to+\infty\).
A regular right variation instead has bounded \(\delta j\) by
the cap series at \(b^{-2}=0\).

In the divided variables \(j=-v/u\). Thus the test is the strict
inequality \(|b\delta v+h\delta u|>b|u|Z\). To pass from elapsed
time to fixed \(b\) the code adds \((\delta r/B)\,d/ds\) to each
variation, with \(r=-b\). The variation of the physical \(U\) is
\(\lambda\delta u+u\delta\lambda\). The code can reject a shot
at this cut if the necessary interval condition on \(h\) fails.
If no test succeeds it continues with the ordinary return test.

The rational comparisons are checked in [upper.py](upper.py).
