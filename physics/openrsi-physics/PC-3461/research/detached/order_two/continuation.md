# Continuing order two below \(1/64\)

Use ordered axes, \(\Lambda=-1,\ c=1\), and allow every ratio of
endpoint slopes. The [upper theorem](upper.md) gives a circle with
two affine marks at \(1/64\). To continue it to a lower positive level
it suffices to exclude simultaneous failures of the fixed-\(K\)
derivative test from both ends, including at the new lower level.
The [one-end argument](../README.md#only-one-end-needs-to-pass-the-test)
and [transport of the marked circle](upper.md#angular-transport)
give this implication on a closed band.

## Two ranges and two orientations

There are two simple interior zeros of \(W=G_{xxx}/G\). Thus each
non-affine match has one end with positive inward \(W\) and one with
negative inward \(W\). For this part of the proof the sign alone
determines the choice of axis. There is no central-flux assumption.

* For \([1/128,1/64]\) shoot from positive inward \(W\). In case of
  simultaneous failure the [previous enclosure](positive.md) requires
  \(g<1/4\) and membership in a saved interval. In the notation of
  that file the 43,851 lines with \(i<256\) lie in 960 closed
  \((128g,128q)\) squares. For each such square repeat the original
  [upper test](upper.md), including all 56 starting intervals in
  the tilted coordinate and the phase and early return estimates.
  This avoids needing any compatibility between the new tilt and
  the tilt used to save the intervals. Some panels also use the
  [additional section](falling.hpp) proved below.
* For \([1/256,1/128]\) shoot from negative inward \(W\). Start
  with all \(128^2\) squares, since \(0<g,q<1\). The
  [unrestricted solver](neg_high_free.py) drops every flux exclusion
  in the [direct negative-end proof](axis.md#common-exclusions-and-the-direct-derivative).
  The [high initial warp proof](neg_high_free.md) handles \(128g\ge80\).
  For \(128g\le80\) one may also use [additional sections](retreat.hpp).
  These include the two lower bounds for the warp at the opposite
  axis from [the small-level supplement](neg_low.md). Their only
  input about the opposite end is \(g_R<1/4\) under simultaneous
  failure, valid throughout \(0<K\le1/64\). The proof of this input
  in [positive.md](positive.md) is independent of the present tests.

## Comparison while the warp decreases

Use the [return equations](upper_cone.md), in either inward orientation,
\[
 \begin{aligned}
  dx/ds&=\sqrt Q,\quad A=\sqrt QG_x,\quad b=-Q_x/\sqrt Q,\quad
  U=QG_{xx},\quad V=Q^{3/2}W,\\
  G_s&=A,\qquad A_s=-bA/2+U,\qquad B=b_s=b^2/2+2-6G,\\
  U_s&=-bU+GV,\qquad V_s=3bV/2-10U .
 \end{aligned}
\]
At the cut require the last sector of the
[ordered sign sequence](upper.md#keeping-track-of-order-two),
with strict \(u=U/\lambda<0\), where \(\lambda\) is the initial
curvature. Thus \(V\) and \(U\) have the same strict sign up to
the right axis, since \(G_{xxx}\) retains its sign. Set
\(j=V/U,\ h=bj\). At a regular right axis \(h\to10/3\).
The table gives sufficient conditions for a variation test at
a cut with \(b\ge b_0,\ G\le g_c,\ -a\le A\le0,\ |U|\le d\).
The interval code uses slightly stricter decimal guards.

| Sign of \(U\) | \(b_0\) | \(g_c\) | \(a\) | \(d\) | Extra guard | \(G_*\) | \([L,H]\) | \(C\) | \((c_G,c_A,c_U)\) |
|---|---:|---:|---:|---:|---|---:|---|---:|---|
| + | 1.5 | .16 | .12 | .09 | \(V\le.24\) | .25 | [2.5,4] | 12 | (48,48,32) |
| − | 2 | .365 | .61 | .61 | none | .365 | [2.75,4] | 14 | (18,12,6) |
| − | 2.25 | .5 | .18 | .18 | none | .5 | [2.75,4.75] | 20 | (18,12,6) |
| − | 1.5 | .2 | .15 | .1 | none | .2 | [2.5,4] | 12 | (32,24,13) |

**Claim.** On a match the forward segment has \(L<h<H\).
For any regular right variation at fixed \(b\) one has at the cut
\[
 |\delta j|\le Z=\max(c_G|\delta G|,c_A|\delta A|,c_U|\delta U|).
 \tag{1}
\]

### Forward bounds

For \(U<0\) the warp stays decreasing because \(G_{xx}<0\).
Thus \(G\le G_*\) and \(B\ge 6b^2/C>0\) persist immediately.

For \(U>0\) first show \(B>0\) along the whole remaining segment.
While \(A\le0\), the bound on \(G\) at the cut suffices. Once
\(A>0\) it cannot become negative since \(G_{xx}>0\).
Any zero of \(B\) there would have \(B_s=-6A<0\), preventing a
return to \(b\to+\infty\). For \(b\ge9/4\) this positivity gives
\(G<(b^2+4)/12\) and hence \(Gj<b\) by the
[ratio barrier](upper_cone.md#persistence-of-the-cut-estimates).
In particular \(U_s<0\) on that part.

Until a possible first crossing of \(G=1/4\) we have \(B\ge b^2/2\).
The portion below \(b_1=9/4\), when present, lasts at most
\(2/b_0-2/b_1=4/9\). There \(V_s\le3bV/2\), so
\(V/b\le.24 b_1^2/b_0^3=.36\). Thus \(U_s\le b(.09-U)\),
\(U\le.09\) and the positive part of \(A\) is at most
\(.09(4/9)=.04\). On the portion above \(b_1\), monotonicity of
\(U\) gives \(A\le2(.09)/b_1=.08\). This portion lasts at most
\(2/b_1\). Hence the crossing is impossible, since
\[
     .16+.04(4/9)+.08(2/b_1)<.25.
\]
This argument also works if the cut is already above \(b_1\).
Thus \(G\le G_*\) and \(B\ge6b^2/C\) in every row.

The equation
\[
       h_s/b=3h-10+(2-(6+h)G)h/b^2
\]
has negative right side at \(L\) and positive right side at \(H\)
throughout the forward segment, by the displayed bounds. The
terminal limit gives \(L<h<H\). Write \(m=G_*/b_0^2\).
As \(mH<1\), \(|U|\) decreases. Also \(|A|\le a\) persists since
\(2d\le b_0a\).

### Fixed-section variations

Use the [fixed-\(b\) variational equations](upper_cone.md#variations).
For the absolute value of the \(\delta G\) coefficient in the
\(\delta U\) equation, use
\[
 |U|\,|j-6(b-Gj)/B|\le d\max(H,C)/b=dC/b .
\]
The subtraction matters since both terms inside the difference
are nonnegative. Similarly when \(U<0\) one has \(A\le0\) and
\(|A_s|/b\le\max(a/2,d/b_0)\). Let \(D\) denote this maximum
for \(U<0\), or \(a/2+d/b_0\) for \(U>0\). At
\(|\delta j|=Z>0\), the upper rates for active components of
\(Z\), in units of \(bZ\) with derivative \(B\,d/db\), are
\[
 \begin{aligned}
 R_G&=\mathbf 1_{U>0}Ca/b_0^3+c_G/(b_0c_A),\\
 R_A&=-1/2+Cc_A D/(c_G b_0^2)+c_A/(b_0c_U),\\
 R_U&=-1+mH+c_UdC/(c_G b_0^2)+c_UdG_*/b_0 .
 \end{aligned}
\]
Here \(6A/B\le0\) in the negative rows. From
\(j_s=-10+5h/2-Gh^2/b^2\) we have
\(|j_s|\le T=\max(5H/2-10,10-5L/2+mL^2)\), since
\(5/2-2mH>0\). The lower rate for \(|\delta j|\) is
\[
 R_j=5/2-2mH-(H^2+CT)/(b_0^3c_G).
\]
The [exact checks](continuation.py) give
\(R_j>\max(0,R_G,R_A,R_U)\) in each row. A strict violation of
(1) therefore persists and \(|\delta j|\) increases, contradicting
\(\delta j\to0\) for a regular variation. The latter limit follows
from the regular cap expansion at fixed \(b\).

With \(u=U/\lambda,\ v=-V/\lambda\), a match satisfies
\(bv+hu=0\). The code encloses the fixed-\(b\) derivatives by
adding \(\delta r/B\) times the elapsed-time vector field with
\(r=-b\). It uses the physical derivative
\(\delta U=\lambda\delta u+u\delta\lambda\). Excluding zero in
\(bv+[L,H]u\) rejects a match, and a strict inequality
\[
       |b\,\delta v+h\,\delta u|>b|u| Z
\]
uniformly over the interval contradicts (1). This proves the
fixed-angular derivative test by the regular variation argument
in [the upper proof](upper.md#return-and-coverage).

## Coverage and conclusion

The [ascending record](ascending.txt) uses the positive inward end,
and the [descending record](descending.txt) and [high-warp record](neg_high_free.txt)
use the negative inward end. A strict derivative entry certifies that
every match in the box passes the test. The box may be empty.

| Closed band | Starting squares | Terminal boxes | Strict derivatives | Sampled states | Maximum depth |
|---|---:|---:|---:|---:|---:|
| \(1/128\) to \(1/64\) | 960 | 18,606,813 | 4,187,193 | 1,920,738,491 | 33 |
| \(1/256\) to \(1/128\), \(g\le5/8\) | 10,240 | 15,014,663 | 2,007,159 | 1,397,128,441 | 31 |
| \(1/256\) to \(1/128\), \(g\ge5/8\) | 6,144 | 5,143,729 | 664,467 | 474,806,814 | 19 |

For the first row use the phase and early tests of the upper solver.
The modes reg, 31032, 34003, 34012, fall and tiny use respectively
\((.42,12),(.31,32),(.34,3),(.34,12),(.375,4),(.29,96)\) for the step
numerator and the weight of the tilted coordinate in the split rule.
Only fall adds the first row of the variation table. For the second
row the free mode uses the same solver as the third row. The retreat
mode adds the three negative rows of the variation table and the
[opposite warp exclusions](neg_low.md). For a square center
\(g_0<.09375,\ .58<q_0<.8\) it uses \((.30,96)\), elsewhere
\((.39,6)\). Every step numerator is at most .42. The weights affect
only the choice of bisection. Each root uses one of the same 56
closed intervals as in the upper proof.

After the mode field, each row lists the lower and upper mesh
indices of \(g,q\), the number of roots, the number of splits,
the five terminal counts, the maximum depth and the number of sampled
states. The terminal counts are for initial bounds, escape, node
tests (including the opposite warp exclusions), return exclusions
and strict derivatives. Their sum must equal roots plus splits.

Consequently there are no simultaneous failures on either band.
Starting with the marked circle at \(1/64\), transport first to
\(1/128\) and then to \(1/256\). This proves the same two-arc count
for **both ordered signs** at every intervening level. The computation
does not fix the endpoint slope ratio.

From the PC-3461 directory run the following after the upper,
positive and lower-\(q\) checks in the [reproduction guide](README.md).

~~~sh
python3 -B research/detached/order_two/continuation.py --records-only
python3 -B research/detached/order_two/continuation.py --jobs 8
~~~

The first verifies exact inequalities, placement and totals. The
second also builds the interval solvers and replays all three rows.
This is a computer-assisted argument outside Lean.
