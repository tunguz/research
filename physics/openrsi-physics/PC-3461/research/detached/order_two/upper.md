# The upper angular region at order two

Use the normalized negative cosmological constant, \(c=1\) and
ordered axes. The angular level is \(K>0\). At order two the
mode \(W=G_{xxx}/G\) has exactly two interior zeros. The sign of
a profile is the sign of its inward \(W\) at the first axis.

**Computer-assisted theorem.** At
\[
 \frac1{64}\le K<K_2=\frac{197641728}{4750104241}
\]
there is one open arc of each sign. Both arcs end at the two
Kerr resonances at that same level. Completing by those two
profiles gives one circle. No detached component meets this band.
There are no non-affine order-two profiles for \(K\ge K_2\).
The endpoint slope ratio is free.

The previous [order-two disk theorem](../../../TWO_MOMENT.md)
covered the upper region starting at
\(L'_2=332173981728/7984925229121\). Its prescribed-slope conclusions
retain that cutoff. These new angular calculations are outside Lean.

## One sign suffices

At a shooting end use unit inward slope, \(g=G(0),\ p=P(0)\), and
\[
 D=K/(2gp),\quad w=p+D,\quad q=D/w,\quad
 \lambda=G_{xx}(0)=D-2(1-g)(p-g).
\]
Inward \(W\) has sign opposite to \(\lambda\) by the
[regular jet](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets).
The zeros of \(W\) are simple by uniqueness for the mode pair.
In a single increasing coordinate \(W\) thus has the same sign
at both axes. Reversing the inward direction changes that sign.
Exactly one presentation of every non-affine match has
\(\lambda<0\), and we shoot from this end. In particular
\(p>g,\ D<2p\), so \(q<2/3\). The
[energy bound](../../../FIXED_AXIS.md#2-locating-the-high-orders)
\(8g^2p\le1\) gives \(g<1/2\). The jet estimate
\(g/2+3p/16+D/48\le1\) gives \(0<w<48\).

Use the [divided shot](../../../UNIFORM_SHOT.md)
\(F=I-3\). A single direction with \(dK=0,\ dF\ne0\) at the
chosen presentation suffices by [analytic reversal](../README.md#only-one-end-needs-to-pass-the-test).
Take
\[
 \dot g=\alpha g(1-g),\quad\dot q=\gamma q(1-q),\qquad
 \dot w=-\tfrac12 w[(1-g)\alpha+(1-2q)\gamma] .
\]
This annihilates \(K=2gq(1-q)w^2\) exactly for any constants.
On each starting square with center \((g_0,q_0)\) the code takes
the binary values of \((g_0-12/41)/4,(q_0-17/58)/4\). These
targets are the homogeneous \((g,q)\), since \(p=2g(1-g)\)
and \(D=p(1-2g)\) there.

## Keeping track of order two

Use \(dx/ds=\sqrt Q\) and
\[
 A=\sqrt Q G_x,\quad r=Q_x/\sqrt Q,\quad
 u=QG_{xx}/\lambda,\quad v=-Q^{3/2}W/\lambda .
\]
The [flow](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
has \(u_s=ru-Gv,\ v_s=10u-3rv/2\).
The two crossings of \(v\) are from positive to negative and
back to positive. Hence \(u<0\) at the first and \(u>0\) at the
second. The final sign of \(u\) is negative by the opposite right
curvature. On each of the three open nodal segments,
\((u/Q)_x=GW/\lambda\) has a strict sign. The complete list of
successive sign pairs \((u,v)\) is therefore
\[
              (++),\ (-+),\ (--),\ (+-),\ (++),\ (-+).
\]
The verifier starts at index zero and at each sample advances to
the first compatible index no smaller than the previous one. A
zero is compatible with either sign. Induction shows that the index
is a lower bound on the true one. Reaching six excludes a match.
At index at least four, \(W>0\) on the remaining open segment.
The optional early test additionally requires \(u<0\), ensuring
the sample belongs to the last sector.

There is also a way to exclude lower orders when all sampled
\(v\)'s are positive. The initial \(r\ge32\) and terminal
\(r\le-3\) regular caps have no mode zeros by the cap barriers
below, also applied after reversal. In an integration step of length
\(\Delta\), put \(M=3+|r|\) at the start and require
\(\Delta M\le11/8\). Along a match,
\[
 (3+|r|)'\le(3+|r|)^2/2
\]
in upper derivative, since \(r_s=6G-2-r^2/2,\ 0<G<1\).
For a continuous angle \(\theta=\arg(\sqrt{10}\,u+i v)\),
the flow gives
\[
  \theta_s\le\sqrt{10}+5|r|/4\le5(3+|r|)/4 .
\]
Indeed the diagonal entries in the angle numerator after the
rescaling are \(\sqrt{10},\sqrt{10}G\); the cross term is
\(-5r/2\) times the product of the two rescaled coordinates.
Consequently the angular increase on any subinterval is bounded by
\(-\tfrac52\log(1-\Delta M/2)\le\tfrac52\log(16/5)<3<\pi\).
At a zero of \(v\) the angle has positive derivative, so consecutive
zeros require an increase of \(\pi\). With positive \(v\) at both
ends there cannot even be one zero in the step. The optional
phase test uses this rejection only when *every* step and sample
up to the terminal cap passes the indicated guards.

## Return and coverage

The [verifier](upper.cpp) uses the [order-one initial series and
interval integrator](../positive_orders/README.md#3-interval-cover-and-arithmetic)
with step numerator .42 or .34, both below the bound .421 used
for the no-skipping inequality. The same bounds apply to every
trajectory tested here. Besides the input inequalities and the sign tests it
rejects violations of \(0<G<1\) and
\[
 GP=G(2G(1-G)+rA+\lambda u)-A^2>0.
\]
At \(b=-r\ge3\), the [regular cap](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
requires \(u<0,v>0,\ -6\le bv/u\le-2\), sharpened to
\(-4\le bv/u\le-3\) at \(b\ge4\).
If \(b\ge4,\ |bA|<2,\ |b^2\lambda u|<3\), the same cap test gives
a contradiction to a regular right variation whenever
\[
 |b\delta v-(bv/u)\delta u|>
 12|u|\max\{ |\delta G|, |b\delta A|/8,
             |b^2(\lambda\delta u+u\delta\lambda)|/20\}.
\]
Here \(\delta\) denotes the initial tangent converted to fixed
\(b\). The [earlier section test](upper_cone.md) can instead
finish at \(b\ge2\) with its extra guards. If \(dF\) vanished
on the direction, the inverse right jet at \(b=32\) would agree
to first order in all coordinates, including the mode angle.
Variational uniqueness gives a regular right variation at the
cut, contradicting either strict test. This is the same
[return argument](../positive_orders/README.md#2-the-test-at-a-return)
with the sign pair appropriate to order two.

Cover \(0\le128g\le64,\ 0\le128q\le86\) by the 5,504 closed
unit squares in these coordinates. The trial rank bisection now
targets the interface between ranks two and three. Its two tilt
coefficients have absolute values at most 128. Thus the shift
from the center is at most one and the same 56 closed intervals
from \(-1\) through 49 cover every allowed \(w\) after tilting.
The trial ranks do not enter any acceptance criterion. Dyadic
bisection is exact through depth 43. A terminal box must exclude
a match or pass a strict derivative test. Otherwise the program
subdivides or reports failure.

| Inclusive bounds on \(K\) | Terminal boxes | Strict derivative tests | Sampled states | Maximum depth |
|---|---:|---:|---:|---:|
| [1/32 to .041601](upper_top.txt) | 7,691,336 | 1,153,333 | 566,949,214 | 33 |
| [1/64 to 1/32](upper_middle.txt) | 21,683,037 | 5,292,361 | 1,730,701,452 | 28 |

The binary upper endpoint is strictly between \(L'_2\) and \(K_2\).
The [driver](upper.py) checks the constants, exact coverage and
integer totals, then replays every block. The labels PASS, EARLY
and PHASE denote the ordinary method, the method with early
return, and that method with the additional phase test respectively.
SHORT uses both additional tests and changes the step numerator
to .34 and the bisection weight of the tilted coordinate from 12
to 96. Both choices affect the cost and do not change the
mathematical acceptance conditions. The top sweep uses the
ordinary method alone.

Each sweep covers 308,224 starting boxes, including their faces.
The records give a label, four index bounds for \(128g,128q\),
the number of starting boxes, the number of splits, the terminal
counts for input bounds, escape, node rules, cap rules and strict
derivative tests, then maximum depth and sampled states. Some
blocks were run by multiple methods. Exactly one passing result
per block is included. The combined record uses 29,374,373 leaves,
including 6,445,694 strict derivative tests. No count of boxes is
a count of matches.

## Angular transport

On this checked band the divided equation defines a smooth surface
with \(K\) a submersion at all non-affine profiles. At the two
affine marks the [bifurcation chart](../../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
gives coordinates \((K,\lambda)\). On closed positive bands
below resonance the completed surface is compact by
[fixed-order compactness](../../../COMPACTNESS.md). Lift the unit
vector in the \(K\) coordinate, tangent to the two marks, by a
partition of unity. Its flow carries the marked circle at \(L'_2\)
to every lower checked level. Removing the two marks leaves one
arc of each sign, exchanged by reversal. The disk theorem gives the
rest of the claimed interval.

From the repository folder use

~~~sh
python3 -B research/detached/order_two/upper.py --jobs 12
~~~

Use <code>--band top</code> to restrict the replay to the upper
sweep, or <code>--band middle</code> for the lower sweep.
The <code>--records-only</code> option skips the integrations.
The saved counts can depend on platform and compiler through the
choice of tilt. Any discrepancy requires inspection.
