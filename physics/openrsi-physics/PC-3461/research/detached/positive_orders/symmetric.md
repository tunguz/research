# Reflection-fixed profiles at low odd orders

Here a reflection-fixed profile is invariant under interchange of
the two axes in the normalized interval. Equivalently \(G,Q,P\)
are even in the volume coordinate. Equal inward slopes alone are a
weaker condition. Use \(\Lambda=-1,\ c=1\).

**Computer-assisted theorem.** For \(n=1,3,5,7,9\), at every
\(0<K<K_n\) there is exactly one reflection-fixed non-affine
profile of each sign. Each can reach Kerr as \(K\) varies. Thus a
detached component of any of these orders contains **no profile
fixed by reflection**. There may still be components exchanged
by reflection, or preserved by it without a fixed point.

Combining with the [upper levels](../../../FINITE_PROGRESS.md#2-angular-transitions-and-detachment)
gives the following counts in the reflection-fixed subset.

| Level | Positive non-affine profiles | Negative non-affine profiles |
|---|---:|---:|
| \(0<K<K_n\) | 1 | 1 |
| \(K=K_n\) | 0 | 1 |
| \(K_n<K<M_n\) | 0 | 2 |
| \(K=M_n\) | 0 | 1 |
| \(K>M_n\) | 0 | 0 |

The sign is the sign of \(W=G'''/G\) at the left axis. At even
orders a non-affine fixed profile is impossible. Indeed an odd
\(W\) has a zero at the midpoint and all other zeros occur in
opposite pairs.

## 1. A two-parameter test at the middle zero

Let \(n=2j+1\). Start at the midpoint, where
\(G_x=P_x=Q_x=W=0\). The [energy identity](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
with \(m=G,\ \ell=P/G\) there gives
\[
 J=4-6m-\ell,\qquad K=m^3\ell^2 J,\qquad
 m,\ell,J>0 .
\]
In particular \(m<2/3,\ \ell<4\). Set
\[
 \lambda=QG_{xx}=m(\ell-2+2m).
\]
The second equality is the reconstruction equation evaluated at
the midpoint. At a non-affine solution \(\lambda\ne0\), since
\(G_{xx}=W=0\) there would force both to vanish identically by
uniqueness of the middle flow.

Rescale the volume coordinate so that \(Q=1\) at the midpoint.
The dilation rescales \(Q\) quadratically and does not change
\(m,\ell,J,K,\lambda\). Use the [divided system](README.md#1-choosing-the-end-by-the-interior-mode-zero)
with this constant \(\lambda\) in place of the first-axis curvature.
With \(dx/ds=\sqrt Q\), start the right half at \(s=0\) with
\[
 (G,A,r,u,v)=(m,0,0,1,0),\quad
 A=\sqrt Q G_x,\quad r=Q_x/\sqrt Q,\quad
 u=QG_{xx}/\lambda,\quad v=-Q^{3/2}W/\lambda.
\]
In particular \(v_s(0)=10\), so the sign of \(v\) on the right
starts positive. Its number of zeros strictly between the midpoint
and the right end is \(j\). Its final sign in the interior is
\((-1)^j\), and the inward left sign of \(W\) is
\((-1)^j\operatorname{sgn}\lambda\).

Near any such complete profile, matching the right cap is one analytic
equation in \(m,\ell\). To see this, take the outgoing section
\(r=-32\) and match the three data \(G,rA,r^2\lambda u\) by
[the inverse regular germ](../../../UNIFORM_SHOT.md#2-one-regular-equation-at-both-axes).
The residual is \(32v-h_R u\), with \(h_R\) the right ratio there.
The scale of \(Q\) matches by adjusting the right slope, as in the
[full shot](../../../UNIFORM_SHOT.md#3-the-shooting-function).
Conversely the initial equations are precisely those of the regular
interior problem with the displayed \(K\) and zero first derivatives.
The energy vanishes there. By the logarithmic equations it stays
zero and the autonomous initial values give exactly the divided
flow above. Hence a zero of the residual near a complete profile
gives a regular right cap with the same \(K\). Reflection gives
the left cap since odd derivatives have the required parity by
uniqueness at the midpoint. Positivity, endpoint regularity and
the nodal order persist locally by smooth dependence and simplicity
of the mode zeros. These constructions are inverse in the fixed
subset, with no assertion about symmetry of nearby unrestricted
solutions.

## 2. Angular regularity

Use the variation
\[
 \dot m=m(2J-\ell)/16,\qquad
 \dot\ell=-\ell(3J-6m)/16 .
\]
It annihilates \(K=m^3\ell^2J\) by direct differentiation.
The simultaneous zero \(m=1/3,\ell=4/3\) has \(K=32/729\)
outside our angular range.

A vanishing derivative of the residual in this direction would
produce a regular right variation. The [same regular-cap inequality](README.md#2-the-test-at-a-return)
therefore applies here. At \(b=-r\ge4\) the test is
\[
 |b\dot v-h\dot u|>12|u|\max\big(
 |\dot G|,|b\dot A|/8,|b^2(\lambda\dot u+\dot\lambda u)|/20\big),
 \qquad h=bv/u .
\]
All dotted quantities are at fixed \(b\). The test requires
\(|bA|<2,\ |b^2\lambda u|<3\). It proves that the matching residual
has nonzero derivative on the tangent of the \(K\) level. The
fixed subset is thus locally a smooth curve with \(K\) as coordinate.

### Tighter bound near the upper resonances

For the larger runs, defined here as those through at least order
nine, the code may enclose \(h\) by \(bv/u\) directly if \(u\) is
separated from zero. It replaces 12 by 2 in the preceding tangent
test when \(G<.375,\ |a|=|bA|<.05,\ |d|=|b^2\lambda u|<.10\).

To verify this stronger form, use the [regular cap
equations](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
with \(t=b^{-2}\). From the cut to the axis one has
\[
 G<.4,\quad |a|<.1,\qquad |d|<.2 .
\]
Indeed, up to any first violation take
\(T=1/16,\ M=.4,\ B=4+4M,\ A_*=.1,\ D_*=.2,\ H_*=.95\).
Then \(|C|\le2,\ H\ge H_*,\ |2C+Gh|\le B\).
The total variations on that segment are bounded by
\(T(A_*,2A_*+D_*,BD_*)/H_*\) respectively. Adding the starting
bounds gives strict inequalities throughout.

With the same coefficients and norm \(Z\) as in the cited tangent
proof, at \(|\dot h|=2Z\) we have
\[
 \alpha-|\beta|/2\ \ge\ 5/2-43T/(2H_*^2)>1 .
\]
At contact, the three bounds on the upper right derivative of \(Z\)
in \(y=-\log t\), after division by \(Z\), are
\[
 \begin{aligned}
 &T(8/H_*+12T A_*/H_*^2),\\
 &T\big((6A_*+16+20)/H_*+12T(2A_*+D_*)/H_*^2\big)/8,\\
 &T\big((16D_*+2MD_*+20B)/H_*+12TBD_*/H_*^2\big)/20 .
 \end{aligned}
\]
All are below .54. Thus a strict violation persists towards the
axis, with \(|\dot h|\) growing at least as \(e^y\), incompatible
with cap regularity.

The tighter guard also permits a more precise interval for \(h\)
at the cut. Put \(t=b^{-2}\), \(T_0=[0,t]\), and let \(R\) be the
cut enclosure of \(G\) enlarged by \([-.0066,.0066]\). This encloses
the whole segment since \(|G_t|\le .1/.95\). Start with
\(H_f=[-4,-3]\) enclosing the whole segment of \(h\). Four times
form the interval expressions
\[
 C=6R-2,\qquad B_0=-\frac{(5H_f+20)C+RH_f^2}{4(1-2CT_0)},
 \qquad H_f\leftarrow -10/3+T_0B_0 .
\]
This follows from the [cap integral](../../../SHOT_EXAMPLES.md#the-ten-regular-brackets)
since the positive weight \(z^3\) integrates to \(1/4\). The iteration
preserves the full enclosure at every pass. At the cut itself
\(-10/3+tB_0\) encloses \(h\), so the code can reject any box
where \(bv-hu=0\) is impossible, and use this same bound in the
tangent test.

## 3. Keeping the nodal order

A measured sequence of alternating signs of \(v\) gives a lower
bound on the number of zeros. We also need an upper bound, since
different orders with the same end sign have different upper
angular cutoffs. By the [mode equation](../../../BRANCH_TOPOLOGY.md#a-quantitative-oscillation-bound)
\[
 Y_{ss}+\big(35G/2-5/2-35r^2/16\big)Y=0,\qquad
 Y=Q^{7/4}W .
\]
The potential is strictly below 15. On the interval between two
consecutive zeros, integration by parts and the Dirichlet Poincaré
inequality therefore give separation at least
\(\pi/\sqrt{15}>4/5\) in \(s\). Interior zeros of \(v\) and \(Y\)
are identical.

At two definite signs separated in time by at most \(\Delta\),
put \(e=1\) if they differ, \(e=0\) otherwise. The number of
intervening zeros is at least \(e\), and at most
\(1+\lfloor5\Delta/4\rfloor\) rounded **down** to the parity of
\(e\). For the first such interval take the positive sign just
to the right of the midpoint. The interval code adds these bounds.
An indeterminate sign merely delays the next check and increases
the upper bound. Once \(b\ge3\) a regular cap has no more zeros
and \(u,v\) have opposite signs, by the ratio barriers of the
[regular-cap argument](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section).
Even if the measured interval for \(v\) contains zero at this cut,
for a candidate of order \(2j+1\) we can impose its necessary sign
\((-1)^j\) and apply the same last-interval bound.

## 4. Cover, propagation and counting

The [interval code](symmetric.cpp) covers
\(0\le128m\le86,\ 0\le32\ell\le128\) in unit squares in these
scaled coordinates. On the larger runs the 28 initial squares with
indices \(40\le i\le43,\ 40\le j\le46\) are each subdivided into
\(32^2\) equal squares. The step numerator decreases from .42 to .24
at recursion depth 28 in those runs, within the same time bound.
The verifier initializes the divided system at the
midpoint by polynomial operations alone. The [same integrator,
rounding allowances and step bound](README.md#3-interval-cover-and-arithmetic)
apply after this initialization. The two input columns propagate
the widths of \(m,\ell\) and the tangent column propagates the
specified variation with its errors. The only additional input
guard is the algebraic triangle and angular test. The nodal count
in §3 replaces the one-end orientation rule. Every surviving
leaf must pass the strict tangent inequality of §2. The subdivision
bisects the larger of the scaled radii, with both endpoints retained.
At depth 74 the largest necessary denominator is \(2^{50}\),
so all centers and radii are exact binary64 numbers.

For each checked order \(n\), the cutoff \(T_n\) in the code
strictly overlaps the corresponding upper interval, with
\(T_n<K_n\). For \(n=1\) compare with \(L'_1\) directly.
For \(n\ge3\) use \(e^{-w_n}<(1+w_n)^{-1}\) in the [earlier
width table](../../../FINITE_PROGRESS.md#2-angular-transitions-and-detachment).
These strict comparisons are checked with the exact rational
values of the compiled decimal literals.

The fixed subset of each sign is compact over closed bands inside
\(0<K<K_n\). Indeed use [fixed-order compactness](../../../COMPACTNESS.md),
since reflection is continuous, and a fixed affine resonance would
be homogeneous, forcing \(K=K_n\). Thus the number in each sign
is locally constant on \(0<K\le T_n\) by §2 and properness.
In the overlap the unrestricted fiber has two affine marks exchanged
by reflection. The involution preserves each non-affine interval
and swaps its ends, giving exactly one fixed point therein. This
proves the count down to every positive level. It also excludes
detachment since the unique fixed member varies continuously up
to the overlap, where it belongs to a component approaching Kerr.

For the upper levels, the completed disk with angular ovals has the
reflection symmetry inherited from the chart. Equivalently transport
the ovals by the gradient of \(K\) in a reflection-invariant metric.
The fixed-point count stays two on every regular level. At \(K_n\)
one is the affine center. Above \(K_n\) both are negative non-affine,
up to the unique fixed maximum. This gives the whole stated table.

## 5. Reproduction and limits

The [record](symmetric.txt) has one line per cumulative run,
in increasing odd order. Each tests all odd orders up to and
including its last order, with that order's own angular cutoff
applied to each candidate.

| Through order | Upper bound \(T_n\) for that order | Terminal boxes | Strict derivative checks | Depth |
|---|---:|---:|---:|---:|
| 1 | .038472 | 25,519 | 2,336 | 17 |
| 3 | .042765 | 109,036 | 9,673 | 26 |
| 5 | .0435243265 | 317,561 | 28,013 | 38 |
| 7 | .0437393789 | 696,650 | 58,206 | 42 |
| 9 | .043818766 | 1,244,060 | 88,391 | 34 |

The totals are counts of boxes, independent of whether a tangent
box contains a root. They should not be added across runs.
The [checker](verify_symmetric.py) tests the rational inequalities
and by default recomputes the last, inclusive run. Run the following
from the problem root with Python assertions enabled and clang++
available.

~~~sh
python3 -B research/detached/positive_orders/verify_symmetric.py --jobs 8
python3 -B research/detached/positive_orders/verify_symmetric.py --through 1
~~~

The option \(\texttt{--records-only}\) skips integration. The proof
is computer-assisted and outside Lean. The central shot only
describes the subset fixed by reflection. Even if an entire
component is preserved by axis reversal, that alone does not imply
it contains a fixed point.
