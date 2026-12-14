# The direction count on an interior angular band

Use the regular stable half-lines of [the endpoint theorem](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
with the axes ordered. Fix
\[
 \frac{447}{1024}\le m\le\frac{449}{1024},\qquad
 K=k(m)=8m^3(1-m)^2(1-2m).
\]
Use \(g=G(0)\), \(P_i=P(0)\), unit inward slope and
\[
 t=\frac{g^2P_i}{2m^3(1-m)},\qquad X=\sqrt{2m(1-m)/P_i},
 \qquad c=\frac{\log(\widehat g/g)}{-\log t}.
\]
Here \(\widehat g\) is the affine jet at the same \(t,K\).
The volume coordinate can turn infinitely often at the double end.
The [direction projection](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
has a different behavior.

**Computer-assisted theorem.** At every fixed \(m\) in this band,
each signed \(c\ne0\) has exactly one nonconstant regular stable
shot, simple at fixed \(c\). Each sign gives a single graph between
the homogeneous end \(A\) and the double end \(D\). In particular
\[
            B^J_+(K)=B^J_-(K)=m_+(K)=m_-(K)=0 .
\]
For all sufficiently high orders, uniformly on this angular band,
the completed fiber is one circle, with the two affine resonances.
Deleting the resonances leaves one open interval per sign.
Section 6 explains the use of the high-order matching results.
The proof is outside Lean and gives no numerical order cutoff.

## 1. How the covers fit together

It suffices to show that the derivative of the stable test along
a level of \(c\) is nonzero at every nonconstant stable shot.
For \(t\ge1/16\) this is the [earlier volume calculation](INTERMEDIATE.md).
For \(t<1/16\) that calculation gives necessary bounds
\[
 \frac{51}{1024}<t<\frac1{16},\quad \frac58\le X\le\frac52,\quad
 |c|<\frac{23}{128},\quad
 10c^4-\frac1{1024}< t-t_D <16c^4+\frac1{1024},                \tag{1}
\]
where \(t_D=(1-2m)^2(1-m)/(2m^3)\).
In fact the exclusions used for (1) hold for every stable shot
in the lower range, independently of transversality.

| Directions still to test | Argument |
|---|---|
| \(1/256<\lvert c\rvert<23/128\) | Tilted volume, §2 |
| \(1/52999\le\lvert c\rvert\le1/256\) | Ratios to \(D\), §3 |
| \(0<\lvert c\rvert\le1/26250\) | Signed mode and transfer, §5 |

At equality \(1/256\) the second cover can discard a box whose
lower bound for \(|c|\) is already \(1/256\). In this comparison
the lower endpoint is strictly outward for every individual value.
Equivalently, the first cover can discard \(|c|\le1/256\) only
when the true magnitude is strictly smaller. These two open
discard conditions leave no untested face. The other thresholds
overlap or are covered by (1).

## 2. A volume coordinate following the change in the double end

Use the [proper-distance equations](MIDDLE_FLOW.md#2-what-is-propagated)
and [regular initial series](INTERMEDIATE.md#2-a-regular-initial-series-in-proper-distance).
The variables of the first cover are
\[
             X,\qquad S=t+\tfrac{17}8(m-7/16),\qquad m .
\]
The tilt approximately compensates for the dependence of \(t_D\)
on \(m\). It affects efficiency only. The interval in (1) lies
inside \(48/1024\le S\le67/1024\).
The [first checker](tube.cpp) covers
\[
  X\in[i/16,(i+1)/16],\quad S\in[j/1024,(j+1)/1024],
  \quad 10\le i<40,\quad48\le j<67 .
\]
Each of these 570 tiles starts with the entire \(m\)-interval.
The initial values of \(G,L,J\) are
\[
             mX\sqrt t,\quad\frac{2-2m}{X^3\sqrt t},
                 \quad\frac{(2-4m)X^3}{\sqrt t}.
\]
At fixed \(m\) put \(U_i=\log(g^2P_i)\), and use the direction
\[
    (\delta X,\delta S,\delta m)=(\sigma,1,0),\qquad
    \sigma=\frac Xt(c+h_{\rm aff}'(U_i)).
\]
The sign or nonvanishing of \(\sigma\) is immaterial.
The [affine bracket and derivative formula](INTERMEDIATE.md#1-direction-without-a-singular-denominator)
give its interval, and give \(c\) for the exclusions from (1).

Outside those exclusions, the checker must exclude stability
at a finite cut, verify the [positive-end criterion](MID_CONE.md),
or subdivide the input box and resolve both children. It uses the
necessary conditions in [the earlier flow](MIDDLE_FLOW.md#3-excluding-states-that-cannot-be-stable)
without narrowing any state coordinate. The axis series has order
16 in the square of proper time \(T\), cut at \(T=1/4\). The
interior steps have order 15. Section 4 gives the enclosures.

## 3. A second cover centered exactly at the double end

Use the coordinates
\[
   x=X/X_D,\quad S=t/t_D,\quad X_D=\sqrt{2m/(1-m)},\quad m .
\]
Here \(x\) is a jet ratio, distinct from the inward volume
variable used to define the jet. For \(|c|\le1/256\), (1) gives
\(|t-t_D|<.001\). By differentiation \(t_D\) decreases, and its
value at \(449/1024\) exceeds .05. Thus \(|S-1|<.02\).
At the same \(m\), \(\widehat g(t_D)=1-2m\), so
\[
 c(-\log t)=h_{\rm aff}(U_i)-h_{\rm aff}(U_D)-\log x .
\]
The [affine slope bound](MIDDLE_FLOW.md#1-the-two-directions)
\(3/2\le dU/d\log\widehat g\le3\) gives
\(|h_{\rm aff}'|\le1/6\). Hence
\[
     |\log x|\le\frac{.02}{6(.98)}+\frac{3.1}{256}<.016,
\]
using \(t>51/1024>e^{-3.1}\). Both input ratios therefore lie
in \([31/32,33/32]\). For tighter boxes the same identity encloses
\(c\) using the interval product \([-.167,.167]\log S\) for
the affine difference.

The [second checker](tube_d.cpp) covers
\[
 x\in1+[i,i+1]/1024,\quad S\in1+[j,j+1]/32,\quad
 -32\le i<32,\quad j=-1,0 .
\]
Only \(i=-1,0\) split \(m\) into 32 equal initial pieces, giving
\(4\cdot32+62\cdot2=252\) tiles. A direction is set aside
if its magnitude has upper bound at most the rounded \(1/53000\)
or lower bound at least \(1/256\). In particular the first condition
is strictly below \(1/52999\).

The exact initial values simplify to
\[
       (1-2m)x\sqrt S,\qquad
       \frac{(1-m)^2}{(1-2m)x^3\sqrt S},\qquad
       \frac{8m^3x^3}{(1-m)^2\sqrt S}.
\]
The direction in \((x,S,m)\) is
\((x(c+h_{\rm aff}')/S,1,0)\).
The [generator](tube_d.py) makes these substitutions in the first
solver and uses order 18 at the axis and in the flow. It also
tests a variation [before the radial turn](CROSS_CONE.md).

For clarity, the [conversion at a cut](tube_cross.cpp) follows
the canonical change of variables of [the positive test](MID_CONE.md).
Write \(u\) for log volume relative to the homogeneous solution.
In addition to differentiating \(u=-\log(LJ/(L_0J_0))\) and
\(u=3\log(G/m)+\log(L/L_0)\), one may differentiate the energy
constraint, giving
\[
 (2G-J)\delta u=4(p\delta R+R\delta p)
 -\tfrac23((2p+H)\delta p+(p+2H)\delta H)
 +(2G+J-L)\delta L/L .
\]
Here \(R,p,H\) are defined using derivatives in \(T=\sqrt2\,s\)
before the canonical change of variables. Use this last
enclosure only for \(2G-J>.25\). The three identities hold on
the same variation and the checker chooses the narrowest radius.
The factor \(2G+J-L\) vanishes at the equilibrium, which helps
when angular variations dominate.

In canonical coordinates use \(B,Y,J,M,V\) as defined in
[CROSS_CONE.md](CROSS_CONE.md). In particular this \(J\) is
a test scalar. For each applicable row, \(M>0\) on a nonconstant
stable shot, and \(M\le Y/j_0\) follows from stability alone.
The checker uses the smaller of the two upper bounds on \(M\)
in the radial and angular inequalities. This is sufficient for
the radial inequality because the permitted interval contains
zero. For the angular inequality the multiplier of \(M\) is
nonnegative. The tests require a positive lower bound on
\(|\delta J|\). Any verified row, or a positive-end test, suffices.

## 4. Enclosures of the orbit and its fixed-direction variation

Use the earlier recurrences and positive tail tests at the
[axis](INTERMEDIATE.md#2-a-regular-initial-series-in-proper-distance)
and in the [interior](INTERMEDIATE.md#3-keeping-the-parameter-dependence-through-the-flow),
with the degrees of §§2–3. The interior step lengths are chosen
from \(1/32,1/16,1/8,1/4\) according to the current enclosure.
The new [polynomial arithmetic](tube_flow.cpp) retains the
quadratic dependence on the three input parameters.

Let \(z\) be the three displacements from the center of the input
box, and \(\omega=(\sigma,1,0)\) the direction in the current input
coordinates. The slope varies across the box. At each input it
is held fixed in taking the first derivative. For every component,
including each scaled time coefficient, enclose the pair
\[
 \begin{aligned}
  y_i &= x_i+P_i(z)+Q_i(z)+v_i\epsilon+e_i,\\
  \delta y_i &= \partial_\omega(P_i+Q_i)+v_i\eta+f_i.
 \end{aligned}
\]
Here \(P_i,Q_i\) denote homogeneous linear and quadratic polynomials
local to this section,
using one ordinary coefficient for each mixed monomial. The row
\(v_i\) has length five. The two independent vectors \(\epsilon,\eta\)
belong to componentwise error boxes fixed at the start of the
step. The local errors satisfy \(|e_i|\le r_i, |f_i|\le d_i\),
starting at zero on each interior step. The arrays of monomial
weights use the input radii \(h_j\) and
\(w=(\sup|\sigma|,1,0)\) followed by
\(h_jh_k\) and \(h_jw_k+w_jh_k\), respectively.

For the [initial powers](tube_axis.cpp) of positive affine forms
\(\ell\), use the first three Taylor coefficients of
\(f(\ell)=\ell^k\) at the center, charging the interval radii
against both sets of weights. If the maximum displacement is
bounded by \(b\), use
\[
   L b^3,\qquad 3L b^2|\partial_\omega\ell|,\qquad
   L=|f'''(\ell_{\min})|/6
\]
for the two remainders. This works for all the powers used,
\(1,2,3,-1,-2,-3,1/2,-1/2\).
The tilted chart pads the center by \(2^{-46}\), more than the
roundoff in the three operations computing the shifted volume.
In the ratio chart the centers of \(x,S,m,1-m,1-2m\) are exact.
Indeed the initial centers are dyadic and every split verifies
its displacement. In that chart \(m\) is bisected only when
\(10h_m>h_x>2^{-48}\), so even the new half-width is dyadic
of size at least \(2^{-52}\). Thus the indicated subtractions
are exact. In both charts the interval radius of the affine
form bounds the displacement from its exact center.

For products write \(Y_i,W_i\) for bounds on the entire
nonconstant part of the first line and on that part omitting
\(P_i\), respectively. Write \(D_i,F_i\) for bounds on
\(\partial_\omega P_i\) and on the rest of the second line.
All four use sums of absolute values. Keep the polynomial
through degree two and the row \(x_i v_j+x_j v_i\). Sufficient
new local error bounds in exact arithmetic are
\[
 \begin{aligned}
  r_{ij}&=|x_i|r_j+|x_j|r_i+Y_i W_j+W_i Y_j,\\
  d_{ij}&=|x_i|d_j+|x_j|d_i+D_iW_j+D_jW_i+F_iY_j+Y_iF_j .
 \end{aligned}
\]
For example the only differentiated product of nonconstant
terms already retained is \(\partial_\omega(P_iP_j)\).
The two terms involving \(D\) must include the quadratic part
in \(W\). Linear combinations use absolute coefficients for
the error bounds. At the end of each step add the two tails,
keep all nine polynomial columns and apply the
[interval frame change](INTERMEDIATE.md#3-keeping-the-parameter-dependence-through-the-flow)
only to the two residual boxes. No estimates on derivatives
of the floating basis are needed.

Use the [arithmetic assumptions](TAIL_FACES.md#7-replay-and-rounding)
of the earlier flow. The positive majorants for signed products
are \(Z_i Z_j\) and \(Z_i N_j+N_i Z_j\), where
\(Z_i=|x_i|+Y_i\) and \(N_i=D_i+F_i\). They include every
retained coefficient times its appropriate weight, even for
mixed terms and their derivatives. The accumulators charge
\(2^{-39}\) times the majorants in §2 and \(2^{-45}\) in §3.
For the latter bound, even the axis convolution has at most
\(3\cdot18\) products per accumulator. A mixed column receives
at most two additions per product after forming the pairs,
then at most a further 20 operations along a signed path
including the rational factors and final scaling. This gives
fewer than 130 unit roundoffs on each path. With unit roundoff
\(2^{-53}\), the bound \(130\cdot2^{-53}/(1-130\cdot2^{-53})\)
even inflated by 1.1 is below \(2^{-45}\). The positive sums
and tail convolutions take fewer than 4096 operations per path
before widening by \(1+2^{-38}\), ample also for the majorant
evaluation. The short products and sums for weights use
\(1+2^{-47}\). The additive allowance \(2^{-900}\) covers
underflow as in [the earlier proof](INTERMEDIATE.md#6-arithmetic-and-verification).
Input widths are below one, the direction weight is checked
against \(10^5\), and the frame weights before propagation
are at most \(.15\) and \(10^{16}\), within the earlier
\(10^{20}\) budget. A failed enclosure never certifies a leaf.

## 5. Up to the double end

Return to unit inward volume and put
\(d=g-(1-2m)\), \(\lambda=G_{xx}(0)\). This derivative uses the
volume coordinate, independent of the jet ratio of §3. For
\(0<|c|\le1/26250\) and \(t<1/16\), the two estimates of
[the mode wedge](MODE_WEDGE.md) give successively
\[
  |\lambda|<5.25|c|\le .0002,
  \qquad |d|<\max(2^{-16},|\lambda|/4)\le .00005 .
\]
These inequalities apply to **any** stable shot. In particular they
place it in the input box of [the axis transfer](D_NEXT_AXIS.md)
without assuming that the shot is on the arc from \(D\).

Use the normalized variables of [the incoming cut](D_NEXT.md).
The axis transfer excludes stability or reaches
\[
 \begin{gathered}
 -1.1\le R\le-.8,\quad |u|\le.25,\quad |l|\le.125,\quad
 .10\le p\le.18,\qquad A\sqrt p\le.0045,\\
 \delta R\ne0,\quad |\delta p|\le3p|\delta R|,\quad
 |\delta\alpha|\le12 A |\delta R| .
 \end{gathered}
\]
Here \(A=|\alpha|\) is the angular amplitude, distinct from the
homogeneous endpoint. The variation fixes \(m,c\). These are exactly
the hypotheses of the incoming-cut theorem. The derivative is
therefore transverse. The overlap with §3 is strict since
\(1/52999<1/26250\). Together with §§1–3 this proves transversality
at every nonconstant regular stable shot in the band.

## 6. From the derivative to connectivity

Fix \(m\). The derivative just tested is a nonzero multiple of
\[
     \left.\partial_{U_i}\Phi\right|_c
         =\Phi_{U_i}+(h_{\rm aff}'(U_i)+c)\Phi_{h_i}             \tag{2}
\]
on the zero set of the analytic stable test \(\Phi\).
Indeed \(dU_i=dS/t\) in §2 and \(dU_i=dS/S\) in §3.
The [axis normalization](D_NEXT_AXIS.md) in §5 uses another
nonzero multiple. A shift of the cut adds only a tangent to the
orbit and leaves transversality unchanged.

The implicit function theorem now gives an analytic local graph
over signed \(c\) at every such point. The projection to either
open half-line is proper. By [compactification](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
the only possible missing limits are \(A,D\), and
[the endpoint expansions](D_TURNS.md#2-a-projection-with-no-turns-near-either-pole)
give \(|c|\to\infty\) at \(A\) and \(|c|\to0\) at \(D\).
There is no other affine stable shot. Thus a fiber over a finite
nonzero direction is compact and discrete, and its cardinality
is locally constant. The [large-direction count](INTERMEDIATE.md#5-from-the-tests-to-counts)
is one, so the count is one everywhere on each half-line. The
unique graphs continue from \(A\) to \(D\). In particular even
a separate component inaccessible from negative levels of
\(\Phi\) is excluded.

With the orientation of [the discriminant theorem](D_TURNS.md#3-an-uncut-discriminant-and-its-parity),
(2) is negative near \(A\). It stays negative on each graph.
All local preparations in \(U_i\) have degree one, so both sums
\(B^J_\xi\) vanish. The bound \(2m_\xi\le B^J_\xi\) gives
\(m_\xi=0\) for both signs. By [fixed-level stabilization](TAIL_STABILIZATION.md#counting-components-and-reassembling-the-fiber)
the completed two-axis fiber at each fixed angular level in
the band is one circle for all sufficiently large orders.

For uniformity let \(I=[k(449/1024),k(447/1024)]\).
If orders tending to infinity had critical points of \(K\)
over \(I\), the [band theorem](TAIL_BANDS.md#4-location-of-all-critical-values-on-the-band)
places them in an extreme, taken positive after reflection.
Use \(a=(\log g,\log P_i)\) for its two axis coordinates.
The uniform matching equations (2)–(3) there give
\[
      \Phi\to0,\qquad |\nabla_a\Phi|\le C|\Phi| .
\]
Passing to a subsequence gives limiting regular data in
[the compact set of extreme limits](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme).
These are stable shots tending to \(E_+\), so \(D\), which tends
to \(E_-\), is excluded. At \(A\) one has \(\Phi_{U_i}\ne0\),
and everywhere else (2) excludes a zero gradient. This contradicts
the two displayed limits. Thus for all large orders the projection
is a proper submersion on the band. As in the band theorem we can
lift unit speed in \(K\) tangent to the marked resonance curves.
Transport from one fixed level proves the uniform circle result.
Removing the two resonances leaves two open intervals, one of
each sign, with the axes ordered. Both closures meet Kerr.

This argument gives no explicit threshold in order. It does not
give a single-valued graph over the volume below \(1/16\).
The [forced volume turns](D_TURNS.md#1-the-original-discriminant-near-d)
remain compatible with the direction count.

## 7. Replay and scope of the computation

Use the earlier [intermediate results and their dependencies](INTERMEDIATE.md#replay).
The new computations below assume the binary64 conditions of §4
and Python assertions enabled. The drivers assemble the flow
from a digest-checked version of [the earlier solver](gap.py).
They use temporary build directories. For source inspection use
`--source FILE` with a fresh file name instead of `--jobs`.

~~~sh
set -e
build=$(mktemp -d)
python3 -B d_next.py
for unit in cross_cone mode_wedge d_next_axis d_next
do
  clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math -pthread "$unit.cpp" -o "$build/$unit"
  "$build/$unit"
done
python3 -B tube.py --jobs 8 --record "$build/tilted.txt"
python3 -B tube_d.py --jobs 8 --record "$build/ratios.txt"
~~~

For the much shorter audit of the [tilted log](tube_tiles.txt)
and [ratio log](tube_d_tiles.txt) use

~~~sh
python3 -B tube.py --audit tube_tiles.txt
python3 -B tube_d.py --audit tube_d_tiles.txt
~~~

Each line gives the starting indices, process return code and
named counters. The audit checks exact index coverage, successful
returns, zero failures and the binary tree identity at each tile.
It does not re-evaluate the leaves. The [execution record](tube_replay.txt)
gives the totals, source hashes and details of which passes were
repeated.

| Cover | Initial tiles | Terminal boxes | Transverse if stable | Stability excluded | Outside requested part of cover |
|---|---:|---:|---:|---:|---:|
| Tilted | 570 | 92,859 | 19,637 | 60,388 | 12,834 |
| Ratios | 252 | 945,384 | 295,423 | 600,683 | 49,278 |

A cut based on (1) can also put a box in the last column.
The counts include both signs and overlapping input sets.
They measure verification work. The solution count follows from
§6 and uses the written mathematical arguments as well as the
interval calculations.
