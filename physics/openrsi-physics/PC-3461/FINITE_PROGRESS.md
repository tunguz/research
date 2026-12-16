# Negative Λ · Finite orders and the connectivity cutoff

**15 December 2026.** The [order-one proof](ONE_GLOBAL.md)
establishes \(M_1=C_1\) and uniqueness. This completes **all 98**
odd maxima left in [the earlier assessment](GLOBAL_PEAKS.md).
We can now determine which orders and signs occur at every
positive angular level. At every order we also know the full
fiber and slope-ratio counts on an explicit interval extending
below resonance.

The [all-angle theorem](FULL_PROJECTION.md) gives signed connectivity
for sufficiently high orders. Its numerical cutoff remains unknown.
The [order-zero proof](ORDER_ZERO_CONNECTIVITY.md) now excludes
detachment at every positive level and gives the full angular diagram.
The [order-one proof](research/detached/positive_orders/README.md)
now gives the full angular diagram for both signs and excludes all
detached components at this order.
At [order two](research/detached/order_two/README.md) each sign is
path connected and has one open arc per level on \(0<K<K_2\).
At [order three](research/detached/order_three/README.md) the same
count holds on \(0<K<K_3\). Both signed loci are path connected.
The [last 43 squares](research/detached/order_three/next43.md)
complete the comparison at arbitrarily small positive levels.
The [reflection argument](research/detached/positive_orders/symmetric.md)
also counts the reflection-fixed profiles at \(n=1,3,5,7,9\)
for every positive \(K\). At orders four and above extra components, if any,
lie below the intervals in §2. No detached component has been found. The lower
transition diagrams remain incomplete. The [fixed-level formula](FULL_PROJECTION.md#counting-components-with-kerr-included)
now isolates the remaining count in the completed fibers below
the certified intervals.

Both counting tables now hold for **every order** at least on
\(K\ge K_n\exp(-10^{-5}b_n^2)\). The [finite proof](FINITE_WIDE.md)
widens both intervals at 187 orders and the [slope proof](OVERLAP_SLOPE.md)
extends the prescribed-ratio counts from order 197. The
[order-three interval](THREE_WIDE.md) is 22 times wider in \(\log K\).
Section 2 gives all overlaps of neighboring angular intervals.
Section 4 adds explicit estimates at both axes and a distance test
for attachment near tilted affine profiles. The new Lean deductions
in §5 concern curvature, crossings and the adjacent-order inequalities.

[The fixed-axis count](FIXED_AXIS.md) varies \(K\) with \(g,p\) fixed. It gives finite counts per order at every pair, an eventual odd count on an open region, and solutions at all orders on an explicit box. [Ten interval brackets](SHOT_EXAMPLES.md) now give [ten unique local graphs](ANGULAR_SECTIONS.md) below the previously counted ranges. [Fixed-warp parity](AXIS_PARITY.md) gives an attached solution at every order for prescribed \(0<g<1,J>0\), with uniqueness at each fixed order for \(g\) sufficiently close to 1. The [uniform shooting bound](UNIFORM_SHOT.md) limits the middle time at any specified \(n,K\). The [axis transfer proof](AXIS_TRANSFER.md) bounds the endpoint mode ratio and extreme slopes for \(0<\gamma\le10^{-320}\). These estimates do not control all the derivatives needed for the numerical connectivity cutoff.

We use \(\Lambda=-1\), the normalization \(c=1\), and ordered axes on
\([-1,1]\). The sign refers to \(G'''/G\) at the left axis. The order
\(n\) counts the interior zeros of \(G'''\) on a non-affine profile.
The completed order space adjoins only affine resonances of that
order. The results here count profiles in this normalization.
Set
\[
 \ell=n+3,\qquad \lambda=\ell(\ell+1),\qquad
 b_n=\frac{10}{3\lambda-8},\qquad m_n=(1-b_n)/3,
 \qquad K_n=8m_n^3(1-m_n)^2(1-2m_n).
\]
Let \(M_n\) denote the supremum of \(K\) over **all** non-affine
profiles of this order, including any detached components.

Combining the [upper strip](BOUNDED_CAP.md) with the uniform cap
bound gives the following necessary conditions on every detached
point of order \(n\), and on every additional angular transition,
\[
 K<\min\{K_{\rm cut},K_n\exp(-10^{-5}b_n^2)\}.
\]
Here \(K_{\rm cut}=8m^3(1-m)^2(1-2m)\) at
\(m=(1+\exp(-2\cdot10^{30}))/3\). Use the stronger lower bounds
in §2 when available. At a C–C limit of detached points of
one fixed order the [extended radial tests](CC_ORDER_ELEVEN.md)
require both ratios \(\lambda_i\) strictly between \(511/512\)
and \(512/511\). The latter condition concerns the limit only.
The [small-level results](CONNECTIVITY.md#1-which-low-orders-are-settled-near-zero)
exclude detachment for all sufficiently small positive \(K\)
through order eleven, with an unknown width.
At order zero the [one-end test](ORDER_ZERO_CONNECTIVITY.md)
removes the need for a small-level cutoff.

## 1. Global endpoints and order selection

| Order | Angular range of non-affine profiles | What happens at the supremum |
|---|---|---|
| All even orders | \((0,K_n)\) | \(M_n=K_n\). The completed fiber is the homogeneous seed. |
| All odd orders | \((0,M_n]\) | \(K_n<M_n<K_{n+1}\). One negative, reflection-symmetric profile attains \(M_n\). |

The inputs are [even rigidity](FINITE_EVEN.md),
[continuation below resonance](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant),
[the local peaks](ODD_PEAKS.md), the proofs at [1](ONE_GLOBAL.md), [3](THREE_GLOBAL.md), [5](FIVE_GLOBAL.md), [7](SEVEN_PEAK.md),
[9](NINE_PEAK.md) and [11](ELEVEN_PEAK.md), the [finite-order proof](ODD_EXTEND.md)
and [the high-order proof](PHASE_CHART.md). In particular the thirteen
previously local peaks \(C_1,C_3,\ldots,C_{25}\) equal the
corresponding \(M_n\). Each lies above its resonance, where the new
proof gives only one critical point of that order.

**Why the new maxima are global.** The finite proof tests every
regular profile with an order-\(n\) mode above a specified lower
level, regardless of component. It keeps the resonant Legendre
coefficient in the spectral estimates. Projecting the entropy
inequality onto both the tilt and the resonant mode confines these
two parameters together. A separate bound on the endpoint integrals
then puts all remaining variables inside the analytic chart.
The [finite calculation](odd_extend_verify.py) uses exact Taylor
coefficients through degrees 4 to 11. The Hessian calculations at
[3](three_path.py), [5](five_global.py), [7](seven_peak.py), [9](nine_peak.py) and [11](eleven_peak.py)
use degrees 36, 31, 23, 19 and 19 respectively. All control the rest by
Cauchy estimates. They bound the Hessian of \(\log(K/K_n)/b_n^2\)
between \(-35I\) and \(-8I\) on the captured disk from order five,
with upper bound \(-7I\) at order three. The boundary
lies below the cutoff. This proves uniqueness and rules out a
competing peak on a different sheet. At odd orders reflection and
the nonzero first derivative place the maximum off the affine locus.

At order one the [comparison](ONE_COMPARISON.md) uses the
necessary mean excess of a hypothetical competitor to correct the
nodal quadratic form. Its strict sign rules out that excess.
The [confinement theorem](ONE_CAPTURE.md) then puts every candidate
on the [order-one disk](ONE_DISK.md), where the strongly concave
quantity is \((K/K_1-1)/b_1^2\).

**Order selection.** The following gives the full list of orders
and signs present at every \(K_0\le K<32/729\). Take the unique
\(j\) with \(K_j\le K<K_{j+1}\).

* Every order above \(j\) occurs with both signs by continuation.
* Every order below \(j\) is absent, since for any such \(i\) one has
  \(M_i<K_{i+1}\le K_j\).
* Order \(j\) occurs exactly when \(j\) is odd and \(K\le M_j\).
  In that case its only sign is negative.

For \(0<K<K_0\) all orders occur with both signs. For
\(K\ge32/729\) none occur. Thus the only levels at which the
**list of orders and signs** changes are \(K_n\) and, for odd
\(n\), \(M_n\). Changes in the number or topology of components
of a given sign below resonance are a separate question.

## 2. Angular transitions and detachment

For \(n=0,1,2,3,4,6\) use the rational cutoffs \(L_n=K_n(1-w_n)\).
At all other orders use \(L_n=K_n\exp(-w_n)\).
The last column specifies the width below resonance for the
prescribed endpoint slope ratio. At order zero there is also a
lower interval of unknown width.

| Order | \(w_n\) for angular counts | Width for slope counts |
|---|---|---|
| \(0\) | \(1\) (all positive levels) | \(3/4\) |
| \(1\) | \(1\) (all positive levels) | \(3b_1^2/500\) |
| \(2\) | \(1\) (all positive levels) | \(b_2^2/80\) |
| \(3\) | \(1\) (all positive levels) | \(11/696200\) in \(\log K\) |
| \(4\) | \(b_4^2/1000\) | Same |
| \(6\) | \(b_6^2/2500\) | Same |
| \(5\) and all \(n\ge7\) | \(10^{-5}b_n^2\) | Same |

At order zero \(L_0=0\). The [full angular proof](ORDER_ZERO_CONNECTIVITY.md)
uses an interval cover and a quadratic estimate on variations near
the second axis. The [Legendre continuation](research/detached/slope_counts/local.md)
covers \(K_0/4\le K<K_0\) for every prescribed ratio. At every
positive level the [slope counts](research/detached/zero_strip.md)
are complete on \(7/25\le\beta=k_R/k_L\le25/7\), including every
ratio on the order-zero resonance curve. The [continued fraction](research/detached/zero_ratio.md)
puts the limiting larger-to-smaller affine ratio at \(3.43324926898649\ldots\).
With the same-sign quadrant settled, any undetermined counts require
\(K<K_0/4,\ |\log\beta|>\log(25/7)\) and \(W\log\beta<0\).
The [limiting arcs](research/detached/zero_faces.md) give the same
table for sufficiently small positive \(K\), with no explicit width.

The [previous upper-quarter proof](research/detached/slope_counts/README.md) reached
\(3K_0/4\) for every prescribed ratio.

The [previous slope interval](research/detached/zero_band.md) started at
\(323433/11764900=99K_0/100\). Fourteen comparisons in 226 mean
intervals and a [radial derivative bound](research/detached/zero_radial.md)
increase the certified width by 60%. The
[preceding interval](ZERO_SCHUR.md) starts at
\(519453/18823840=159K_0/160\). Eleven comparisons, a larger
complex chart and degree-80 estimates increase the width below
resonance by 25% over the preceding result.
The [previous extension](ZERO_WIDE.md) gives angular and slope
counts down to \(650133/23529800\). Nine successive bounds on
entropy and warp error put all candidates within radius .18 in
[the variance chart](ZERO_ATTACHMENT.md). Degree-62 estimates on
the mean and angular constant reduce this to .116, where curvature
and normal rotation give the counts. The width below resonance
is 90 times that of [the earlier interval](ZERO_DISK.md).

At order one \(L_1=0\). Below the [upper intervals](research/detached/positive_orders/README.md)
use the [single-end argument](research/detached/positive_orders/negative.md)
for negative sign and the [two-ended comparison](research/detached/positive_orders/sections.md)
for positive sign. The last comparison handles \(0<K\le1/1024\)
without estimating the length of the middle portion of the profile.

The [earlier order-one slope proof](ONE_WIDE.md) triples the width below
resonance in \(K\) by estimating a second moment in phase
coordinates and using a degree-59 Taylor bound. Its exact lower
endpoint is \(L'_1=5021146473/130516915360\).

At order two \(L_2=0\). The [angular proof](research/detached/order_two/continuation.md)
uses the positive inward end down to \(1/128\) and the negative inward
end from there to \(1/256\). Below that level, the central flux
selects the end. For [negative inward mode](research/detached/order_two/axis.md)
all 14,336 squares pass after two supplements. For [positive inward
mode](research/detached/order_two/pos_flux.md) four small regions
require additional work. A [comparison at the first
zero](research/detached/order_two/pinch.md) supplements the second-zero
test and closes all four. The entire angular proof at this order uses
a free endpoint slope ratio and is outside Lean.

The [order-two phase moment](TWO_MOMENT.md) uses three retained
entropy estimates, a chart in the first and fifth warp coefficients
and a negative quadratic bound on the mean. The prescribed-slope cutoff remains
\(332173981728/7984925229121\). This multiplies the width of
[the previous diagram](TWO_DISK.md) by \(5/2\).
At [orders four and six](EVEN_DISK.md), the variance chart,
stronger entropy estimates and negative quadratic mean yield
complete counts down to \(92927637/2147483648\) and
\(94666882682444688/2168255086725156025\). The widths are more
than 100,000 and 40,000 times the earlier widths, respectively.
The [earlier low even proof](LOW_EVEN.md) increases the widths at
orders 0, 2, 4 and 6 by factors exceeding \(10^{38}\).
At order three the [new chart](THREE_WIDE.md) retains both warp
coefficients in volume measure and gives both tables down to
\(K_3\exp(-11/696200)\). The proof reuses the order-three matrix
check and strengthens the entropy and flux bounds. For angular
counts alone the [fine flux cover](research/detached/order_three/lowest.md),
the [middle-zero orientation](research/detached/order_three/middle.md)
and the [positive](research/detached/order_three/positive.md) and
[negative](research/detached/order_three/negative.md) interval covers
together with the [last comparison](research/detached/order_three/second43after.md)
give \(L_3=0\). The slope cutoff remains \(L'_3=K_3\exp(-11/696200)\).
The [order-five comparison](FIVE_JACOBI.md) excludes competitors
throughout the interval previously established only on the attached
disk. The [six even certificates](DETACH_FINITE.md) complete the
[earlier all-even estimate from order twelve](ANGULAR_SWEEP.md).
The [new calculation at 8, 10 and 12](EVEN_BANDS.md) increases
the logarithmic widths at these orders by a factor exceeding
\(10^{42}\). The intervals are still small in absolute terms.
The [wider finite extension](FINITE_WIDE.md) increases the logarithmic
width 10,000-fold at orders 7, 9, 11 and 13 through 196. It retains
the additive shift in the two projected inequalities and estimates
curvature on a smaller disk after confinement. From order 197,
[the angular estimate](THRESHOLD_OVERLAP.md) and [the slope
estimate](OVERLAP_SLOPE.md) increase both earlier widths by a factor
of \(10^7\). The latter uses the curvature only in directions
orthogonal to the gradient of the log ratio.

Restrict to positive \(K\ge L_n\). The completed space is one disk,
open at orders zero through three because \(K=0\) is excluded. Its unique critical
point is a nondegenerate maximum. Deleting the resonances gives the
following table.

| Angular level at this order | Non-affine fiber |
|---|---|
| \(L_n\le K<K_n\) | One open arc of each sign |
| \(K=K_n\), even order | Empty |
| \(K=K_n\), odd order | One negative open arc |
| \(K_n<K<M_n\), odd order | One negative circle |
| \(K=M_n\), odd order | One negative profile |
| \(K>M_n\) | Empty |

Every profile in this table belongs to a component whose closure
meets Kerr as \(K\) varies. In particular, a circle at one level
does not demonstrate detachment. Any detached component at a listed
order lies strictly below \(L_n\).

### Exact overlap of neighboring intervals

Orders zero and one overlap on \((0,K_0)\), with one arc per sign
at **each** order. Orders one and two overlap on \((0,K_1)\)
below the order-one resonance, so all three orders have this count
on \((0,K_0)\). The order-two count continues across the
order-one peak. Orders two and three overlap on \((0,K_2)\),
so all four have one arc per sign on \((0,K_0)\).
The prescribed-slope intervals at orders zero through three remain
separated since \(K_0<L'_1,\ M_1<L'_2,\ K_2<L'_3\).
For the remaining angular cutoffs the following alternatives are sharp.
\[
 \begin{array}{ll}
 M_n<L_{n+1} & 3\le n\le1\,499\,997,\\
 L_{n+1}<K_n & n\ge1\,499\,998.
 \end{array}
\]
In the first case every lower order is absent throughout the
order-\((n+1)\) interval. In the second case both tables apply
simultaneously on a nonempty interval below \(K_n\). This threshold
depends on the widths proved here. It gives **no all-angle
connectivity cutoff**.

Here is an exact check. Write \(d=1-K_n/K_{n+1}\). In the first
case \(d>w_{n+1}+225/\ell^9\). By the bounds in §3,
\(M_n\le K_n e^{225/\ell^9}< K_n/(1-225/\ell^9)\).
Thus \(M_n<K_{n+1}(1-w_{n+1})\le L_{n+1}\).
In the second case \(K_{n+1}/K_n-1<w_{n+1}\), which implies
\(\log(K_{n+1}/K_n)<w_{n+1}\).

The [polynomial verifier](adjacent_caps.py) checks \(n=0,1,2\) separately
and \(n=3,\ldots,6\) directly. For \(10\le\ell\le1\,500\,000\)
it takes the numerator and denominator of
\(d-w_{n+1}-225/\ell^9\) after cancellation, of degrees 33 and 37.
For each degree \(D\) polynomial \(p\), every coefficient of
\((1+x)^D p(10+1\,499\,990x/(1+x))\) is strictly positive.
It checks the upper endpoint too. For \(\ell\ge1\,500\,001\)
both polynomials for \(w_{n+1}-(K_{n+1}/K_n-1)\), of degrees
20 and 24, have strictly positive coefficients after shifting
the variable by \(1\,500\,001\). See [the replay](adjacent_caps_replay.txt).
The [Lean proof](LEAN_PROJECTION.md#11-overlap-of-consecutive-orders)
independently verifies the large-order inequalities, including the exponentials.

For \(n\ge197\) and \(K\ge K_n\), the [spacing estimate](THRESHOLD_OVERLAP.md)
also guarantees the tables through order
\(n+\lfloor(n+3)/1\,600\,000\rfloor\), which can include many
additional orders.

At order one the [global enclosure](ONE_GLOBAL.md) gives
\[
\begin{aligned}
 .038491635135752570366404956442226383931239
 &< M_1=C_1\\
 &<.038491635135752570366404956442226383931244 .
\end{aligned}
\]
This includes the possibility of all lower components in the
maximization. It imposes no connectedness hypothesis.

## 3. Reproducible maximum values

The rigorous gain bounds for odd orders are
\[
 \begin{array}{ll}
 80.81<\ell^9\log(M_n/K_n)<80.82 & (n=1),\\
 102.19<\ell^9\log(M_n/K_n)<102.20 & (n=3),\\
 117.78<\ell^9\log(M_n/K_n)<117.79 & (n=5),\\
 129.15<\ell^9\log(M_n/K_n)<129.17 & (n=7),\\
 137.70<\ell^9\log(M_n/K_n)<137.74 & (n=9),\\
 140<\ell^9\log(M_n/K_n)<200 & (11\le n\le195),\\
 165<\ell^9\log(M_n/K_n)<225 & (n\ge197).
 \end{array}
\]
The [98-row CSV](odd_maxima.csv) stores strict rational lower and
upper bounds on \(M_n\) itself. Read the decimal strings as exact
rationals. The widest interval is at order 13 and has width
\(6.14057641445127\cdot10^{-28}\). For example,
\[
\begin{aligned}
 0.043870682248587877113987813878180385884708
 &< M_{13}\\
 &<0.043870682248587877113987814492238027329835 .
\end{aligned}
\]

[The generator](peak_table.py) uses [the order-one axial bound](ONE_GLOBAL.md#2-enclosing-the-peak-by-rational-arithmetic)
at degree 64. It encloses the other log gains by the
[convergent axial formula](ODD_EXTEND.md#7-certified-odd-maxima-and-replay)
at degrees 36, 30, 24, 21 and 19 for orders 3, 5, 7, 9 and 11 and degrees
15, 10 and 7 for the groups
13–23, 25–43 and 45–195.
For each rational endpoint \(0<z<10^{-3}\) of a log bracket, use
\[
 0< e^z-\sum_{i=0}^{11}z^i/i!
    <\frac{z^{12}}{12!}\frac1{1-z/13}.
\]
The ratios after the first omitted term are at most \(z/13\),
strictly smaller thereafter. Multiplication by \(K_n\) and outward
rounding to 42 places preserve the strict bounds. Regeneration
checks every row against the stored bytes and each width against
\(10^{-27}\).

The [calculator](angular_orders.py) uses rational comparisons
and a digest-checked table. Optional higher Taylor degrees refine
ambiguous queries. If an input falls inside a bracket, the
calculator can report unresolved precision. An exact equality at
an odd maximum has the point fiber in the mathematical table.

At a rational \(0<K<32/729\) it also reports **the entire range**
of orders \(i\) satisfying \(L_i\le K<K_i\). Each of these orders
has one open arc of each sign. To see that this is an interval
of integers, note that \(L_i\) increases to \(32/729\), strictly from
order three onwards. Use \(L_0=L_1=L_2=L_3=0<L_4\) and the strict separations in §2. From
order seven onward both \(K_i\) and the exponential factor increase.
Starting at the last seed not exceeding the input (index \(-1\) if
there is none), the calculator doubles the index increment and
bisects to find the last covered order. The comparison with each
exponential endpoint uses rational bounds for the logarithm. At
\(K=K_{3\,500\,000}\), for example, this gives orders
3,500,001 and 3,500,002. Above the last covered order, occurrence
of both signs is known but this interval test gives no exact count.

~~~sh
python3 -B angular_orders.py 1/1000 --order 0
python3 -B angular_orders.py 1/1000000 --order 1
python3 -B angular_orders.py 1/1000000 --order 2
python3 -B research/detached/zero_ratio.py 1/400 3
python3 -B angular_orders.py 323433/11764900 --order 0
python3 -B angular_orders.py 332173981728/7984925229121 --order 2
python3 -B angular_orders.py 5021146473/130516915360 --order 1
python3 -B angular_orders.py 0.03849
python3 -B angular_orders.py 0.04276568038184674045188
python3 -B angular_orders.py 0.0438706822485878771139878138
python3 -B angular_orders.py 0.0438706822485878771139878146
python3 -B odd_maximum.py 1 --degree 64
python3 -B odd_maximum.py 13 15 --degree 7
python3 -B angular_orders.py 0.0438957464675725351167 --degree 5
~~~

## 4. What holds over the entire angular range

Two quantitative estimates apply even near \(K=0\) and \(K=32/729\).
For \(0<\epsilon\le1\) and \(T\ge1\), the [passage theorem](EFFECTIVE_BAND.md)
gives an interval of length \(T\) with five errors below
\(\epsilon\) once \(n\ge6\cdot10^{11}T\epsilon^{-5}\).
The [interior comparison](EFFECTIVE_CORE.md) gives one connected
interval on which a single limiting trajectory approximates the
profile within \(\epsilon\) if \(n\ge10^{28}\epsilon^{-4}\).
This interval contains all but at most \(6\cdot10^{27}\epsilon^{-4}\)
mode zeros. A change of variables cancels the linear forcing in the
radial equation even when the two limiting equilibria coalesce.
Neither result controls the derivatives of the two end matches.

The [scaled estimate](SCALED_CORE.md) gives stronger control when
\(n\gamma\ge10^{14}\), where \(\gamma=\sqrt{3m-1}\) for the upper
homogeneous root \(m\). A single interval of scaled length at least
\(n\gamma/2\) contains all but \(4\cdot10^{13}/\gamma\) mode zeros.
The log warp error and its proper-distance derivative are each below
\(10^{-36}\gamma^2\). This condition depends on the angular level.
It gives no uniform order cutoff as \(\gamma\to0\), and control of
the two endpoint maps remains necessary.

The [interior transfer proof](EFFECTIVE_TRANSFER.md) now gives a
segment of scaled length \(T\ge n\gamma/4\) on which the terminal
angle increases strictly with length and with the initial angle
at the specified fixed data. The two matching coordinates have
nonsingular Jacobian with respect to length and terminal derivative.
[Matching to the outgoing axis](EFFECTIVE_ENDS.md) is now
quantitative for at least one end when
\(n\gamma\ge\max(10^{14},5000\log M)\), where \(M=10^{220}\gamma^{-10}\).

The [two-sided matching theorem](EFFECTIVE_STRIP.md) and
[attachment proof](STRIP_ATTACHMENT.md) give an explicit count
for \(N=n\gamma\ge\max(10^{15},50000\log M)\). Set
\(\omega=\sqrt{25-35m}/2,\ A_n=\pi N/\omega\).
At every prescribed log slope ratio
\[
 |\log(a_R/a_L)|\le A_n-2\cdot10^{14}-4000\log M
\]
there is one profile per sign, both attached to Kerr. The interval
includes \(|\log(a_R/a_L)|\le1.44N\). Any detached profile at
such an order and angular level must be outside this interval and
still satisfy \(|\log(a_R/a_L)|<A_n+5\cdot10^{13}+\log(1/K)/2\).
In this same range of \(N\), [the incoming match](EFFECTIVE_INCOMING.md)
gives a further necessary condition at the smaller-slope axis.
In volume coordinates on \([0,1]\) starting at that axis,
\[
                     |G'''(0)/G(0)|>\exp(3.1N).
\]
This includes arbitrarily small positive \(K\). Excluding profiles
with very large endpoint derivatives and controlling smaller
\(N\), especially as \(\gamma\to0\), remain necessary for this
approach to yield a numerical cutoff.

The [axis estimate](EFFECTIVE_AXIS.md) bounds the rescaled height and
warp uniformly over the entire interval for \(0<\gamma\le10^{-16}\).
For \(0<\gamma\le10^{-320}\) it gives the squared oval equation at
both axes up to \(10^{60}\gamma^{1/4}\), with a correction for
the minimum height. It allows short profiles. For the much smaller range \(0<\gamma\le\exp(-10^{30})\)
the [long-case estimates](LONG_CAP.md) and
[bounded-case proof](BOUNDED_CAP.md) supply the derivatives
and exclude all additional angular critical points and all
detached profiles, at every order. This gives the full angular
diagram in that strip. The separate prescribed-slope counts are
only claimed on their previously certified ranges.

The [warp crossing theorem](WARP_CROSSING.md) gives
\(\min G<m_n<\max G\) at every order. On \([0,1]\) any compact
detached component must violate at least one of
\[
 |G-m_n|\le b_n^{3/2}/10,\qquad
 \sqrt Q\,|G'/G|\le b_n^{3/2}/5,\qquad
 Q|G''/G|\le b_n^2/5
\]
somewhere. In particular this test applies to every possible detached
component through order eleven, where compactness is known.

There are also [tests using only the oscillation](WARP_AMPLITUDE.md).
Write \(\omega=\max G-\min G\). On every compact detached
component, some profile has \(\omega>b_n^2/k\), with denominators
\(17,13,10,9,8,7,6\) starting at orders \(0,1,2,3,5,8,20\).
Every point of a detached component at any order with a width
in §2 satisfies \(\omega>\min(10^{-6}b_n,w_n/(23b_n))\).
A stronger [variance criterion at every order](ALL_ATTACHMENT.md)
applies pointwise to any detached component. In terms of the
standard deviation \(\sigma\) in the volume coordinate, every such
point satisfies \(\sigma>3/98\) at [order zero](ZERO_BLOCKS.md) and
\[
  \frac{\sigma}{b_nm_n}>
  \begin{cases}
   .185& n=1,\\
   .44/\ell& n=2,\\
   .48/\ell& n=3,\\
   .52/\ell& n=4,\\
   .54/\ell& n=5,6,\\
   .60/\ell& 7\le n\le16,\\
   .72/\ell& n\ge17 .
  \end{cases}
\]
Here \(\omega\ge 2\sigma\). If the variance bound for attachment
holds even at one point, the construction gives a path to Kerr
preserving the difference of axis slopes and allowing \(K\) to vary.

The [affine comparison](EFFECTIVE_AFFINE.md) lets the tilt vary.
In the ordered normalization on \([-1,1]\), put \(m=\langle G\rangle\),
\(a=3\langle xG\rangle\) and \(d=\langle|G-m-ax|\rangle\), with
averages in \(dx/2\). For \(d\le\exp(-80\,000\,000(n+1))\) there is
a path to Kerr, at fixed \(K\) when \(K<K_n\). Thus every detached
profile must have mean absolute distance to **every** affine function
greater than \(\exp(-81\,000\,000(n+1))\). This explicit lower
bound is very small, but works even for extreme tilt.

On \([0,1]\), the [curvature comparison](CURVATURE_COMPARISON.md)
rules out a non-affine order-\(n\) profile with inward slopes \(a,b\)
if \(a+b\ge1+7/(3n+10)\), irrespective of \(K\).
It also restricts possible variations on a compact detached
component. It leaves open the existence of such a component.

## 5. Proof checks and remaining work

Run from this directory with Python 3, assertions enabled, SymPy
and python-flint. The matrix checks require a C++17 compiler.
The [order-two](research/detached/order_two/README.md#reproduce-the-checks)
and [order-three](research/detached/order_three/README.md#reproduce-the-checks)
commands below check records. To repeat their integrations use <code>--jobs 8</code>
in place of <code>--records-only</code> with C++20 Clang.
The replays used SymPy 1.14.0 and python-flint
0.6.0. Use fresh output paths for the two comparisons.

~~~sh
python3 -B threshold_overlap.py
python3 -B overlap_slope.py
python3 -B adjacent_caps.py
python3 -B research/detached/order_two/connectivity.py --records-only
python3 -B research/detached/order_three/connectivity.py --records-only
python3 -B effective_axis.py
python3 -B effective_affine.py
python3 -B effective_band.py
python3 -B effective_core.py
python3 -B scaled_core.py
python3 -B effective_transfer.py
python3 -B effective_ends.py
python3 -B effective_strip.py
python3 -B strip_attachment.py
python3 -B zero_attachment.py
python3 -B zero_disk.py
python3 -B zero_wide.py
python3 -B zero_schur.py
python3 -B research/detached/verify_zero.py --jobs 16
python3 -B research/detached/positive_orders/verify_one.py --jobs 16
python3 -B research/detached/positive_orders/verify_negative.py --jobs 16
python3 -B research/detached/positive_orders/verify_positive.py --jobs 16
python3 -B research/detached/positive_orders/next_verify.py --jobs 16
python3 -B research/detached/positive_orders/verify_sections.py --jobs 16
python3 -B research/detached/positive_orders/verify_symmetric.py --jobs 16
python3 -B research/detached/slope_counts/verify.py
python3 -B research/detached/slope_counts/integer_check.py
python3 -B research/detached/verify_zero_faces.py --jobs 16
python3 -B research/detached/verify_zero_strip.py --jobs 10
python3 -B research/detached/verify_zero_ratio.py
python3 -B research/detached/slope_counts/local.py --jobs 4
python3 -B zero_range.py
python3 -B zero_blocks.py
python3 -B two_disk.py
python3 -B two_moment.py
python3 -B cut_transversality.py
python3 -B finite_vertices.py
python3 -B all_attachment.py
python3 -B even_attachment.py
python3 -B even_disk.py
python3 -B even_disk_jets.py
python3 -B effective_incoming.py
python3 -B verify_warp_crossing.py
python3 -B verify_warp_amplitude.py
python3 -B low_even.py
python3 -B one_phase.py
python3 -B one_disk.py
python3 -B one_attachment.py
python3 -B one_capture.py
python3 -B one_variance.py
python3 -B one_comparison.py --jobs 4
python3 -B one_matrix_audit.py
python3 -B one_wide.py --jobs 4
python3 -B five_jacobi.py --order 3 --jobs 4
python3 -B three_bound.py
python3 -B three_shift.py
python3 -B three_operators.py
python3 -B three_volume.py
python3 -B three_wide.py
python3 -B three_enlarged.py
python3 -B three_path.py
python3 -B five_jacobi.py --jobs 4
python3 -B five_bound.py
python3 -B five_enlarged.py
python3 -B five_global.py
python3 -B detach_finite.py --audit
python3 -B detach_finite.py --jobs 2 > fresh_finite.txt
cmp fresh_finite.txt detach_finite_replay.txt
python3 -B verify_medium_phase.py
python3 -B five_path.py
python3 -B five_separation.py
python3 -B five_ratio.py
python3 -B even_bands.py
python3 -B seven_bound.py
python3 -B seven_capture.py
python3 -B seven_peak.py
python3 -B nine_bound.py
python3 -B nine_peak.py
python3 -B odd_extend_verify.py --jobs 4 --record fresh_orders.txt
python3 -B finite_wide.py
cmp fresh_orders.txt odd_extend_table.txt
python3 -B eleven_bound.py
python3 -B eleven_capture.py
python3 -B eleven_peak.py
python3 -B detach_finite_jets.py
python3 -B peak_table.py --jobs 4
python3 -B verify_angular_orders.py
python3 -B lean/verify_projection.py
~~~

The [degree-62 replay](zero_wide_replay.txt) records the nine
generated matrix tests and checks both axes on 63 exact rays.
The [larger order-zero disk](zero_schur_replay.txt) uses eleven
comparisons and 81 rays. The independent [attachment proof](zero_blocks_replay.txt)
uses 104 accepted boxes. At order two the
[new replay](two_moment_replay.txt) checks the phase moment
and both Taylor calculations. The [earlier check](two_disk_replay.txt) covers the
three matrix tests, chart bounds and exact jets on 45 rays.
See also the [all-order variance estimates](all_attachment_replay.txt)
and [incoming algebra and scalar checks](effective_incoming_replay.txt).
For orders four and six the [restricted matrices](even_attachment_replay.txt),
[projection estimates](even_disk_replay.txt) and [Taylor checks](even_disk_jets_replay.txt)
give the wider counts.

The [order-zero replay](zero_disk_replay.txt) checks the jets on
47 rays, including both endpoint evaluations and agreement with
the independent quadratic form. The [variance calculation](zero_attachment_replay.txt)
uses the retained entropy estimate from the 3,387,412-visit
order-zero part of the low even proof.

At order one the [phase replay](one_phase_replay.txt) uses
9,209,371 compact and 219 exterior boxes. The [disk estimates](one_disk_replay.txt),
[confinement calculation](one_capture_replay.txt) and
[variance bound](one_variance_replay.txt) have separate checks.
The [mean comparison](one_comparison_replay.txt) visits 4,096,624
boxes. The [separate algebra check](one_matrix_audit_replay.txt)
reconstructs all 60 independent entries of the 20 symmetric matrices.
The [wider comparison](one_wide_replay.txt) checks ten additional
endpoint matrices in 1,229,224 box visits.
At order three see the [volume replay](three_volume_replay.txt)
and the [enlarged chart replay](three_enlarged_replay.txt).
The [interior transfer replay](effective_transfer_replay.txt) checks
the constants in the analytic estimates.

The [lower even replay](low_even_replay.txt) visits 13,385,244 boxes.
The two resonant matrix checks visit [2,235,574 at order three](three_jacobi_replay.txt)
and [2,947,028 at order five](five_jacobi_replay.txt). Their analytic
consequences are documented in [the order-three global proof](THREE_GLOBAL.md)
and [the order-five global proof](FIVE_GLOBAL.md).

The [even replay](detach_finite_replay.txt) records 17,951,826 box
visits. Its audit alone checks digests and saved counts. The
[184-order replay](odd_extend_replay.txt) records the digest of the
[Hessian and gain table](odd_extend_table.txt). Order 11 has separate
[confinement](eleven_bound_replay.txt), [capture](eleven_capture_replay.txt)
and [curvature](eleven_peak_replay.txt) checks.
At order 9 the [confinement proof](NINE_BOUND.md) and
[chart proof](NINE_PEAK.md) have separate replays for
[confinement](nine_bound_replay.txt) and [curvature](nine_peak_replay.txt).
Order 7 has separate
[confinement](SEVEN_BOUND.md), [capture](SEVEN_CAPTURE.md)
and [chart](SEVEN_PEAK.md) proofs with corresponding replays for
[confinement](seven_bound_replay.txt), [capture](seven_capture_replay.txt)
and [curvature](seven_peak_replay.txt). The [even replay](even_bands_replay.txt)
covers all three wider bands.
[Separate checks](detach_finite_jets.py) compare the odd linear
terms and even quadratic polynomials with independent Legendre
formulas. See also the [overlap replay](threshold_overlap_replay.txt)
and [maximum and classifier checks](peak_table_replay.txt).

New replays cover [order three](three_wide_replay.txt),
[10,243 slabs at 187 orders](finite_wide_replay.txt),
[high-order directional curvature](overlap_slope_replay.txt),
[the affine comparison](effective_affine_replay.txt) and
[the axis bounds](effective_axis_replay.txt). These arithmetic
checks rely on the analytic arguments in the linked proofs.

[The Lean results](LEAN_PROJECTION.md) establish the signed graph
and compact-band steps, the one-dimensional maximum enclosure,
the long-passage deduction, the order-five radius and annulus
estimates, and the order-three annulus, global maximum and attachment
deductions under stated hypotheses. They also cover two order-one
error certificates, conditional mean and variance bounds, and the
deduction of attachment from a path and slope uniqueness.
The [Lean slope proofs](lean/ZERO_SLOPE.md) verify the six-state growth
argument and direct log-ratio estimates under explicit endpoint and
interval hypotheses. The [fixed-slope Lean proofs](lean/ZERO_CONE.md) cover the variation
bounds and panel coverage used at order zero. The adaptive interval
enclosures and global identification of the flow remain outside Lean.
The [order-zero results](LEAN_PROJECTION.md#9-order-zero) include
the integral comparison and radius deductions for the earlier
interval, and the degree-62 mean and annulus deductions for the
larger interval, all under explicit hypotheses. The
[high-order slope results](LEAN_PROJECTION.md#10-high-order-slope-counts)
prove the disk derivative estimates and two transverse crossings
given the chart comparisons and a degree-one lift. The
[replay](lean/results/full_projection.txt) checks 252 named declarations
in 39 modules in Lean and Nanoda. See also [the conditional shooting and root selection theorems](LEAN_PROJECTION.md#12-shooting-and-fixed-axis-values). [The endpoint modules](LEAN_PROJECTION.md#13-endpoint-integral-equations)
prove contraction, holomorphy in time, a normalized Taylor bound
and recovery by the inverse integral operator.
The [flow modules](LEAN_PROJECTION.md#15-polynomial-coefficients-and-finite-grids)
prove the coefficient recurrence, one-step error control and
propagation across a finite grid under numerical bounds and
inclusion hypotheses. The construction of the charts,
interval matrix positivity, derivation of the required analytic
inputs and global geometric arguments still require external proofs.

The [all-angle theorem](FULL_PROJECTION.md) gives an eventual
order bound. Its numerical evaluation needs effective estimates
for the small-\(K\) strip and the compact matching neighborhoods
up to the [upper strip with a uniform bound](BOUNDED_CAP.md#7-a-uniform-order-bound-on-a-larger-strip).
For \(n\ge10^{5\cdot10^{29}}\) the remaining numerical estimates
need only handle \(\gamma>\exp(-10^{16})\).
The [finite vertex test](FINITE_VERTICES.md) excludes all three
corners where two axis jets are at most \(2^{-41}\). It reduces
the [incoming cut estimate](CUT_TRANSVERSALITY.md) to ordinary
partial derivatives with respect to two nonvanishing jets over a
bounded interval. The lower bound required in §5 remains unknown. No lower-order detached
component has been found. Excluding all such components
and counting the lower angular fibers at all exceptional orders
remain open.
