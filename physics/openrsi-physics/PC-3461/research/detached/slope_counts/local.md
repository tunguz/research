# Order zero at prescribed slope by local Legendre projection

15 December 2026 · Computer-assisted proof outside Lean

Normalize \(\Lambda=-1, c=1\), fix the volume coordinate in
\([-1,1]\) and retain the order of the axes. Write
\(J=\log(k_R/k_L)\), \(K_0=3267/117649\), and use the sign
of \(W=G'''/G\) on the left.

## Upper range

For **every** \(K_0/4\le K<K_0\), the [prescribed-slope table](README.md)
holds for every real \(J\). There is one nondegenerate maximum
\(r_*(K)>0\) and one nondegenerate minimum \(-r_*(K)\) on the
completed circle. The positive affine mark is \(r_a(K)\).
Both marks are regular ratio points and \(dr_*/dK<0\).
For clarity, the counts below exclude both affine points.

| Prescribed log ratio | Number | Sign |
|---|---:|---|
| \(\lvert J\rvert<r_a\) | 2 | One of each |
| \(\lvert J\rvert=r_a\) | 1 | \(-\operatorname{sgn} J\) |
| \(r_a<\lvert J\rvert<r_*\) | 2 | Both \(-\operatorname{sgn} J\) |
| \(\lvert J\rvert=r_*\) | 1 | \(-\operatorname{sgn} J\) |
| \(\lvert J\rvert>r_*\) | 0 | |

The following are strict enclosures for the reciprocal slope ratios.
\[
 \begin{aligned}
 .351&<\exp(-r_a(K_0/4))<.354,\\
 .24&<\exp(-r_*(K_0/4))<.27,\\
 &\exp(-r_*(K_0/2))<.4 .
 \end{aligned}
\]
In particular at **each** \(0<|J|\le\log(100/27)\) the global
order-zero maximum of \(K\) is attained by a unique non-affine
profile of sign \(-\operatorname{sgn}J\). The critical value
\(r_*\) decreases continuously to zero and reaches these ratios
strictly above \(K_0/4\). No lower level can compete.

The proof uses [order-zero connectivity](../../../ORDER_ZERO_CONNECTIVITY.md)
and the [earlier upper quarter](README.md). It does not require
any small-\(K\) slope results.

## Same-sign quadrant

There is an additional statement for **every** \(0<K<K_0\).
At a non-affine profile with \(WJ>0\), the log ratio is a regular
function on the angular circle. At any specified \(0<|J|<r_a(K)\)
there is exactly one such profile, and none for \(|J|\ge r_a(K)\).

This second statement additionally uses the independent
[equal-slope proof](../zero_strip.md#equal-slopes) that \(J=0\)
is regular and occurs once per sign. Its role is to identify the
part of each physical circle accessible inside the quadrant. No
estimate at small nonzero ratios is needed here.

## 1. Two regions of analytic continuation

Use the [Legendre variables](../../../ZERO_ATTACHMENT.md#1-a-chart-using-two-warp-coefficients)
with \(b=5/14, m=3/14, q=9/14, A=1-x^2\) and averages in \(dx/2\).
Let \(E=(G/m-1)/b\), \(Q=bA(1+\nu_E)\), \((A\nu_E)''=2qE\) with
Dirichlet data for \(A\nu_E\). Denote the Legendre coefficients
of \(E\) at \(0,1,3\) by \(h,s,z\), respectively. The ratio is
given by
\[
 H=1-qh,\qquad X=s/H,\qquad
 J=-2\operatorname{arctanh}(qX/\sqrt3).
\]
In particular \(s\) has sign opposite to \(J\). Order zero gives
\(\operatorname{sgn}z=\operatorname{sgn}W\) since
\(\sqrt{720}z=\langle A^3p_{33} E'''\rangle\),
\(p_{33}>0\) and \(E'''=GW/(mb)\).
Both \(s,z\) change sign under reflection.

The [verifier](local.cpp) constructs a real analytic Legendre
graph of the fields, including the mean \(h\), over both closed
parameter regions. It evaluates the analytic function \(K/K_0\)
throughout the first region. In the second region the verifier
can skip that evaluation on any cell already excluded by a
strictly negative endpoint warp, as explained in §5. At the
origin both graphs agree with the local physical sheet. Details
of the checks are in §§3–6.

* For the first region, in units of \(1/64\), take the strips
  \(a_{i-1}\le64s\le a_i,\ -u_i\le64z\le v_i\) in the table
  and their reflections, starting at \(a_0=0\).
  On the entire outer boundary the computed \(K/K_0\) is strictly
  below \(1/4\).
* For the second, take \(0\le64s\le104, -52\le64z\le0\).
  On both outer edges \(64s=104\) and \(64z=-52\) at least
  one of \(G(1),G(-1)\) is strictly negative.

| \(a_i\) | \(u_i\) | \(v_i\) |
|---:|---:|---:|
| 48 | 41 | 41 |
| 60 | 39 | 40 |
| 68 | 35 | 40 |
| 76 | 30 | 39 |
| 80 | 22 | 38 |
| 84 | 17 | 36 |
| 86 | 9 | 35 |
| 88 | 6 | 33 |
| 89 | 4 | 32 |
| 90 | 4 | 31 |
| 91 | 4 | 30 |
| 92 | 4 | 28 |

The [continuation argument](README.md#1-the-continuation-argument)
now applies to the first region. Every physical profile on the
indicated levels has a path from the seed in that range, using
the affine marks and then its circle. On the completed analytic
surface, equality with the graph for \(E\) and \(K\) extends
along that path by analytic continuation up to a first boundary
hit. The boundary inequality precludes any such hit. Moreover
\((s,z)\) are local coordinates. A variation killing both
coordinates kills \(E\), hence \(G\), then \(Q\) by the Dirichlet
equation, and thus all initial data. The same conclusion holds
at the marks by the local tilt and amplitude parametrization.

For the second region, move from the seed along the affine mark
\(s>0,z=0\) to the desired level. The local graphs extend to
neighborhoods of the edges. Their agreement therefore continues
also along this path. Next use the open arc \(z<0\). Starting at
the negative log-ratio mark it has exactly one point with \(s=0\)
and ends at the other mark, by the equal-slope result. The part
with \(s>0\) is a connected interval, and its path from the first
mark stays in the quadrant. On neither path can the physical
profile reach either outer edge since both endpoint warps are
positive. This gives the asserted capture, including the same-sign
profiles with \(W>0\) by reflection.

## 2. Tests for stationary ratios

On cells relevant to either result, the proof checks \(H>0\) and
\(D=H+qsh_s>0\), so \(X_s=D/H^2>0\). In the local coordinates
\((X,z)\), put \(k=K/K_0\). The code evaluates
\[
 v=-qsh_z/D,\qquad u=(v,1),\qquad
 k_z|_X=dk[u],\qquad
 k_{zz}|_X=d^2k[u,u]-k_s(qs/D)d^2h[u,u].
\]
Indeed \(s=X(1-qh)\), and differentiating twice gives the last
correction. At a stationary ratio on a regular angular circle,
\(k_z|_X=0\) and \(k_X|_z\ne0\). The second derivative of \(X\)
on the circle is then \(-k_{zz}|_X/(k_X|_z)\).

In the first region each cell has \(k<1/4\), or passes the
coordinate tests and either \(k_z|_X\ne0\) or \(k_{zz}|_X<0\).
Thus every stationary point is nondegenerate. The
[counting argument](README.md#2-counting-the-critical-points)
applies throughout by compactness on closed positive subbands.
In particular both extrema persist, the positive maximum is strictly
decreasing, and the signs on leaving the two marks remain unchanged.
At \(k=1/4\) the checker requires the claimed interval for
\((\sqrt3-qX)/(\sqrt3+qX)\) when \(z=0\) is possible and the
other interval when \(k_z|_X=0\) is possible. At \(k=1/2\) it
checks the additional upper bound in the latter case. The checker
uses \(s\ge0\), where this quotient is \(\exp(-|J|)\).

In the second region each cell either proves one endpoint warp negative,
or passes the coordinate tests and either \(k_z|_X\ne0\) or
\(k_{zz}|_X\ne0\). Both signs of the curvature are allowed. This
is useful near the exceptional saddle at \(K=0\). On any closed
subband of \(0<K<K_0\), a stationary point in the open quadrant
can neither appear nor disappear. It cannot reach a mark by
[affine regularity](../../../AFFINE_SIGN.md#5-exact-signed-counts-throughout-the-upper-strip)
or cross \(J=0\) by the independent proof. The implicit function
theorem and compactness then give local constancy of the count.
It is zero near the seed. Consequently the whole arc from the mark
to \(J=0\) is strictly monotone, as required.

## 3. An infinite-dimensional projection with two tails

Use \(p_{ij}=\sqrt{2i+1}P_i^{(j)}/k_{ij}\),
\(k_{ij}^2=(i+j)!/(i-j)!\), and the norm
\(\|f\|_j^2=\langle A^j|f|^2\rangle\).
Set \(W=b\sqrt{720}\,z w\) on the local physical sheet.
The unknowns are the coefficients of \(E\) in weight zero and
of \(w\) in weight three, including the two prescribed entries
\(E_1=s,E_3=z\). With the
[bilinear maps](../../../ZERO_ATTACHMENT.md#1-a-chart-using-two-warp-coefficients)
\(D_0,F,T,R\) (here \(D_0\) denotes the map called \(D\) there),
use the [undivided projection](../zero_radial.md#a-triangular-series-with-no-amplitude-denominator)
\[
 \begin{aligned}
 E_0^+&=E_0-D_0(E,w), & w_3^+&=1-b(R_3-D_0)(E,w),\\
 E_1^+&=s,\quad E_3^+=z, & w_i^+&=F_i(E,w)\quad(i\ge4),\\
 E_i^+&=E_3 T_i(E,w)\quad(i=2\text{ or }i\ge4).
 \end{aligned}                                                   \tag{1}
\]
At \(s=z=0\) the only fixed point has \(E=0,w=p_{33}\).
Indeed all nonconstant warp coefficients vanish, then \(w_3=1\)
and \(D_0=0\) forces \(E_0=0\). The normalized mode and warp
of the homogeneous germ solve (1), so local uniqueness identifies
the graph there.

Keep all spatial indices below \(N\) explicitly, with \(N=28\)
for the first region and \(N=20\) for the second. The remaining
two blocks have Hilbert norms
\[
 Z=\|E_{\ge N}'''\|_3/\sqrt{720},\qquad U=\|w_{\ge N}\|_3.
\]
Consequently \(\|E_{\ge N}\|\le\kappa Z\) and
\(\|E_{\ge N}\|_\infty\le M Z\), where
\[
 \kappa=\sqrt{720}/k_{N3},\qquad M=\kappa\sqrt{N(N+3)/2}.
\]
This follows from the Legendre supremum bound, Cauchy–Schwarz and
the [telescoping sum](../../../ZERO_BLOCKS.md#5-from-closed-boxes-to-a-path).
The high output of \(T\) in this norm has coefficients
\(F_i+bR_i\).

For all triples of spatial indices with at most one high index,
the [generator](local.py) uses exact rational integrals, including
the squared normalization factors. By the
[polynomial degree restrictions](../../../ZERO_BLOCKS.md#4-coefficient-bounds-and-capture)
the three degrees obey the triangle inequalities and their sum
is even. Thus any single high index is at most \(2N-2\).
For one high block, Cauchy–Schwarz uses the square root of the sum
of the squared entries in that index. A high warp input gains the
factor \(\kappa\). For two high inputs and a low output use
\(1.24,1.74,.6,2.05\) times \(\kappa\) for
\(D_0,T,b(R_3-D_0),F\), respectively, by the
[global bounds](../../../ZERO_ATTACHMENT.md#bounds-for-the-bilinear-maps).

For a high output and at least one high input put
\(c_i=i(i+1)-6,\ g_i=c_i-6\), and
\[
 \begin{split}
 \alpha&=(q c_N+6b)/g_N,\\
 \sigma&=\sqrt{(.372 c_N/g_N)^2+4(.743)^2 c_N/g_N^2}
 +\sqrt{\sum_{i=N}^{150}(6b)^2(2i+1)/(2g_i^2)+5/150^2}.
 \end{split}
\]
On a constant first argument the high \(F\) multipliers are in
\([q,\alpha]\). On a centered argument, the
[paired Dirichlet estimate](../../../ZERO_BLOCKS.md#3-isolating-the-first-mode-coefficient)
starting at \(N\) gives the constant \(\sigma\). With
\(L=E_{<N}\), \(f=\alpha|h|+\sigma\|L-h\|\) and
\(g=\sigma\kappa\), the total of these terms is bounded by
\[
             fU+gZ(\|w_{<N}\|_3+U).
\]
For \(T\) replace \(f,g\) by \(f+.358\|L\|_\infty,g+.358M\),
using Bessel on \(R_i\) and the sum of the individual Legendre
supremum bounds on \(L\). Bilinearity gives the corresponding
one-column derivative bounds by inserting a unit argument in
the differentiated slot. These estimates make (1) an analytic
map on the product of the finite coordinates and the two Hilbert
spaces.

## 4. Validating and gluing the local solutions

Write \(y=(E,w)\) and let \(R(y;s,z)\) be the right side of
(1) minus \(y\). Ordinary Newton steps on the finite truncation
give a trial center \(y_c\) with zero tails and a trial finite
matrix approximating \((-R_y)^{-1}\). Extend that matrix block
diagonally to an operator \(B\) by identity on the high warp and
multiplication by \(d>0\) on the high mode. The first region
uses \(d=1\). In the second, take the binary value of
\(1/(1-.643\min(h_c,0))\). For the high mode acting on itself,
bound the part of \(I+BR_y\) from the identity and the constant
warp by
\[
   \max_{q\le a\le\alpha}|1-d+dah|.
\]
This uses the sign of the mean and is especially helpful near
the exceptional profile. The other terms are estimated as in §3.

For a closed parameter rectangle, let \(l\) bound the components
of \(BR(y_c;s,z)\) in absolute value or tail norm. On a product
of intervals and balls with center \(y_c\) and positive radii
\(r\), let \(C\) bound the block operator norms of \(I+BR_y\).
The only acceptance test for the contraction is
\[
                         l+C r<r
\]
component by component. Thus \(y\mapsto y+BR(y;s,z)\) is strictly
invariant and contractive for the maximum norm with weights \(r\).
Also \(BR_y\) is invertible by the Neumann series, so the finite
part of \(B\) is surjective, hence invertible. It follows that
the fixed point solves (1) and \(R_y\) is invertible. The analytic
implicit function theorem gives real analytic dependence in a
neighborhood of the closed rectangle.

For derivatives, solve \(-R_y u=f\) by the linear fixed point
\(u=Bf+(I+BR_y)u\). The same strict test, now with the residual
at a trial center for \(u\), encloses the solution. The first two
right sides are the unit vectors in rows 1 and 3, respectively.
Taking their solutions in the combination \((v,1)\) of §2 gives
a direction \(u\) in the full unknown. The next right side is
\(R_{yy}[u,u]\). For each bilinear row \(L\) of (1) this
is \(2L(u,u)\), with the fields in their corresponding slots.
For a row with the extra factor \(E_3\) it becomes
\[
        2\big(E_3 L(u,u)+u_3(L(y,u)+L(u,y))\big).
\]
This gives the second variation along a straight line of parameters,
before the fixed-ratio correction in §2.

Finally, the checker sorts all leaf edges by their supporting line.
For each overlap of positive length on opposite sides, it encloses
the convex hull of both solution boxes. On that hull it checks
\(Cr<r\) for some positive vector and a common preconditioner.
Two different roots at the same parameter would then violate the
mean-value inequality. The two graphs agree all along the overlap,
and by local invertibility they agree as analytic germs there.
Corners are covered by the chains of incident edges, since these
regions have no isolated contacts. In the first region the edges
at \(s=0\) are checked against the reflected boxes, with signs
\((-1)^i,(-1)^{i-3}\) on the warp and mode. This establishes a
single analytic continuation throughout each region.

## 5. The angular constant at the middle of the volume interval

There is a point-evaluation issue because \(U\) alone does not
bound \(w(0)\). Instead evaluate \(V=(1+\nu_E)w\) at zero by
the projected equation on the physical germ,
\[
 V_i=\frac{2}{\sqrt{c_i}}\langle A^3p_{i2}\nu_E'w\rangle
         +\frac6{c_i}(w_i+bR_i),\qquad i\ge3.                 \tag{2}
\]
This follows by eliminating \(E_i\) between the two projection
identities before forming (1). Use the right side as the analytic
continuation. No division by the mode amplitude occurs in (2).
At the center \(|p_{ij}(0)|\le2\) for \(0\le j\le3\).
Indeed for \(i-j\) even the square is
\((2i+1)4^{-i}\binom{i-j}{(i-j)/2}\binom{i+j}{(i+j)/2}\).
Its successive ratio at step two is at most one for \(j\ge1\)
since the denominator minus numerator is
\((2i+1)((i+2)^2-j^2)-(2i+5)((i+1)^2-j^2)=4j^2-1\),
and it starts below four. For \(j=0\), the elementary
\(\binom{2k}{k}/4^k\le1/\sqrt{2k+1}\) from the product formula
suffices. Odd parity vanishes.

For the warp tail, Cauchy–Schwarz therefore bounds the derivative
of order \(j=0,1,2\) at zero by
\[
 Z\sqrt{2880/((5-2j)(N-3)^{5-2j})}
\]
using \(k_{ij}^2/k_{i3}^2\le(i-2)^{-2(3-j)}\) and the integral
test. The corresponding bounds for \(\nu_E,\nu_E'\) are
\(.372\kappa Z,.743\kappa Z\) by the Dirichlet estimate.
For the linear tail of (2) use \(7U/(N-3)^{3/2}\), by the same
integral test on \(4/c_i^2\). For the bilinear terms,
\(\sum_{i\ge3}4/c_i<4\) by partial fractions and
\(\sum 4/c_i^2<1\) since \(c_i\ge6\).
Bessel in weights two and three gives the operator bound
\[
      (3\|E-h\|+2.2\|E\|_\infty)\,\|w\|_3.
\]
Indeed use \(4\cdot.743<3\) on the derivative term and
\(6b<2.2\) on the product. Apply the bound to the pairs with at
least one high input. All low-low entries are rational integrals
with the normalization factors, summed through output degree
\(j+k\) for input degrees \(j,k\). Absolute convergence follows
from the same bounds. On the smooth physical germ the expansion
gives the actual value at zero, since smooth data have rapidly
decaying coefficients by integration by parts in the weighted
Legendre equation.

With \(G,g=G',h_2=G'',Q,R=Q'\) evaluated at zero and
\(W=b\sqrt{720}z V(0)/(1+\nu_E(0))\), form
\[
 P=Rg+Qh_2-Qg^2/G+2G(1-G),\qquad L=g/G .
\]
Compute \(P'\) by \(R'=6G-2, h_2'=GW\). Then the
[conserved polynomial](../zero_radial.md#bounding-the-angular-tail-without-endpoint-evaluation)
is
\[
 K=G\big[R(2LP^2+PP')-Q(L^2P^2+LPP'+(P')^2)
                +(4-6G)P^2\big]-P^3 .
\]
The code uses interval values and first and second directional
derivatives for these operations. Denominators must exclude zero.
For the second region a negative endpoint warp can exclude the
profile before evaluating the angular constant. In that case only
the analytic graph of the fields is needed on the excluded cell. Formula (2) and the
conserved identity, after clearing the denominators, continue
along the actual path by analyticity, and the physical denominators
are always positive there.

## 6. Exact constants, interval arithmetic and replay

The [Python driver](local.py) derives the sparse tensors using
rational polynomial arithmetic. It rounds nonnegative bounds up,
with integer square roots scaled by \(2^{160}\), and compares
every transmitted upper bound as an exact binary rational.
Signed entries have form \(v\sqrt r\). For nonzero entries it
checks the sign and verifies the squared relative enclosure with
factors \((1\pm2^{-50})^2\) using fractions. All values are
passed as hexadecimal binary64 constants. The [C++ checker](local.cpp)
allows a relative radius \(2^{-48}\) on signed entries.

The binary64 interval operations are from the
[existing strict implementation](../../../TAIL_FACES.md#7-replay-and-rounding).
Positive sums outside those operations use the same outward
inflation \(1+2^{-38}\) plus \(2^{-900}\), also absorbing decimal
rounding in the positive upper constants. There are fewer than
512 elementary positive operations between inflations, including
in the contraction tests. The Euclidean norms add \(2^{-400}\)
after the square root to cover underflow in sums of squares.
The diagonal coefficient interval in §4 uses the larger range
from .642 to the upward-rounded \(\alpha\) with an extra
\(10^{-12}\) in the radius. No accuracy is required of the trial
iterates, inverse matrices or proposed radii. Only the subsequent
interval comparisons enter the proof.

Every initial cell has width \(1/64\) in each variable. An
inconclusive test requires all four closed children. The integer
grid has 14 further binary places, sufficient for exact dyadic
centers, edges and radii even at the imposed stop. Failure at that
stop aborts the proof. Run from the problem root with Python,
python-flint and clang++.

~~~sh
python3 -B research/detached/slope_counts/local.py --jobs 4
~~~

The options `--case upper` and `--case quadrant` run the tests
separately. The [replay](local_replay.txt) records the transition bounds and
the following totals.

| Region | Accepted leaves | Rejected by physical bounds or level | Nonzero first derivative | Nonzero curvature | Joined edges |
|---|---:|---:|---:|---:|---:|
| Upper | 106,361 | 6,544 | 71,900 | 27,917 | 213,194 |
| Same sign | 81,059 | 3,262 | 74,496 | 3,301 | 162,688 |

The three middle columns partition the accepted leaves. A leaf
can contain no physical profile. The computations supply
local analytic estimates. The previously proved circle, compactness
and continuation arguments enter separately. These new certificates
are outside Lean.
