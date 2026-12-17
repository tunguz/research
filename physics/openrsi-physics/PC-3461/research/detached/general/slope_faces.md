# Strict positivity and uniqueness at sufficiently small angular constant

Use regular stable half-lines and the [unit inward normalization](halfline_order.md),
with
\[
 K=2gPD=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2,\qquad
 S=2(1-g)(P-g)-D=-G_{xx}(0).
\]
Write \(X=\partial_P+2(1-g)\partial_D\) in raw jets, and \(\Phi\) for
actual minus stable log-volume velocity at a late cut.

**Theorem.** There exists a single \(K_{\rm low}>0\) such that
\(X\Phi>0\) on **every** regular stable half-line at
\(0<K<K_{\rm low}\). For every pair \((g,S)\), there is at most one
such half-line in this angular interval, including its value of \(K\).
Any solution there varies locally analytically with the pair.
In particular, if \(0<g<K_{\rm low}/22\), uniqueness holds over
the **entire** positive angular range, for every prescribed \(S\).
Indeed the bounds \(P<11/4,\ D<4\) below imply \(K<22g\).

This is a computer-assisted proof outside Lean. The compactness proof here gives an existential threshold.
The [direct interval proof](interior_axis.md) now gives
\(K_{\rm low}=27/2^{20}\) and includes the endpoint. The four regions in §1 have explicit bounds in the raw
jets. The theorem allows a different solution to the same prescribed
data above the threshold.

## 1. Four estimates for positive angular constant

The [existing face estimates](curvature_transverse.md#3-coverage) at
\(K=0\) leave two ends each of the faces \(D=0\) and \(P=0\).
We work directly at positive \(K\) next to all four ends.

**Interval lemma.** In each row the strict sign \(X\Phi>0\) holds
on all stable half-lines with \(0<h\le2^{-46}\) and the indicated ratio.

| Sector | \(M\) | \(s\) | \(h\) | \(s/M\) at most | Cut \(x\) |
|---:|---|---|---|---:|---:|
| 0 | \(g\) | \(P\) | \(D\) | \(1/64\) | \(5/32\) |
| 1 | \(P\) | \(g\) | \(D\) | \(1/64\) | \(1/4\) |
| 2 | \(g\) | \(D\) | \(P\) | \(1/32\) | \(5/32\) |
| 3 | \(D\) | \(g\) | \(P\) | \(1/64\) | \(3/8\) |

Indeed if \(s<2^{-25}\) then \(s+h<2^{-24}\), so the
[three-vertex theorem](halfline_vertex.md) applies. Otherwise
use \(g<1\), [\(P<11/4\)](../../../TRIJET.md) and
[\(D<4\)](../../../VOLUME_CUT.md). The constant shot is already
covered by the [constant-shot formula](limit_sign.md#6-reduction-at-extreme-slopes-to-a-stable-section-derivative).
In the four rows respectively the upper bounds used for \(M\) are
\((1,3,1,4)\) and for \(s\) are \((1/64,1/16,1/32,1/16)\).
If \(s\le1/128\) the [vertex bounds (2)](../../../JET_SEPARATION.md)
give lower bounds \((3/4,3/2,3/4,3/4)\) for \(M\).
Indeed in sectors 0 and 2 both \(P,D\le1/128\), so \(g>3/4\).
In sector 1 both \(g,D\le1/128\), so \(P>3/2\). In sector 3
both \(g,P\le1/128\), so \(D>3/4\). For \(s\ge1/128\) the
ratio alone gives \((1/2,1/2,1/4,1/2)\) since \(M\ge64s\)
except in sector 2 where \(M\ge32s\).
Thus \(K=2Msh\le2^{-47}\), and \(m\in[1/2-2^{-32},1/2]\)
by monotonicity and substitution at the lower endpoint. This enclosure
is used for every cut. In particular the bound on \(h\) does not
represent a threshold that covers all shots with \(K\le2^{-47}\).

The [driver](slope_faces.py) uses two equal closed subintervals of
each \([2^{-k},2^{1-k}]\) in the specified \(s\) range. The first
exponents are \((7,5,6,5)\) and the last is 25. The
[checker](slope_faces.cpp) starts at the entire corresponding
\(M\) interval. The stronger lower bound starts at \(k=8\) whose
right endpoint equals the left endpoint at \(k=7\). No interval
straddles the change of bounds. The checker bisects either \(M\) or
\(s\), checking the shared endpoint exactly, and keeps the closed enclosure
\(0\le h\le2^{-46}\). An interval wholly outside the ratio bound is
discarded. All tests need only be valid for stable positive data.

### The polynomial flow and the velocity constraint

Use the [raw solver](halfline_vertex.md#1-two-representations-of-the-same-orbit)
alone, initialized with jet derivative weights \((0,1,2(1-g))\).
The regular axis series through degree 28 and the degree-12 physical
Taylor steps carry both state and variation. With physical time \(T\),
\(dx/dT=\sqrt{Q/2}\), the state is
\[
 (R,G,a,L,F,B),\quad R=(\log\sqrt Q)',\quad a=G'/G,\quad
 L=P(x)/G,\quad p=(\log(G^3L))',\quad F=Lp,\quad B=La.
\]
Here \(P(x)\) denotes the interior pressure. A candidate must have
\(0<G<1,\ L>0,\ F\ge0,\ G^3L\le1/8\). The
[lower event](halfline_order.md#3-finite-witnesses-without-computing-the-limiting-graph)
excludes \(R<-3/4\), since \(2\sqrt2 R<-2\) there. We also apply
[the scalar barrier](../../../JET_SEPARATION.md#1-a-scalar-barrier-with-no-inverse-volume).
For \(\rho=R+a/2\) one has
\[
 \sqrt{G}\,(\rho/\sqrt G)'=
 G/2-\rho^2+\rho p-(p-a)^2/2-a^2-J/4.
\]
Thus \(\rho/\sqrt G\le-1/\sqrt 2\) forces strict decrease as long as
\(p\ge0\), precluding the positive limiting value. The checker uses
the two sufficient inequalities \(\rho<0,\ 2\rho^2-G>0\).

A useful sharpening is to impose the
[conditional velocity bound](../../../VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut)
directly on the polynomial coordinate \(F\).
Put \(L_0=2-2m,\ J_0=2-4m,\ H=p-3a,\ b=\min(L,L_0)\).
Whenever \(L>3/4,\ G\ge1/4\) and \(\Delta=4R-2(p+H)/3>0\),
we have \(2G>J=K/(G^3L^2)\) by the bound on \(K\). Therefore
\[
 0\le F\le \frac{L}{\Delta}
 \left(\frac{(4m/3+J_0)L_0}{b^3}(L-L_0)^2+\frac{2H^2}3\right).
\]
In a shared enclosure \(Y_i=c_i+\sum_j v_{ij}\theta_j\),
\(|\theta_j|\le r_j\), there are nine input columns and six frame
columns. Given a bound \(F\in I\), each of the other coordinates
satisfies, for any finite binary number \(\beta\),
\[
 |Y_i-c_i-\beta(F-c_F)|\le\sum_j r_j |v_{ij}-\beta v_{Fj}|.
\]
Use this with a least-squares choice of \(\beta\) in each row,
intersecting \(F\) with its bound and the other coordinates with
the resulting enclosures. Empty intersections exclude the box.
The variation is left unrestricted by this conditioning. In particular
\(\delta p=(\delta F-p\,\delta L)/L\) and
\(\delta H=\delta p-3\delta a\) use the transported derivatives.

The final test uses rows 1, 3 and 4 of the
[positive cone with increasing angular constant](halfline_interval.md#2-positive-end-test-and-orientation)
with \(\delta K=2g[D+2(1-g)P]>0\) and frozen reference \(m\)
in the coordinate change. All accepted cone tests require a strictly
positive varied canonical velocity. The arithmetic assumptions and
Taylor remainders are those of the [vertex proof](halfline_vertex.md).
A failed enclosure can only require subdivision or stop the proof.

The checker uses binary64 round-to-nearest, no fast math and no
multiply-add contraction. For the new cut it uses the same outward
interval operations as the solver. In particular \(I(.5,.5)\) is
the exact interval \([0,1]\). Multiplying the interval right side
of the \(F\) bound by it encloses every permitted \(F\), including
zero. The intersection with endpoint bounds \(l\le h\) uses
\(I(l)+[0,1](I(h)-l)\). The sum of 15 nonnegative products in
the shared-column estimate is enlarged by a factor \(1+2^{-38}\)
and an additive \(2^{-900}\), covering the product and sum rounding
and any underflow. The coefficients inside the absolute values are
enclosed by interval operations for the actual computed \(\beta\).
The ratio rejection multiplies a lower bound by an exact power of two.
The small logarithm uses \(2\operatorname{atanh}(w)\) through degree
19 at \(|w|\le1/4\), with tail at most
\(2(1/4)^{21}/(21(1-1/16))<2^{-43}\). The exponential through degree
12 has remainder at most \(2(1/4)^{13}/13!<2^{-53}\).
The cone comparisons with decimal thresholds leave at least
\(10^{-6}\) in the displayed coefficients or their squares before
rounding, with the positive canonical velocity derivative restricted
to \([10^{-48},10^{48}]\) for those products.

Run with Python 3.9+ and Clang C++20 from the problem root.

~~~sh
python3 -B research/detached/general/slope_faces.py --jobs 3
~~~

| Sector | Tiles | Positive cone | Exclusions | Flow iterations | Max depth |
|---:|---:|---:|---:|---:|---:|
| 0 | 38 | 4,003 | 8,473 | 1,702,549 | 27 |
| 1 | 42 | 6,145 | 12,290 | 2,530,659 | 30 |
| 2 | 40 | 4,072 | 8,621 | 1,701,429 | 27 |
| 3 | 42 | 4,671 | 12,498 | 2,422,212 | 31 |

## 2. Compactness on the stable half-lines

Suppose \(K_i\to0\) through positive levels with stable shots satisfying
\(X\Phi\le0\). The jets have a converging subsequence by the above
bounds. If two jets vanish in the limit, the
[three-vertex theorem](halfline_vertex.md) applies eventually.
Hence exactly one vanishes.

We spell out the limiting argument to avoid assuming that stable
orbits always belong to the same local stable graph after a fixed
cut. Use the [limiting cap construction](../../../TAIL_ZERO.md#2-limiting-caps-and-decomposition-of-long-profiles)
directly on the half-lines. Its bounds away from the two axes
only need a fixed positive available distance in each direction.
Here the forward distance is infinite. In detail, in proper distance
\(y\), \(dx/dy=\sqrt Q\), one has \(r=Q_x/\sqrt Q\) and
\(r_y=6G-2-r^2/2\le4-r^2/2\).
Comparison bounds \(r\) above away from the axis and below by
\(-2\sqrt2\) everywhere. The energy equation then bounds the two
log velocities and \(L,J\). The analytic scalar germs converge and
\(\sqrt Q\) stays positive on compact positive-distance segments by
its logarithmic equation. These are exactly the bounds needed for
the cap argument. The limiting cap has positive interior \(G,L\)
since \(L=0\) would require a vertex. Its log volume \(U=\log(G^3L)\)
is nondecreasing and bounded above by \(\log(1/8)\), so it tends
to a finite limit. It approaches either \(E_+\) or \(E_-\).
The latter cap is the affine double end \((0,1/4,1/2)\), where
\(S=0\). The [small-curvature result](slope_double.md) excludes
this limit.

At \(E_+\), choose a sufficiently late fixed cut of the limiting cap,
inside a small closed neighborhood of that equilibrium. Take the cut
late enough that its whole forward tail stays in the interior, and
the neighborhood small enough for the local stable graph for all
nearby \(K\). No subsequence can exit this neighborhood after the
cut. Indeed any such first exit times tend to infinity by convergence
on finite segments. Translate to the first exit and pass to a limit
in the compact state of [the polynomial equations](../../../TAIL_ZERO.md#1-complete-limiting-trajectories).
On every bounded translated segment the volume \(G^3L\) tends to
\(1/8\) by monotonicity and comparison with arbitrarily late fixed
cuts of the limiting cap. The limit therefore has zero log-volume
velocity. Its derivative identity forces both log velocities to be
zero, and the equations at \(K=0\) give \(G=1/2,\ L=1\). Only
\(r_y=1-r^2/2\) remains. The only solution staying near \(+\sqrt2\)
throughout negative time is \(r=+\sqrt2\). This contradicts a point
on the boundary of the neighborhood at time zero.

Consequently the stable points belong to a single
[analytic face chart](../../../TAIL_ZERO.md#analytic-one-sided-test-on-a-face)
after the fixed cut. The two nonvanishing jets and \(K\) are
regular coordinates, so the oriented derivative evaluated on \(X\)
is continuous there, up to a positive factor for a change of defining
function. The limit with \(g=0\) is covered by the
[complete zero-warp face result](curvature_zero.md#4-the-entire-stable-face-with-vanishing-initial-warp).
When \(g>0\), the [transverse tests](curvature_transverse.md#3-coverage)
apply at \(D=0,\ 1/64\le P/g\le64\) or at
\(P=0,\ 1/32\le D/g\le64\), including the ratio boundaries.
In every remaining case the ratio inequality in one row of §1
is strict at the limit and the missing jet tends to zero. Thus
that row applies to the original positive levels eventually.
Every case contradicts \(X\Phi\le0\).

Finally, at fixed \(g,S\ne0\), \(K=2gP[2(1-g)(P-g)-S]\) increases
strictly with the slope parameter \(P\) on the positive data.
The truncation \(K<K_{\rm low}\) therefore leaves an interval of
the [global signed residual](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign).
Every zero crosses strictly upward, proving uniqueness and analytic
dependence. At \(S=0\) boundedness forces the constant shot.
The constant-shot derivative is also strictly positive, so the
local stable chart gives the same implicit function conclusion.

## 3. Exact existence for small prescribed warp

For all sufficiently small \(g>0\), the full positive angular range
gives the following exact set of prescribed curvatures.
\[
 \boxed{\quad S_B(g)<S<0\quad\text{or}\quad 0<S<S_A(g).\quad}
\]
Each has exactly one solution. Here the boundary values are
\[
 S_A(g)=2(1-g)(P_A(g)-g),\qquad
 S_B(g)=-2g(1-g)-D_B(g),
\]
where \((g,P_A(g),0)\) and \((g,0,D_B(g))\) are the unique
corresponding zero-level face caps tending to \(E_+\). Write
\(P_1,D_2\) for the two nonzero vertex values on the \(P,D\) axes
and \(\nu=(\sqrt5-1)/2\). There are constants \(c_A,c_B>0\) with
\[
 S_A(g)=2P_1-c_Ag^\nu+o(g^\nu),\qquad
 S_B(g)=-D_2+c_Bg^\nu+o(g^\nu).
\]

To check the two boundaries, take face caps A or B with \(g\to0\).
The [face compactness proof](../../../TAIL_FACES.md#6-uniqueness-and-topology)
bounds the other jet and excludes an all-zero limit. Thus on A
the jets approach \((0,P_1,0)\), and on B they approach
\((0,0,D_2)\). At either vertex, the
[incoming graph (2)](curvature_zero.md#2-the-incoming-normal-at-a-degenerating-cap)
for the stable equation gives the large jet as a function of the
two small ones, up to and including each face. In particular at
the indicated zero jet the large one is
\(\theta_*-C g^\nu+o(g^\nu)\), \(C>0\). The graph describes every
nearby such cap by the face passage argument. Equivalently on that
side the passage parameter satisfies
\(\epsilon=a g\sqrt{\theta/\theta_*}\), \(a>0\), and
\(\epsilon\partial_\epsilon\theta=O(\epsilon^\nu)\), so that
\(g\) increases strictly from zero with \(\epsilon\). This gives
existence and uniqueness on each boundary and the asserted expansions.

Fix \(g\) small enough that the preceding statements hold,
\(g<1/3\), and \(22g<\min(K_{\rm low},32/729)\).
The set of realized \(S\) is open by the theorem and bounded by
the jet bounds. It omits zero since a constant shot requires \(g>1/3\).
It contains values of each sign by the
[axis potential test](halfline_order.md#5-a-region-of-existence-and-uniqueness),
since at this fixed \(g\) all sufficiently small \(|S|\) have
\(0<g+S/(2(1-g))<g(4-6g)\).
Every nonzero boundary point must be \(S_A(g)\) or \(S_B(g)\).
Indeed choose a converging sequence of jets realizing curvatures
approaching the boundary. If the limit has positive \(K\), the
[stable compactification](../../../ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
gives a regular stable solution there, since a double end would
have zero curvature. The compactness argument applies to converging
positive levels in the interior. The Riccati and energy bounds
are uniform, \(K\) bounded away from zero bounds \(G,L,J\)
away from zero, and the limit equation has the limiting \(K\).
This contradicts openness at a boundary
point. If \(K\to0\), the limiting cap from §2 is on A or B. A
vertex would require \(g=1\) or \(g=0\), and the double end at
zero would require \(g=0\). The two face boundaries are therefore
exhaustive. Since one is strictly positive and the other strictly
negative, the asserted intervals follow.

There is also a uniform angular profile. For
\(-D_2<S<2P_1,\ S\ne0\) define
\[
 k_0(S)=2P_C(S)D_C(S)
\]
using the [unique zero-warp face cap](curvature_zero.md#4-the-entire-stable-face-with-vanishing-initial-warp)
with \(2P_C-D_C=S\). Extend by zero at both outer endpoints
and by \(1/4\) at zero. This is continuous by vertex compactness
and the double end at ratio \(D/P=2\), where no incoming stable
cap exists. Then for the unique solutions above
\[
 \sup_{S\in(S_B(g),0)\cup(0,S_A(g))}
 \left|K(g,S)/g-k_0(S)\right|\longrightarrow0\qquad(g\downarrow0).
\]
The expansion of the boundaries puts this domain inside
\([-D_2,2P_1]\) for small \(g\). For any sequence approaching
zero warp, pass to a subsequence with convergent jets. Its
limit is a point of face C, the double end, or one of the two
vertices. In each case \(2PD\) tends to the specified value of
\(k_0\) at the limiting curvature, proving the uniform statement.
