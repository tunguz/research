# Counting turns at the double end and removing the cutoff

Keep \(0<K<32/729\) fixed. Use \(m\in(1/3,1/2)\) with
\(K=8m^3(1-m)^2(1-2m)\), \(\gamma=\sqrt{3m-1}\),
\(k=\sqrt{25-35m}/(2\gamma)\) and \(d=\pi/k\).
Let \(\xi\) denote the sign of the inward \(W_L\).
As in [the circle bound](CIRCLE_BOUND.md), \(m_\xi(K)\)
counts additional circles in the positive extreme at sufficiently
high order. This note gives two analytic results.

* At the double end \(D\), the original discriminant sum acquires
  **exactly two** units per period on each sign. The subtraction
  of those turns is exact once the cuts have reached the tail.
* A different projection on the same stable data gives an even
  integer \(B^J_\xi(K)\ge 2m_\xi(K)\) with **no cutoff**. Vanishing
  is equivalent to a strict directional derivative test on the
  accessible stable set. On the full angular interval this integer
  is constant on each piece of a finite partition, by §4 and the
  two endpoint calculations.

The [symbolic checks](d_turns.py) cover algebraic steps.
The [shooting experiment](d_turns_scan.cpp) in §5 samples the
derivative test. The [all-angle evaluation](FULL_PROJECTION.md)
now gives \(B^J_\xi(K)=m_\xi(K)=0\) on both signs for every
\(0<K<32/729\). The [two added units per period](#1-the-original-discriminant-near-d)
still apply to the original projection onto volume. These
arguments are outside Lean.

## 1. The original discriminant near D

Use the [endpoint charts, (6)–(7)](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
on either sign of the limiting regular stable shots. Use the letter
\(U\) for \(U_L=\log(G_L^2P_L)\), \(h=-\tfrac12\log P_L\).
Set
\[
 x=2t(\theta),\quad b=\rho\sin x,\quad 0<|\rho|=\operatorname{sech}(\pi k),
 \quad d_*=\sqrt{1-\rho^2}/k,\quad H=-R_{\rm off}.
\]
Here \(H\) varies along a tail. By those charts and
[the offset derivative, (15)](ADS_SPHERE.md#the-offset-tends-monotonically-to-minus-infinity-on-each-tail),
\[
 U-U_D=C E^2(b+o(1)),\qquad
 \frac{E_t}{E}=-\frac{d_*}{1+b}+o(1),\qquad
 H_t=\frac{2d_*}{1-b^2}+o(1).
\]
Here \(C>0\), \(E\to0\), and \(H\to+\infty\). In particular
\[
 \frac{(1+b)U_t}{2CE^2}
       =\rho\big((1+b)\cos x-d_*\sin x\big)+o(1) .             \tag{1}
\]
The error here tends to zero also with one \(t\)-derivative.
The limiting function has exactly two simple roots per \(t\)-period
\(\pi\). Indeed \(\sin x\ne0\) at a root and
\(\cot x+\rho\cos x=d_*\) is strictly decreasing between
consecutive poles, with derivative at most \(-1+|\rho|<0\).

To locate these turns relative to the actual offset cuts, let
\(\Xi(\theta)=\psi(\theta)-\psi(-\theta)\) as in
[the gap phase](GAP_OSCILLATIONS.md#1-an-explicit-limiting-periodic-function).
Then
\[
                    \Xi(\theta)=kH+o(1)\pmod{2\pi}.            \tag{2}
\]
This also fixes the additive phase, which does not follow from
the derivative of the offset alone. To see it, take any sequence
of stable points approaching \(D\). Each sufficiently late point
is transverse in the regular plane by
[the graph at \(D\)](ADS_SPHERE.md#4-the-missing-pole).
At each point use the exact tests
[(7)–(8)](TAIL_STABILIZATION.md#length-and-slope)
and the implicit function theorem to approximate it by finite
profiles of arbitrarily high order \(N-1\). Choose the orders
diagonally so that the log slope ratio is \(r=Nd-H+o(1)\to\infty\),
and the central crossing and its angle are approximated to \(o(1)\).
This last requirement concerns just a finite interval for each
fixed stable shot. The crossing is transverse and its mode nonzero.
The left lengths diverge by approach to \(D\), and the right
lengths may be taken arbitrarily large at each step.
Thus [the two-wing phase, (2)](SLOPE_SUM.md) gives
\(kr+\Xi(\theta)=(j_R-j_L)\pi+o(1)\) with \(j_R+j_L=N\).
Substitution proves (2).

Both \(\Xi\) and \(t\) are strictly increasing, with increments
\(2\pi\) and \(\pi\) respectively over a \(\pi\) shift of
\(\theta\). Consequently a period in \(H\) of length \(2d\)
at large \(H\) sweeps a \(t\)-interval of length \(\pi+o(1)\).
For precision, (2) holds uniformly modulo \(2\pi\) on the tail
by the sequence argument. On each such interval take continuous
lifts, so that the integer in the phase difference stays fixed.
By the explicit logarithmic derivative of the periodic gap \(F\)
in [the gap phase](GAP_OSCILLATIONS.md#1-an-explicit-limiting-periodic-function),
the leading term on the right of (1) is \(-d_* F'(H)/F(H)+o(1)\).
At cuts with a fixed regular phase, the sign of \(U_H\) is therefore
\(-\operatorname{sgn} F'(H)\).

Choose \(H\) sufficiently large at such a phase. By (1), for
each interval \([H+2id,H+2(i+1)d]\), \(i\ge0\), there are exactly
two turns, both simple. This uses the derivative bound near the
two limiting simple roots and the value bound on the complement.
The stable curve is a regular graph over \(h\) here, with a
reduced planar defining equation by transversality. Hence each
turn contributes one and all other points contribute zero in
[the discriminant formula](CIRCLE_BOUND.md#1-the-integers). Thus
\[
          B_\xi(K,H+2jd)=B_\xi(K,H)+2j,\qquad j\ge0 .          \tag{3}
\]
In particular \(B_\xi(K,H)=H/d+O_K(1)\), also for arbitrary
large cut phases by monotonicity. More generally, between any
two sufficiently large cuts whose phases stay in a fixed closed
set avoiding \(F'=0\), the increment is precisely the number of
zeros of \(F'\) between the cuts. The same argument applies to
the partial periods by separation from their endpoint phases.
This determines the change in the bound. The additive contribution
from the rest of the stable set still needs evaluation.

## 2. A projection with no turns near either pole

Take the [regular plane section](ADS_SPHERE.md) including \(A,D\).
At its regular axis use \(g=G_L\), \(p=P_L\). Then
\[
 \begin{array}{c|ccc}
 & g&p& U\\ \hline
 A&m&2m(1-m)&U_A=\log(2m^3(1-m))\\
 D&1-2m&(1-m)^2&U_D=2\log((1-2m)(1-m)).
 \end{array}
\]
On this section \(0<g<1\), \(U<U_A\) except at \(A\), and the
affine shots are exactly \(A,D\). The affine equation is
\(\lambda=K/(2gp)-2(1-g)(p-g)=0\), where
\(3W_L=-10\lambda\). Write
\[
 B(g)=\frac{g^3+\sqrt{g^6+Kg^3/(1-g)}}2,\qquad
 \widehat g(U)=B^{-1}(e^U),\qquad
 h_{\rm aff}(U)=\log\widehat g(U)-U/2 .
\]
The function \(B\) increases from 0 to infinity on \(0<g<1\)
with positive derivative. The affine equation is \(g^2p=B(g)\).
Since \(\lambda\) decreases strictly in \(p\) at fixed \(g\),
\[
       a=h_{\rm aff}(U)-h=\log(\widehat g(U)/g),\qquad
       \operatorname{sgn}a=\xi .
\]
Define the two reciprocal coordinates on the signed pieces by
\[
        c=\frac{a}{U_A-U},\qquad J=\frac1{|c|}.
\]
In this note \(c\) is a plane coordinate. Its level curves satisfy
\(h=h_{\rm aff}(U)-c(U_A-U)\). In particular
\[
 \left.\frac{\partial\Phi}{\partial U}\right|_c
       =\Phi_U+(h_{\rm aff}'(U)+c)\Phi_h,\qquad
 h_{\rm aff}'(U)=\frac{2b-z}{3b+g(b-z)/(1-g)}-\frac12,          \tag{4}
\]
where in the last expression \(b=e^U,\ g=\widehat g(U),\ z=g^3\).
Here \(\Phi\) denotes the oriented analytic stable test, negative
on the bounded side. Its choice up to a positive analytic unit
does not affect (4) on the zero locus as a sign test.

At \(A\) the stable graph is analytic with \(\Phi_U>0,\Phi_h=0\)
by [the constant shot](ADS_SPHERE.md#5-which-side-and-how-to-cut-off-d).
In fact
\[
       U_A-U=\beta(h-h_A)^2+O(|h-h_A|^3),\qquad \beta>0.
\]
Indeed for the trajectory with initial value \(U\), write
\(\mathcal V(x)=U(x)\), \(\mathcal H(x)=h(x)\) in the unit
inward volume coordinate. The concavity identity gives
\[
 U_A-U = \int_0^\infty x\big(\mathcal V_x^2/4+3\mathcal H_x^2\big)\,dx .
\]
Use \(\mathcal V_x(\infty)=0\) and integrate twice with nonnegative
integrand. At the axis \(\mathcal H_x(0)=-(D_{\rm pot})_h/6\),
where \(D_{\rm pot}=6G+P/G+K/(GP^2)-4\).
Differentiating along the graph at \(A\) gives
\(- (36-48m)/6\ne0\). The integral on a fixed short initial
interval alone therefore bounds \(U_A-U\) below by a positive
multiple of \((h-h_A)^2\), by smooth dependence. This proves
the strict coefficient. It follows that
\(J=\beta|h-h_A|+O((h-h_A)^2)\) is strictly increasing away
from \(A\) locally on each side. The derivative (4) tends to
\(-\Phi_U(A)<0\) along the zero graph, since
\(\Phi_h/\Phi_U=2\beta(h-h_A)+O((h-h_A)^2)\).

At \(D\) use \(U-U_D=O((h-h_D)^2)\) and
\(dU/dh=O(|h-h_D|)\) from the endpoint graph. Thus
\(c=-(h-h_D)/(U_A-U_D)+O((h-h_D)^2)\) with derivative tending
to the displayed linear coefficient. In particular \(J\)
increases strictly toward infinity on approaching \(D\) on
either sign. This eliminates the forced oscillations of (1)
from this projection. Moreover (4) has negative sign near \(D\).
Indeed the affine segment \(U_D<U<U_A\) lies on the bounded
side since it starts on that side near \(A\) and never meets the
section. Thus the oriented local graph equation at \(D\) has
negative \(U\)-derivative and zero \(h\)-derivative. Along the
nearby graph \(h'_{\rm aff}+c\) remains bounded and the signed
test has the same normal orientation.

An explicit exclusion near \(A\), valid even as \(K\) tends to
either endpoint, is in [the upper estimate](UPPER_DISCRIMINANT.md).

## 3. An uncut discriminant and its parity

Call a point of the stable section accessible when it is approached
at fixed \(K\) by the negative side of \(\Phi\). In this section omit
\(A,D\). At each accessible point of sign \(\xi\), use the analytic
coordinates \((c,U)\). Prepare \(\Phi-y\) in \(U\), and let
\(\Delta(c,y)\) be the discriminant of the monic polynomial,
equal to one in degree one. Define
\[
 j=\min\{i:[y^i]\Delta \text{ is a nonzero germ in }c\},\qquad
 b^J_*=\operatorname{ord}_{c=c_*}[y^j]\Delta,\qquad
 B^J_\xi(K)=\sum b^J_* .
\]
Preparation has finite degree. Otherwise an interval of a fixed
\(c\ne0\) curve would be stable. This curve is an analytic graph
over the entire real \(U\)-line and misses \(D\). By compactness
of the section and the local analytic identity theorem, the locus
of intervals on the graph lying in the section is open and closed
along it. The whole graph cannot be compactly contained.
The [local discriminant argument](CIRCLE_BOUND.md#1-the-integers)
now applies, including its invariance under analytic units. Positive
orders are locally isolated. They cannot accumulate at \(A,D\)
by the two reduced regular graphs of §2 and their strict projection
derivatives. The sum is finite.

**Theorem.** For each sign,
\[
 \boxed{\begin{gathered}
 2m_\xi(K)\le B^J_\xi(K)\in 2\mathbb Z_{\ge0},\\
 B^J_\xi(K)=0
 \ \Longleftrightarrow\
 \Phi_U+(h'_{\rm aff}+c)\Phi_h<0
 \text{ at every accessible shot of this sign}.
 \end{gathered}}                                                \tag{5}
\]

**Proof of the bound.** Use [the negative levels on a fixed offset
cut](ADS_SPHERE.md#matching-the-cut-to-the-exact-count). Take a
sufficiently deep cut with its endpoints in the graph at \(D\).
For small \(\epsilon>0\), \(\Phi=-\epsilon\) there consists of one
interval meeting the affine curve near \(A\) and \(m_\xi\) additional
circles of each respective sign. These levels are regular, including
near singular points of the limiting section. Cut the two short
end pieces off the signed half-interval using fixed small graph boxes
at \(A,D\), so the remaining arc runs from the boundary of the \(A\)
box to the boundary of the \(D\) box. Indeed on the zero level there
is just one arc per sign near each pole, transverse to the box sides
\(h-h_{\rm pole}=\text{constant}\). On the retained compact portions
this persists by the implicit function theorem. The affine crossing
near \(A\) and the offset endpoints near \(D\) belong to the interval,
so these graph portions meet no extra circle. Choose the boxes so
they exclude no point with positive \(b^J_*\). On the remaining
compact part the signed \(c\) is defined also for the negative
levels by compactness and separation from \(a=0,\ U=U_A\).
Its derivative along the truncated interval pointing from the
\(A\) side to the \(D\) side has the same sign at both ends,
by §2 and regular convergence.

In the preparation at a limiting center, the holomorphic functions
\[
             (-\epsilon)^{-j}\Delta(c,-\epsilon)
                       \longrightarrow [y^j]\Delta(c,y)
\]
converge uniformly on smaller disks. The argument principle counts
exactly \(b^J_*\) zeros with multiplicity in a small disk about
\(c_*\). Every real stationary point of \(c\) on the level forces
a multiple root in \(U\), hence a discriminant zero. At a single
value of \(c\), separate distinct roots in \(U\) into disjoint
clusters. The monic factors of these clusters are holomorphic
near this base value by contour integration. Their discriminants
multiply up to the squared pairwise resultants, which are units.
Each distinct stationary point therefore costs at least one.
Take disjoint small preparation boxes at the positive centers.
There are no other stationary points on the remaining compact
part for all sufficiently small \(\epsilon\), since any limiting
point would be accessible and the zero local bounds exclude them.
Each additional circle contributes at least two, proving the bound.

**Parity.** The nonreal base values and, at a real base value,
nonreal root clusters pair under conjugation. At a real stationary
point the regular level is a graph \(c=f(U)\). If \(f-f(U_*)\)
has order \(l\ge2\), the local discriminant contributes exactly
\(l-1\). Indeed after an analytic change of the root variable over
the complex numbers the equation becomes \(c-c_*=z^l\). Such
a change multiplies the product of squared root differences by
a unit. The contribution is odd exactly when the derivative of
the projection changes sign there. All roots and base values in
the small preparation boxes contributing to the discriminant
count converge to their centers as \(\epsilon\downarrow0\).
Hence the real contributions are precisely the stationary points
just considered. The number of sign changes on each circle is even,
as it is on the truncated interval by its two endpoint signs.
This proves the parity assertion.

The same proof with \(U\) as projection, keeping the offset cut
itself as endpoint near \(D\), gives a parity refinement of (3).
Cut off a small box at \(A\) as before. The initial derivative of
\(U\) on the remaining arc is negative by §2. The final one has
sign \(-\operatorname{sgn}F'(H)\) by §1. At a sufficiently large
cut of a fixed regular phase,
\[
 B_\xi(K,H)=2m_\xi(K)+{\bf1}_{F'(H)<0}+2q_\xi(K,H),
                  \qquad q_\xi(K,H)\in\mathbb Z_{\ge0}.
\]
The integer \(q_\xi\) increases by exactly \(j\) under (3).
In particular the paired surplus after the known turns are
subtracted need not vanish by parity alone.

**Proof of the equivalence.** The strict inequality in (5) gives
degree one at every center. Conversely if the total vanishes,
the [weighted discriminant formula](CIRCLE_BOUND.md#1-the-integers)
shows that every accessible germ has **one** distinct root over the
punctured \(c\)-disk. If it had two, their difference would tend
to zero at the center and a discriminant or resultant order would
be positive. The local polynomial is therefore
\((U-g_*(c))^e\) with \(g_*\) real analytic, as follows from its
next-to-leading coefficient. The multiplicity \(e\) is locally
constant. Accessibility persists on the whole local graph, since
the sign of its unit is fixed. Consequently projection to
\(0<\xi c<\infty\) on the accessible signed section is a proper
local homeomorphism. Properness uses compactness, closedness of
accessibility at fixed \(K\), and the two pole limits. The number
of points in a fiber is locally constant, and for \(|c|\) large
there is exactly one by the graph at \(A\). Thus there is one
graph on the entire half-line. It has multiplicity one from \(A\),
and the sign of (4) stays negative from §2. This proves (5).

By [the finite-level theorem](DETACHED_LEVELS.md#a-finite-set-of-levels),
vanishing of both uncut sums throughout the unresolved band would
exclude detached components at every sufficiently high order.
A positive sum alone does not imply detachment.
The [interior band proof](TUBE.md) evaluates (5) for both signs
on \(447/1024\le m\le449/1024\). It gives zero on that whole
interval, in addition to [the upper strip](PROJECTED_STRIP.md),
[its extensions](DOUBLE_WEDGE.md) and [the small positive strip](ZERO_DIRECTION.md).

## 4. Finite variation in the angular parameter

On each closed interior angular band, \(B^J_\xi(K)\) is constant
on each member of some finite partition into intervals and points.
Here is an argument including multiplicity changes.

First the exclusions near \(A,D\) can be made uniform on such a band.
For a sequence \(K_i\to K_0\) in the band the
[axis and translated-limit proof](ADS_ENDPOINTS.md#3-compactifying-the-stable-half-lines)
still gives compactness with \(D\) adjoined. The lower bound for
\(K_i\) is uniform, and the translated full-line classification
applies to the limiting parameter. Away from \(D\) this gives local
joint analytic tests as in [the band argument](TAIL_BANDS.md).
At \(A\) the strict derivatives above and the nonzero coefficient
\(\beta\) persist locally. At \(D\) the same proof of the endpoint
charts gives \(U-U_D=O(\lambda^2)\), \(dU/d\lambda=O(|\lambda|)\)
locally uniformly in \(K\). In detail, along such a sequence
the unique distant crossing follows from the translated limits
at \(K_0\). The finite end transfers vary analytically in \(K\),
the wing contraction uses decay rates bounded away from zero,
and the angular estimates in [(6)–(7)](ADS_ENDPOINTS.md) involve
no \(K\)-derivatives. The lower bound \(d_*-|\rho|>0\) used for
the logarithmic derivative of \(|\lambda|\) persists near \(K_0\).
The nonsingular angular projection in
[the missing pole proof](ADS_SPHERE.md#4-the-missing-pole)
has the same uniformity, using the strict angular derivative and
invertible linear map there at \(K_0\). Thus these regular graph
points remain reduced. The rest of the section is covered by
finitely many compact boxes with joint analytic tests on slightly
larger neighborhoods. One may use fixed small boxes in \(U-U_{\rm pole}\)
and \(h-h_{\rm pole}\) for the omissions on a finite cover of
the band. They are definable since the pole data are analytic.

Alternatively the [explicit exclusions](PROJECTED_STRIP.md#4-explicit-search-domain-at-the-remaining-levels)
give the same finite cover directly. They use only §§2–3 here.
On a closed interior band every positive order is bounded away from
\(U=U_A\) and \(a=0\) by those inequalities, so even its limit
points miss both poles. Compactness gives finitely many joint
analytic charts around this closure.

In one box prepare in \(U\) about a center at \(K_0\), retaining
\(K,c,y\) as parameters. Write \(l\) for the degree and
\(\Delta_i(K,c)=[y^i]\Delta\). At any nearby fixed \(K\) the
first nonzero coefficient as a germ in \(c\) has index at most
\(l-1\). This follows by summing the generic multiplicities minus
one per distinct root as in [the local formula](CIRCLE_BOUND.md#1-the-integers).
For every \(i\le l-1\) either the coefficient vanishes identically
on the box or it factors as \((K-K_0)^{s_i}D_i(K,c)\) with
\(D_i(K_0,\cdot)\) a nonzero germ. Shrink the box. The argument
principle on a small circle in \(c\) bounds the orders of the
zeros of each \(D_i(K,\cdot)\) uniformly. At each nearby
\((K,c)\) split the roots over \(y=0\) into clusters at their
distinct \(U\)-values. The corresponding discriminants multiply
up to a unit near this base point, so their first indices add and
their leading vanishing orders add as well. This gives a uniform
bound for the local integers on smaller boxes, also when the
degree at the moving center drops.

The local integers can now be read from a bounded jet of the
centered analytic test. The degree at any moving center is at
most \(l\), detected by derivatives in \(U\). To obtain the
monic factor to any prescribed finite order in \(c-c_*,y\),
start with the test on the central line divided by
\((U-U_*)^{l_*}\) as unit. At each subsequent homogeneous order,
subtract previously known products, divide by that initial unit,
and take the remainder modulo \((U-U_*)^{l_*}\) for the new
polynomial coefficient. The quotient determines the correction
to the unit. Only finitely many Taylor coefficients in \(U\) are
needed for finitely many such steps, since each division by a
power loses at most \(l\) orders. For the discriminant take the
first pair \((j,b^J_*)\) in lexicographic order with nonzero
coefficient of \(y^j(c-c_*)^{b^J_*}\). The preceding uniform
bounds let one search a fixed finite rectangle.

Thus on the finite collection of boxes, positive local orders
and their values are globally subanalytic. Accessibility is also
definable by closure on the fixed-\(K\) slice, expressed by quantifiers
in those neighborhoods. Each fiber of the set of positive orders
is finite. Cell decomposition, as in
[the band analysis](TAIL_BANDS.md#4-location-of-all-critical-values-on-the-band),
gives a finite partition on which the number for each positive
order is constant, proving the assertion for their sum. This
existence argument supplies neither explicit jet bounds nor the
partition endpoints.

**Global corollary.** There is a single finite partition of
\(0<K<32/729\) into points and intervals on which the pair
\((B^J_+,B^J_-)\) is constant. In particular both sums are uniformly
bounded. To see this, take \(K_s>0\) small enough for the
[zero-constant calculation](ZERO_DIRECTION.md) and \(K_s<K_e\)
where \(K_e\) is given by [the upper strip](PROJECTED_STRIP.md).
Apply the preceding argument on \([K_s,K_e]\) and take the common
refinement for the two signs. Adjoin the two omitted intervals, on
each of which the pair is \((0,0)\). This proves finiteness without
locating the pieces or determining their values in the interior.
The partition concerns the limiting projected test. Its endpoints
need not be the transition values of the finite-order fibers.

## 5. Numerical probes of the derivative

Run the symbolic identities and the check of the saved numerical
totals with `python3 d_turns.py` (SymPy).
Build and run the separate shooting diagnostic with

```sh
clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math -pthread d_turns_scan.cpp -o /tmp/d_turns_scan
/tmp/d_turns_scan
```

The grid contains 27 values of \(m\) from \(0.3336\) to
\(0.4999999\), and 338 curves per value,
\(c=\pm 2^{i/6}\) for \(-108\le i\le60\). On each curve the
initial data are sampled at 145 logarithmically spaced values of
\(2^{-12}\le t\le4\) via
\[
 U_A-U=\frac{(U_A-U_D)t}{1+|c|+c^2},\qquad
 h=h_{\rm aff}(U)-c(U_A-U).
\]
The code evolves the [proper time equations](ADS_SPHERE.md#1-every-past-end)
for \((U,h,p,y,r)\), with \(p=U_s,\ y=h_s,\ r=Q_x/\sqrt Q\).
It uses RK4 twice, with maximum steps \(0.04,0.02\), reducing the
step near the regular axis and at large velocities. An upper exit
means \(U>U_A\) or \(G\ge1\), and a lower exit means \(p<0\)
or \(r<-3\). Either exit rules out a true stable shot by the
half-line bounds and \(r_s=6G-2-r^2/2\). The code treats ambiguous
or unfinished integrations as unresolved. Exit labels are numerical
diagnostics of a possible crossing. No assertion of opposite
global basin signs is needed.

For a single lower-to-upper transition it bisects 35 times and
integrates again carrying the two first variations. At the exit
time of the resulting midpoint it records
\[
 S=-\frac{p_U+(h'_{\rm aff}+c)p_h}{\sqrt{p_U^2+p_h^2}}.
\]
The variations are with respect to the initial axis data at
fixed proper time, with the numerical mesh held fixed. The
asymptotic relation of the growing \(p\) variation to the stable
normal is given in [the Jacobi test](ADS_JACOBI.md). This use of
a finite-time variation is a proxy for the normalized sign test
in (5). The distance column is the maximum absolute coordinate
difference from \(E_+\) in these five variables at the probe exit.

In the [saved run](d_turns_scan.txt) all **9,126** sampled curves
had a single observed lower-to-upper transition at both resolutions.
There were no unresolved integrations. Of these curves 7,774 were
at levels below the explicit upper strip. The largest relative
change in midpoint was \(1.44\cdot10^{-5}\) to three significant
figures. The smallest observed \(S\) was \(0.0789069\), the largest
change in \(S\) was \(0.000492\), and the maximum exit distance
was \(0.0107\).

The last four columns probe the **original** projection separately.
Use \(T=p_h/\sqrt{p_U^2+p_h^2}\) at the same exits. Retain the sign
only when the two values agree in sign and their smaller magnitude
exceeds both \(10^{-7}\) and four times their absolute difference.
This heuristic discards 2,143 readings. For each sign of \(c\) the
table counts changes between consecutive retained signs in increasing
\(|c|\), and reports the number skipped. On the negative side there
were two such changes at each sampled \(m\ge.47\), and none at the
other levels. No changes were detected on the positive side. The
analytic result (3) guarantees infinitely many turns on **both**
sides as one approaches \(D\). The finite grid and this reliability
filter cannot count those turns or determine the additive constant
in (3).

These are floating-point observations. The two resolutions do
not give certified error bounds. Even perfect values on this
grid could miss a tangency, a narrow second crossing, a component
outside the sampled range or an exceptional angular level.
