# Projected transversality through \(14z\) and a larger angular interval

Consider the regular nonconstant stable half-lines of
[the limiting section](ELEVENTH_FLOW.md), with ordered axes and unit
inward slope. Write
\[
\begin{gathered}
 1/3<m<1/2,\quad s=1024m,\quad z=d^2=3m-1,\quad
 K=k(m)=8m^3(1-m)^2(1-2m),\qquad A=2m^3(1-m),\\
 g=G(0),\quad P=P_i=G_x(0)+2g(1-g),\quad D=K/(2gP),
 \qquad X=\sqrt{2m(1-m)/P},\\
 B=g^2P,\quad t=B/A,\quad V=-\log t,\qquad
 U=\log B,\quad h=-\tfrac12\log P,\quad
 c=\log(\widehat g/g)/V .
\end{gathered}
\]
Use the affine jet \(\widehat g\) at the same \(K,B\).

**Computer-assisted theorem.** The projected derivative
\[
              \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h
\]
is nonzero throughout the union
\[
 \boxed{\quad m\le125/256\qquad\text{or}\qquad V\le14z
                  \qquad\text{or}\qquad t\ge1/768\qquad\text{or}\qquad t\le t_D .\quad}
\]
Here \(t_D=(1-2m)^2(1-m)/(2m^3)\) is the volume ratio at the
affine double end. The last exclusion is proved in §4.

In addition, **every** such stable shot satisfies \(t>28K^2\).
The statement includes stable shots on any component, independent
of accessibility from Kerr. The proof is outside Lean.

The [subsequent proof](DOUBLE_WEDGE.md) extends the strip to
\(K\ge3/8192\) and excludes stationary shots whenever
\(t\le2t_D\), \(t\ge2^{-13}\) or \(-\log 2\le cV\le1\).

## 1. How the closed covers meet

The [preceding theorem](ELEVENTH_FLOW.md) lets us assume \(s\ge476\),
\(V\ge11z\), \(t<1/76\). Recall \(t>24K^2\) from the
[scalar estimate](NINTH_FLOW.md#3-scalar-exclusions-and-a-uniform-volume-estimate).
For \(s\le500\) we have \(K\ge k(500/1024)>2^{-44}\) by
monotonicity of \(k\). Thus a stationary shot in this range would
satisfy \(-5/16<c<1/4\), and the
[affine bound](VOLUME_CUT.md#2-the-band-and-the-two-outer-directions)
gives \(g=mX\sqrt t\le mt^{1/48}<1/2\).

To strengthen the volume estimate repeat the
[same scalar calculation](NINTH_FLOW.md#3-scalar-exclusions-and-a-uniform-volume-estimate)
with **no** cut on \(K\) and the condition
\[
           112 A P D^2\ge1
          \quad\Longleftrightarrow\quad t\le28K^2,
          \qquad K^2/t=4APD^2.
\]
Use \(g\in[0,1]\), \(D\in[0,4]\), and \(P\in[j,j+1]/128\)
for \(0\le j<64\) on fine or \(P\in[j,j+1]/8\) for
\(4\le j<22\) on coarse. These meet at \(P=1/2\) and include
the full stable range by the [jet bound](TRIJET.md) and
[volume cut](VOLUME_CUT.md). Every leaf is excluded, proving
the estimate. Thus the [small-direction result](UNIFORM_MODE.md)
gives one simple shot in each direction with
\(0<|c|\le1/(4\,000\,000\log(1/(28K^2)))\). The grids below can
still use the weaker inequality with 24.

Next remove all sufficiently small volumes through \(s=498\).

| \(s\) | Volume excluded | Reason |
|---|---|---|
| 476–492 | \(t\le1/512\) | \(24k(492/1024)^2>1/512\) |
| 492–496 | \(t\le.0015\) | floor |
| 496–498 | \(t\le1/680\) | base |

The two scalar calculations use the
[low-volume jet test](ELEVENTH_FLOW.md#2-the-scalar-and-tilted-grids)
on \(0\le P\le11/4,\ 0\le D\le4,\ 0\le g\le1/2\), with \(g\)
split into 32 equal pieces. They retain \(k(s_{\max}/1024)\le K
\le k(s_{\min}/1024)\) and use the binary64 upper cuts .0015
and .00148 respectively. Both cover the indicated closed volumes.
All surviving leaves are excluded by necessary conditions for stability.

For \(t\ge1/680\), the [large-\(X\) calculation](THIRTEEN_X.md)
treats \(P\le2/9\). For \(P\ge2/9\) we have \(X\le3/2\).
The [small-\(X\) calculation](THIRTEEN_SMALL_X.md), including
its two supplements, treats the following parts.

* \(X\le11/16\) through \(s=500\), since then \(P\ge1\).
* \(s\ge488,\ V\le12z\), and \(s\ge492,\ t\ge1/256\).
* \(s\ge496,\ V\le13z\).
* \(s\ge500\) with either \(V\le14z\) or \(t\ge1/680\).

To include \(s\ge500,\ 1/768\le t\le1/680,\ V\ge14z\), use
the [last jet grid](THIRTEEN_SMALL_X.md) at \(P\ge2/9\)
and [the lower volume extension](FOURTEEN_X.md) at \(P\le2/9\).
The upper angular endpoint for this extra jet grid suffices since
\(e^{14(3\cdot504/1024-1)}>768\).

For \(s>500,\ V\le14z\) and \(P\le2/9\), use the
[lower volume extension](FOURTEEN_X.md) since \(e^7<1100\).
It remains to treat the following five rows, all with
\(X\ge11/16,\ t\ge24K^2\). Only low permits \(P<2/9\).

| Grid | \(s\) | Physical \(t\) | Lower bound on \(V\) |
|---|---|---|---|
| ratio | 476–492 | \([1/512,1/64]\) | \(11z\) |
| deep and short | 492–496 | \([.0015,1/256]\) | \(12z\) |
| end | 496–498 | \([1/680,1/256]\) | \(13z\) |
| edge | 498–500 | \([1/680,1/256]\) | \(13z\) |
| low | 498–500 | \([24k(500/1024)^2,1/680]\) | \(13z\) |

For low, \(V\ge13z\) even when \(P<2/9\), since
\(e^{13/2}<680\). Its upper face overlaps the large-\(X\)
calculation and edge. The solver uses slightly looser lower cuts
.00149999 on deep and short and .001469 on end and edge. It
uses \([.00078,.001471]\) on low. These comparisons include
the shared faces and the conversion of decimal cuts to binary64.

## 2. Following the double end

Use the [double-end ratios](TUBE.md#3-a-second-cover-centered-exactly-at-the-double-end)
\[
  t_D=\frac{(1-2m)^2(1-m)}{2m^3},\qquad X_D=\sqrt{2m/(1-m)},
  \qquad S=t/t_D,\qquad x=X/X_D .
\]
Here \(x\) denotes a jet ratio. We use \(\xi\) for inward volume.
The affine double end is at \(x=S=1\) for every \(m\).
Although its physical volume gets small, the jets required for
the regular axis series take the simple form
\[
 \boxed{\quad
 g=(1-2m)x\sqrt S,\qquad P=(1-m)^2/x^2,\qquad
 D=4m^3x/\sqrt S .\quad}
\]
In particular \(g^2P=A t_DS\) and \(2gPD=K\).

Write \(I_i=[i,i+1]\). Each executable call covers one
\(m\in I_n/1024,\ S\in I_{j-100}/8\) with all indicated
\(x\in I_i/16\).

| Grid | \(n\) | \(j\) | \(i\) | \(S\) covered |
|---|---|---|---|---|
| ratio | 476–491 | 103–117 | 8–18 | \([3/8,18/8]\) |
| deep and short | 492–495 | 103–115 | 8–18 | \([3/8,16/8]\) |
| end | 496–497 | 105–112 | 7–18 | \([5/8,13/8]\) |
| edge | 498–499 | 107–115 | 7–18 | \([7/8,16/8]\) |
| low | 498–499 | 104–109 | 7–160 | \([4/8,10/8]\) |

Use short for the two pairs \((n,j)=(494,112),(495,112)\)
and deep for the other 50 pairs in that row. This changes only
the cut for starting the flow.

For the lower \(S\) bound on ratio, deep, short and low use
\(24K^2/t_D=3072m^9(1-m)^3\), which increases here. On end and edge use
\(1/(680t_D)\) at the left endpoint. For an upper bound on the first four rows with
\(V\ge qz\) use \(e^{-qz}/t_D\) at its right endpoint. Indeed
\[
  -(\log t_D)'=4/(1-2m)+1/(1-m)+3/m>3q .
\]
Finally \(X_D\) increases. At \(s=496\) it is below \(11/8\),
so \(x>1/2\) suffices through there. For the other rows start one
bin lower. At \(s=476\) we already have \(19X_D/16>3/2\).
For low use \(S\le1/(680t_D(500/1024))<10/8\) and
\[
                 x=D\sqrt S/(4m^3)<\sqrt{10/8}/(498/1024)^3<161/16 .
\]
The [verifier](verify_ratio_flow.py) checks these comparisons
with rational bounds including both exponential tails.

## 3. The fixed-direction variation and the flow

Let \(k_a=\widehat g/m\), \(\chi=d\log\widehat g/dU\). Since
\(g=mX\sqrt t\),
\[
 \tau=h'_{\rm aff}+c=\chi-\tfrac12+c
      =\chi+\frac{\log(k_a/(xX_D))}{V}.
\]
Use \(\delta m=0,\ \delta S=1,\ \delta x=x\tau/S\). Then
\[
 \delta U=1/S,\quad\delta h=\tau/S,\qquad
 S\,\delta(\log g,\log P,\log D)=(\tau+1/2,-2\tau,\tau-1/2).
\]
This is the requested direction scaled by \(1/S>0\). In particular
the angular constant is fixed. We use the same enclosed bisection
for \(k_a\) and derivative formula as in the
[preceding calculation](ELEVENTH_FLOW.md).

In the [driver](ratio_flow.py) the input fields named X and t
hold \(x,S\). For a shear \(x=u+a(S-S_*)+b(m-m_*)\) the first
slope becomes \(x\tau/S-a\). The new radius is doubled until
it covers the old **ratio** radius plus \(|a|r_S+|b|r_m\),
checked by interval arithmetic. Before applying physical cuts
the code reconstructs \(X=xX_D,\ t=S t_D\).
The affine comparisons with exponents \(5/16,1/4,1/2\) remain
valid by the bounds in §1. The old physical tilt is unused.

Apply the degree-two enclosures of
[the tilted-grid proof](EIGHTH_FLOW.md#3-tilted-grids) to the
three boxed jets. All factors are powers of positive affine forms.
The center padding \(2^{-46}\) includes the shear recentering
error. The added powers \(2,-2\) use the same Taylor remainder
estimate. For every power \(p\) used here, \(|p(p-1)(p-2)y^{p-3}|\)
is maximal at the lower endpoint or constant. The differentiated
remainder uses the same third derivative and \(\delta m=0\).

Use the [regular axis expansion](DEEP_FLOW.md#3-starting-the-flow-in-the-second-chart)
before converting to the physical system. Use
\((N,\xi_*)=(20,3/8)\) for ratio, \((24,1/2)\) for deep,
\((22,7/16)\) for end and edge, and \((24,1/4)\) for short and low.
Only the input jets and their variation change. The same
coefficient recurrence, tail inequalities and
[rounding bounds](THIRTEEN_SMALL_X.md#3-starting-series-and-incoming-test)
apply since the cuts are dyadic and \(N\le24\).
The inherited convergence and positivity checks must pass at the
chosen cut or the trial subdivides. A parameter-dependent change
of the time origin at a section adds a flow tangent, which lies
in the tangent space to the invariant stable manifold.

The physical propagation, positive-end tests and differentiated
constraint are as in [the preceding proof](ELEVENTH_FLOW.md).
For early cuts use [the higher incoming tests](HIGHER_CONE.md)
and the new [radial energy tests](ENERGY_CONE.md) for canonical
\(R\le0\). At \(.62\le d\le.66\) use the energy row with \(M_*=.27\).
Through \(d=.68\) use .20 on ratio and .22 on the other grids.
The .14 row through .71 is also available.
On edge and low also use [the endpoint test](ENDPOINT_CONE.md),
row B, for \(.67\le d\le.71,\ M\le.21,\ R\le.14\).
The fixed-\(m\) variation satisfies the linearized energy constraint
because each member of the axis family satisfies the identity. The code uses inward
margins on the state and tangent thresholds and outward margins
on the exclusion barriers as in the
[earlier tangent test](EIGHTH_FLOW.md#4-earlier-transversality-test).
In particular a state restriction is never differentiated to
improve the tangent.

## 4. A volume bound relative to the double end

We can reduce the remaining region further as \(K\) tends to
zero. A stationary shot would have to satisfy
\[
             t>t_D .
\]
This bound holds on the entire open interval
of remaining angles. For \(m<1/2\) it improves on \(28K^2\)
because
\[
 r(m)=28K^2/t_D=3584m^9(1-m)^3
\]
is increasing with \(r(1/2)=7/8\).

For \(s\ge500\) we already know \(S>r(m)\ge r(500/1024)>3/4\).
Use the bottom grid with \(i=4,\ldots,160\), \(j=106,107\)
on all \(n=500,\ldots,511\). Thus \(3/4\le S\le7/8\) on the first row
and \(7/8\le S\le1\) on the second. Since \(P<11/4,\ D<4\),
\[
             x>2(1-m)/\sqrt{11}>1/4,\qquad
             x<\sqrt S/m^3<161/16 .
\]
There is no lower bound on \(K\) in this calculation.
In particular the last panel uses \(m=1/2\) as an enclosure
endpoint only.

Put \(\eta=1-2m,\ y=\widehat g/\eta\). Substituting the jets
from §2 into the affine equation and cancelling the common positive
factor gives
\[
 F(y)=(1-\eta y)\big((1-m)^2 S-\eta y^3\big)-2m^3y^3/S=0 .
\]
The function decreases on \([0,2]\) since \(4\eta y<3\)
and \(F(0)>0>F(2)\). The ratio form of the
[affine derivative](ALL_D.md) is
\[
 T_0=\frac{\eta S(1-\eta y)}{\eta S(1-\eta y)+2m^3},\quad
 \chi=\frac{2-T_0}{3+\eta y(1-T_0)/(1-\eta y)},\qquad
 c=\frac{\log(y/(x\sqrt S))}{V}.
\]
Bisect with 19 iterations for each endpoint. In the last formula
multiply the logarithm by an interval from zero to
\(1/(-\log t_+)\), with \(t_+\) the larger of the upper bound on
\(t\) and \(10^{-6}\). Thus the direction is enclosed even on the
panel touching \(K=0\). The formula is used at positive \(K\)
only. No estimate for \(c\) from the negative rays is needed.

Use the same scalar initialization with \(N=24\), taking
\(\xi_*=1/4\) when the unsheared input variable on the trial box
has lower endpoint below .55 and \(3/8\) otherwise. This choice
affects only computational efficiency. For the incoming test use
\(3\log(G/m)+\log(L/L_0)\) for the physical log volume
relative to equilibrium, where \(L_0=2-2m\). This avoids division
by \(J_0=2-4m\). Its variation is already used by the preceding
grids at these angles. All other propagation and cone arguments
of §3 apply unchanged.

The [adjoint identity](AXIS_ADJOINT.md) is a separate result for
regularizing jets when two of \(g,P,D\) approach zero. The grids
here use the original scalar expansion without that identity.

The exclusion \(t\le t_D\) improves the small-direction count once more. Write
\(V_D=-\log t_D>0\), since \(t_D(1/3)=1\) and \(t_D\) decreases.
At any stationary shot,
\[
              14z<V<V_D,\qquad |c|V>\frac{1}{4\,000\,000}
\]
where the second inequality uses the
[uniform displacement estimate](UNIFORM_MODE.md).
Consequently each signed direction satisfying
\[
              0<|c|\le \frac{1}{4\,000\,000\,V_D}
\]
has exactly one simple limiting shot, at every \(K\). Indeed there
is no stationary point in this interval, so properness continues
the count from the smaller neighborhood in §1. Only the stationary
set is restricted by \(t>t_D\). No such volume bound on all stable
shots is used or implied.

## 5. Replay

Use Python 3 with assertions, SymPy and Clang C++20. The
[binary64 assumptions](VOLUME_CUT.md#4-verification-and-consequences)
are unchanged. The first command checks the symbolic identities,
rational margins, grids, parent digests and saved counts, including
the external flow audits. The sample command recompiles and runs one tile per solver.
The final two commands reproduce the integrations
of [the ratio driver](ratio_flow.py) and compare the records.
Choose a fresh output path.

~~~sh
python3 -B verify_ratio_flow.py
python3 -B ratio_flow.py --sample ratio_flow_tiles.txt
python3 -B ratio_flow.py --jobs 8 --record fresh_ratio.txt
cmp fresh_ratio.txt ratio_flow_tiles.txt
~~~

The [saved rows](ratio_flow_tiles.txt) give the zero-based index
in the table below, executable arguments and seven counts. On
the two short tiles the original step reached the depth limit.
The replacement covers the entire corresponding closed tile,
using a shorter initial series interval. Only successful runs
enter the record. Each generated source matched the one used in
its batch byte for byte. A fresh compilation and integration
of one tile per source reproduced the saved counts. The
[audit output](ratio_flow_replay.txt) includes hashes. The counts
track the subdivision trees and include rejected attempts. They
do not on their own establish the interval inequalities.

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Excluded | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| ratio | 240 | 6,611,422 | 6,583,981 | 308,714,192 | 1,294,314 | 1,985,276 | 27,441 | 31 |
| deep | 50 | 1,918,680 | 1,911,926 | 84,236,986 | 421,662 | 531,199 | 6,754 | 31 |
| floor | 32 | 479,962 | 405,916 | 6,512,293 | 0 | 166,261 | 73,736 | 30 |
| end | 16 | 459,698 | 456,725 | 15,504,750 | 42,504 | 184,468 | 2,973 | 26 |
| base | 32 | 1,676,812 | 1,486,037 | 28,109,652 | 0 | 647,957 | 190,465 | 37 |
| short | 2 | 42,330 | 39,954 | 1,291,442 | 2,375 | 16,425 | 2,376 | 22 |
| edge | 18 | 408,318 | 402,691 | 13,304,300 | 37,534 | 161,106 | 5,627 | 26 |
| low | 12 | 2,284,148 | 2,169,481 | 68,942,547 | 95,254 | 933,077 | 114,667 | 22 |
| fine | 64 | 6,625,236 | 6,496,223 | 129,839,462 | 0 | 3,183,955 | 128,695 | 32 |
| coarse | 18 | 2,941,248 | 2,873,974 | 45,022,480 | 0 | 1,403,439 | 67,194 | 36 |
| bottom | 24 | 10,265,754 | 10,142,943 | 290,106,154 | 292,462 | 4,719,488 | 122,811 | 25 |
| Total | 508 | 33,713,608 | 32,969,851 | 991,584,258 | 2,186,105 | 13,932,651 | 742,739 | 37 |

The [small-\(X\) grids](THIRTEEN_SMALL_X.md), [large-\(X\) grids](THIRTEEN_X.md)
and [large-\(X\) extension](FOURTEEN_X.md) have their own integration
commands and saved records. The [energy](ENERGY_CONE.md) and
[constrained endpoint](ENDPOINT_CONE.md) tests require separate
interval checks. The earlier results through \(11z\) are
[prerequisites](ELEVENTH_FLOW.md#4-replay). All grid counts
include overlapping faces.

## 6. Consequence for connectivity

Put
\[
       K_{14}=k(125/256)=\frac{100552734375}{17592186044416}
                   \simeq0.00571576120 .
\]
The interval \(K_{14}\le K<32/729\) occupies \(86.979\%\) of
the full \(K\) interval by length. At each such \(K\), every
signed \(c\ne0\) has exactly one simple nonconstant limiting
shot. Indeed the derivative test holds on the entire stable section.
[Properness](TUBE.md#6-from-the-derivative-to-connectivity) makes
the count constant on each open half-line, with value one at large
\(|c|\). Both signed projected counts vanish.

The additional interval \([K_{14},k(119/256)]\) is compact inside
the angular range. Apply the [same compact matching argument](ELEVENTH_FLOW.md#5-what-follows-for-connectivity)
there. A loss of regularity along orders tending to infinity would
produce a singular limiting shot or a failure at the homogeneous
end. Both are excluded. The marked circle at the previous endpoint
therefore transports over this interval for all sufficiently high
orders. Combining the two existential cutoffs gives one completed
circle with two Kerr resonances for \(K<K_n\) in the enlarged
strip at all sufficiently high orders. Deleting them gives one
open interval per sign. At and above \(K_n\) use the
[cap cases](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection).

The [all-angle proof](FULL_PROJECTION.md) subsequently eliminates
the remaining projected stationary points. The cutoff in order
is unknown. Connectivity at every order remains open.
