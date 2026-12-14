# A larger region without projected stationary points

**Subsequent result.** The [next proof](NINTH_FLOW.md#1-the-ten-remaining-boxes)
covers all ten boxes left by the original late grid below.
The original inconclusive records are retained to identify precisely
which boxes required a change of variables.

Use the [projected stable test](D_TURNS.md) on the full section
of regular nonconstant stable half-lines, with ordered axes and
unit inward slope. Write
\[
 \begin{gathered}
 K=k(m)=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2,\quad z=3m-1,\quad A=2m^3(1-m),\\
 g=G(0),\quad P=P_i=G_x(0)+2g(1-g),\quad D=K/(2gP),\\
 B=g^2P,\quad t=B/A,\quad V=-\log t,\quad X=\sqrt{2m(1-m)/P},\\
 U=\log B,\qquad h=-\tfrac12\log P,\qquad c=\log(\widehat g/g)/V .
 \end{gathered}
\]
The reference \(\widehat g\) is the affine jet at the same \(B,K\).
Throughout, transversality means
\[
              \mathcal D_c\Phi:=\Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\ne0 .
\]

**Computer-assisted theorem.** Transversality holds throughout the union
\[
 \boxed{\qquad V\le 8z\qquad\text{or}\qquad t\ge1/8
             \qquad\text{or}\qquad m\le 53/128 .\qquad}
\]
In particular the upper strip of vanishing projected counts reaches
\[
 K_8=k(53/128)=\frac{9211764375}{274877906944}=0.033512203572\ldots .
\]
The interval \(K_8\le K<32/729\) occupies about \(23.655\%\)
of the angular range, 83.99 times the width of the
[preceding strip](SIX_STRIP.md).

The argument does not assume accessibility from Kerr. All these
interval calculations and the matching argument are outside Lean.

## 1. Decomposition

The [previous proof](VOLUME_CUT.md) covers \(V\le7z\).
The [tilted strip](TILTED_STRIP.md) and
[volume floor](VOLUME_FLOOR.md) cover \(m\le23/64\) for all \(t\)
and \(m\le13/32\) for \(t\le1/8\).
Use the following closed sets for the rest.

* For \(7z\le V\le8z\), [the narrow tilted band](TILTED_BRIDGE.md)
  covers \(368/1024\le m\le376/1024\).
  At \(t\ge1/8,\ m\ge376/1024\) use the high, tilted and volume
  grids below for \(X\le2\).
* For \(V\ge8z,\ t\ge1/8\), the extra, incoming and half grids cover
  \(368/1024\le m\le 431/1024\) with no restriction on \(X\).
  Beyond the right endpoint \(8z>\log8\), incompatible
  with these inequalities.
* For \(t\le1/8,\ 7z\le V\le8z,\ X\le2\), use the axis grid
  except when \(m\ge7/16\) and \(X\ge3/2\), where the middle
  grid covers all the way through \(9z\).
  For \(8z\le V\le9z\) we have a partial exclusion from the
  late grid in §2. We retain every uncovered box explicitly.
* For \(X\ge2\) and \(V\le9z\) use the separate
  [large-\(X\) proof](WIDER_X.md).

The [additional small-volume calculation](SMALL_VOLUME.md)
covers the range \(13/32\le m\le 53/128\) when \(t\le1/8\),
and reaches \(m=27/64\) when \(t\le1/16\).
These facts give all three exclusions in the box above.
Furthermore, by the [ninth band](NINTH_BAND.md), any remaining
stationary point at \(V\ge9z,\ t\ge1/16\) has \(P>1/4\).
Such a point also has \(m<7/16\) since \(e^{45/16}>16\).

For \(8z<V\le9z\) every remaining point has \(m<473/1024\),
and \(1/24<t<1/8\). It must lie in one of the
10 late boxes of §2. In particular
\[
 \begin{array}{ccc}
  1/4<P<1/2,& 7/64<g<13/64,& 1/4<D<3/8,\\
  1/2<P<3/4,& 6/64<g<8/64,& 1/8<D<1/4 .
 \end{array}
\]
These are alternatives. Each surviving point must belong only
to unproved closed boxes. A point on an outer face of either row
is also in a neighboring bin that was screened out or certified.
In particular the signs of \(P-1/2\) and \(D-1/4\) are opposite,
and neither vanishes. The intersection
\(P=1/2,\ D=1/4\) also belongs to bins with \((n,j)=(3,1),(4,2)\).
Together with the ninth band this shows that any stationary point with \(t\ge1/16\)
has \(P>1/4\), and \(m<9/20\) since
\(8z<V\le\log16<14/5\).

For the grids we can assume
\[
 \begin{aligned}
  P&<11/4,\qquad X^2>16/99,\qquad |\log X+cV|\le V/6,\\
  g&=mX\sqrt t,\qquad D=2m(1-m)(1-2m)X/\sqrt t .
 \end{aligned}
\]
These are the [previous bounds](VOLUME_CUT.md#2-the-band-and-the-two-outer-directions).
At \(t\ge1/16\) only \(|c|<1/4\) remains.
For \(1/100\le t<1/16\) we still have \(-5/16<c<1/4\).
Indeed \(1/100>81/2^{32}>2^{-48}\), so the
[earlier negative direction test](DEEP_FLOW.md) and the seven-\(z\)
calculation apply even for the smallest \(K\).

Thus with \(r=t^{1/4}\) and \(q=r\) for \(t\ge1/16\), or
\(q=t^{5/16}\) in the wider range, the necessary signs are
\[
 2(1-gq)(P-gq^3)-Dq^3\ge0,\qquad
 2(r-g)(Pr^3-g)-Dr\le0\quad\text{if }g<r .
\]
These are the reverse comparisons with the affine root. We use
the weaker negative bound on boxes crossing \(1/16\). The inherited
tests at exponent \(1/2\) are valid by the same comparison.

## 2. Axis grids

Take \((P,g,D)\in I_n/8\times I_i/64\times I_j/8\) with
\(I_b=[b,b+1]\). The endpoints of every bin are included.

| Grid | \(V\) | \(m\) | \(X\) | \(n\) | \(i\) | \(j\) |
|---|---|---|---|---|---|---|
| axis | \([7z,8z]\) | \(m\ge23/64\) | \(\le2\), also \(\le3/2\) if \(m>7/16\) | 0–21 | 0–23 | 0–23 |
| middle | \([7z,9z]\) | \(m\ge7/16\) | \([3/2,2]\) | 0–1 | 4–23 | 0–23 |
| late | \([8z,9z]\) | \(m\ge13/32\) | \(\le2\), also \(\le3/2\) if \(m\ge7/16\) | 0–21 | 0–23 | 0–15 |

All rows have \(t\le1/8\). We have \(P\ge1/9>.11\),
\(g<24/64\) and \(B\le1/64\). In the first row \(t\ge e^{-4}>1/64\),
so \(B>.00077\) and \(D\le(4/27)\cdot2\cdot8<3\).
In the middle row \(V\ge35/16>\log8\), which explains why it
suffices to use \(t\le1/8\) there. We have \(P\le2/9<1/4\).
Also \(t>e^{-9/2}>1/100\), giving \(g>(7/16)(3/2)/10>4/64\),
\(D<(1/2)(1/8)\cdot2\cdot10<3\) and \(B>.0006\).

For late, the middle grid already covers \(X\ge3/2\) at
\(m\ge7/16\), so restrict to \(X\le3/2\) there. Now
\(B>A(13/32)/100>.0006\) and \(D<(1/2)(3/16)\cdot2\cdot10<2\).
Here \(A(y)=2y^3(1-y)\).
We screen the late bins by rational interval comparisons.
Split \([13/32,1/2]\) into 96 equal closed panels \([l,r]\).
Enclose \(K\) by \([k(r),k(l)]\) and \(B\) by
\[
 [A(l)e^{-9(3r-1)},\ A(r)\min(1/8,e^{-8(3l-1)})].
\]
Use the degree 31 positive Taylor sum for \(e^x\) and add
\(x^{32}/(32!(1-x/33))\) for an upper endpoint.
Intersect each \(P\) bin with
\(P\ge 2l(1-l)/X_{\max}^2\), where \(X_{\max}=3/2\)
for \(l\ge7/16\), and \(2\) otherwise.
Keep the bin if some nonempty panel permits all three overlaps
\[
           B=g^2P,\qquad K=2gPD,\qquad K^2=4PBD^2
\]
when evaluated by intervals. This leaves 227 candidate boxes.
Of these, 217 passed a transversality or exclusion test.
We leave all 10 boxes below open, including any overlapping
parts covered by other proofs. The table lists the indices in
`REMAINDER` in [the driver](eighth_flow.py).

| \(n\) | Pairs \((i,j)\) |
|---:|---|
| 2 | (9, 2), (10, 2), (11, 2), (12, 2) |
| 3 | (7, 2), (8, 2), (9, 2), (10, 2) |
| 4 | (7, 1) |
| 5 | (6, 1) |

No box in this table passes the three necessary interval comparisons
on any of the 39 panels with \(l\ge473/1024\).
The [independent rational check](verify_eighth_flow.py) repeats
the screening on those panels separately. Each remaining triple has
\(ni^2\ge147\), so \(B\ge147/32768>A(473/1024)/24\).
Since \(A\) increases, this gives \(t>1/24\).

The [inconclusive trial log](eighth_flow_limits.txt) contains
one row for each of these ten boxes. Each row has the executable
arguments, its exit code and the output of the failed trial.
The box \((2,11,2)\) reached depth 55. The other nine reached
the limit of 450,000 subdivisions each. The displayed coordinates
are approximate diagnostics, with radii following the plus signs.
These failures give no evidence that a stationary point exists.
The pass log includes only completed boxes. For the separate
diagnostics, `python3 -B eighth_flow.py --retry 2 11 2` runs the
depth-limited box and returns a nonzero status if it remains
inconclusive. The arguments are the three indices from the table.
This mode cannot add a box to the certified grid.

The bisection for \(m\) uses the decreasing branch of \(k\) on the
enclosing angular interval. The resulting physical series, evolution
and final derivative test are those of the
[axis calculation](VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut).

## 3. Tilted grids

Use closed input bins
\[
 X\in I_i/16,\quad m\in I_n/1024,\quad m_*=(n+1/2)/1024,\quad
 S\in I_{j-100}/32,\quad t=S+\tau(m-m_*).
\]
In each case \(103\le j\le120\). The slopes by increasing \(n\) are

| First \(n\) | 368 | 376 | 384 | 392 | 400 | 412 | 420 | 432 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(\tau\) | −13 | −11 | −9 | −8 | −6 | −5 | −4 | −3 |

With \(V\ge7z,\ m\ge368/1024,\ t\ge1/8\) we have
\(m<444/1024\) and \(t<5/8\). These follow by bounding
\(e^{7z}\) below at the respective endpoints by \(8\) and \(8/5\).
The tilt moves \(t\) by at most \(13/2048\), so \(3/32\le S\le21/32\)
suffices. The entire enclosing rectangle has \(0<t<1\).
Also \(X>6/16\), and \(X\le t^{-5/12}\le8^{5/12}<39/16\)
by the direction bound.

* For \(7z\le V\le8z\) use \(376\le n<444,\ 6\le i<32\).
  Use high at \(n\ge412\) and also at \(407\le n<412\)
  if \(j\) is 106 or 107. Use volume at the 17 pairs
  \((n,j)\) in `VOLUME` in the [driver](eighth_flow.py).
  Use tilted at every other pair.
* For \(V\ge8z\) use the same boxes for extra, incoming
  and half at \(368\le n<431,\ 6\le i<39\).
  Use incoming on \(401\le n\le418\), except for \((401,107)\).
  Use half on \(419\le n\le421\), except for \((421,104)\).
  Use extra on both exceptions and every other pair.

### Changing the shear

The variation used in all these grids has
\[
 \delta m=0,\qquad \delta t=1,\qquad
 \delta X=\sigma=\frac Xt(h'_{\rm aff}+c)
       =\frac Xt\left(\frac{d\log\widehat g}{dU}
                     +\frac{\log(\widehat g/(mX))}{V}\right).
\]
Indeed \(\delta U=1/t,\ \delta h=\sigma/X\), so the derivative
being tested is \(\mathcal D_c\Phi/t\). For high, tilted, extra, incoming and half
use the [usual shear of \(X\)](TILTED_STRIP.md#2-transport-and-cuts),
with gradient of \(t\) equal to \((0,1,\tau)\).
The center \(S_c+\tau(m_c-m_*)\) lies within the \(2^{-46}\)
allowance in the power calculation. Subtraction of \(m_*\) is exact,
the product has magnitude less than \(1/128\), and the final
addition has magnitude less than one.

On the volume grid change the **second** coordinate instead.
Use \(t=y+\alpha(X-X_0)+b(m-m_0)\), initially with
\(y=S,\ \alpha=0,\ b=\tau,\ m_0=m_*\). At most once along a
subdivision path choose new \(\alpha,b\) from the propagated linear
coefficients. The choice is for efficiency. Only the actual stored
binary coefficients matter. At that change take \(X_0=X_c,\ m_0=m_c\).
Calculate an interval \(C\) for \(S_c+\tau(m_c-m_*)\).
Use its center for the new \(y_c\), and double the old radius until
\[
 r_y\ \ge\ r_S+\operatorname{rad}(C)+|\alpha|r_X+|b-\tau|r_m .
\]
This covers every old point by solving for \(y\). The subtraction
\(b-\tau\) uses intervals, including any rounding in \(b\).
Physical \(t\) is re-evaluated on every child and its center error
checked against \(2^{-46}\). Child midpoints use exact dyadic splits
verified at runtime.

Now \(\nabla X=(1,0,0),\ \nabla t=(\alpha,1,b)\).
Use tangent slots \((\sigma,1-\alpha\sigma,0)\). This keeps
\(\delta t=1\). Both slots enter the linear tangent, the weight
of each monomial, the differentiated product bounds and the power
remainders. In particular for a linear form with coefficients
\(a_i\) the bound on its variation is
\(|a_1|\sup|\sigma|+|a_2|\sup|1-\alpha\sigma|\).
The [Taylor enclosure](TUBE.md#4-enclosures-of-the-orbit-and-its-fixed-direction-variation)
is otherwise unchanged. In both shears \(m\) remains the third
independent variable.

## 4. Earlier transversality test

Use the [physical state](MIDDLE_FLOW.md#2-what-is-propagated)
\((R,p,L,H,J)\) at a cut and write \(Z_0=(p^2+pH+H^2)/3\).
The log volume \(u\) at the cut satisfies
\[
 u=\log(G^3 L/A)=-\log(L/L_0)-\log(J/J_0),\qquad
 6G=4-L-J+4Rp-2Z_0 ,
\]
where \(L_0=2-2m,\ J_0=2-4m\). Differentiating gives
\[
 (2G-J)\delta u =
 4(p\delta R+R\delta p)-2\delta Z_0+(2G+J-L)\delta L/L .
\]
For \(2G-J>.005\), intersect the resulting interval with
\(-\delta L/L-\delta J/J\) or \(3\delta G/G+\delta L/L\).
This reduces cancellation in the derivative. To evaluate the
logarithms we may combine the third linear columns in \(L-L_0,J-J_0\)
before taking absolute values, exactly as for the
[volume cut](VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut).

Use the [canonical change of variables](MID_CONE.md) and its
differential in the [added test](eighth_cone.cpp).
Restrict stable values by \(p\ge0,\ M=-u/z\ge0\) and
\[
 R_{\rm can}\ge-\frac1{1+m(1-m)M/(2-m)}
\]
from [the radial inequality](MID_RADIAL.md#4-a-global-bound-in-canonical-coordinates).
The tangent always comes from the full variation. No restriction on
a state is differentiated.

For high use [the quadratic cone](QUADRATIC_MODE.md#3-a-larger-cone-for-an-earlier-test)
including its two stable barriers. In the other tilted grids take
the first applicable row of [the absolute displacement proof](UNIFORM_MODE.md#1-three-incoming-cones)
in order of increasing \(d_*\), falling back to the quadratic cone
when the angular range of the new rows is exceeded. The incoming
and half grids insert the [larger cone](HALF_CONE.md) before row B
through \(d=.48\) and \(d=.50\), respectively, with downward
margins on the angular thresholds. The program tightens the state
and tangent thresholds and relaxes the exclusion barriers. The
\(10^{-8}\) changes to the barrier and tangent constants and
\(10^{-7}\) change to the intercept of the radial allowance dominate
binary rounding of its coefficients, since \(\sqrt M<1\) and
\(0<1+R_{\rm can}\le2.1\). A violated necessary
barrier excludes a stable shot. A successful tangent test establishes
transversality. If neither works, the original tests remain available.
Stopping without coverage fails the tile.

## 5. Replay and consequences

Use Python 3 with assertions, SymPy for the algebra, and C++20 Clang.
The [driver](eighth_flow.py) checks the two parent solver digests.
Its source transformations require unique matches. The
[binary64 assumptions](VOLUME_CUT.md#4-verification-and-consequences)
and interval error bounds are inherited. The first command checks
the identities, rational margins and saved grid. The second reruns
the interval tests on the claimed domain. Use a fresh output path.

~~~sh
python3 -B verify_eighth_flow.py
python3 -B eighth_flow.py --jobs 8 --record fresh_eighth.txt
cmp fresh_eighth.txt eighth_flow_tiles.txt
~~~

The [saved log](eighth_flow_tiles.txt) gives the grid index and three
executable arguments, then nodes, axis attempts, trial steps, tangent
successes, flow exclusions, input cuts and maximum depth. Counts
check coverage bookkeeping. They do not by themselves certify an
interval inequality. For each grid the generated source matches the
one used to obtain its successful rows. The [audit](eighth_flow_replay.txt)
includes source and log hashes. The dependency proofs in §§1 and 4
each have their own replay instructions. One nontrivial tile per
variant was recomputed from the final generator and matched its
saved row. This was a spot check after assembling the successful
runs. The full set of integrations was run in batches.

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Excluded | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| axis | 12,672 | 1,613,182 | 1,296,960 | 49,736,253 | 142,404 | 364,530 | 305,993 | 30 |
| middle | 960 | 403,020 | 309,798 | 9,979,186 | 8,955 | 103,752 | 89,283 | 31 |
| high | 586 | 1,222,628 | 1,135,462 | 76,186,529 | 235,809 | 295,957 | 87,166 | 21 |
| tilted | 621 | 1,387,078 | 1,302,419 | 107,970,220 | 251,837 | 365,116 | 84,659 | 21 |
| volume | 17 | 1,299,198 | 1,257,667 | 105,249,211 | 243,727 | 364,562 | 41,531 | 22 |
| extra | 758 | 4,056,100 | 3,866,252 | 292,189,595 | 518,392 | 1,332,317 | 189,848 | 29 |
| late | 217 | 10,714,751 | 9,910,876 | 537,351,347 | 2,175,973 | 2,377,949 | 803,562 | 35 |
| incoming | 323 | 2,106,033 | 2,051,287 | 139,691,234 | 328,281 | 675,319 | 54,746 | 23 |
| half | 53 | 282,903 | 277,506 | 18,275,126 | 44,797 | 92,132 | 5,397 | 22 |
| Total | 16,207 | 23,084,893 | 21,408,227 | 1,336,628,701 | 3,950,175 | 5,971,634 | 1,662,185 | 35 |

Fix \(K\) in the certified upper strip. Every nonconstant regular
stable shot now satisfies the fixed-direction derivative test. By
[properness](TUBE.md#6-from-the-derivative-to-connectivity) the number
of such shots at a prescribed \(c\ne0\) is locally constant on each
open half-line. It is one at the large-direction end and hence one
everywhere on that half-line. The orientation is fixed at the
homogeneous end and stays fixed along the graph. Both projected
sums \(B^J_\pm(K)\) vanish.

The added interval from the new lower endpoint to \(K_6\) is compact
in \(0<K<32/729\). Apply the [same matching argument](TUBE.md#6-from-the-derivative-to-connectivity)
on it. Any sequence of angular critical points at orders tending
to infinity would give a limiting zero with vanishing stable gradient,
excluded by transversality and the separate homogeneous-end test.
Thus the marked fibers transport over the band for all sufficiently
high orders. Joining this to the previous upper strip gives one
completed circle and, after removing the resonances, one open
interval per sign for \(K<K_n\) in that strip. At and above
\(K_n\) use the [cap cases](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection).
The [full angular proof](FULL_PROJECTION.md) retains an existential
order threshold.
