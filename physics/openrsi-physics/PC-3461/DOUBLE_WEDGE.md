# Projected transversality beyond the double-end volume

Use the [ordered, nonconstant stable half-lines](RATIO_FLOW.md)
with unit inward slope. Write
\[
\begin{gathered}
 1/3<m<1/2,\quad s=1024m,\quad z=3m-1,\qquad
 A=2m^3(1-m),\quad K=k(m)=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad
 B=g^2P,\quad U=\log B,\quad h=-\tfrac12\log P,\\
 t=B/A,\quad V=-\log t,\quad c=\log(\widehat g/g)/V,\quad
 t_D=(1-2m)^2(1-m)/(2m^3),\qquad S=t/t_D .
\end{gathered}
\]
Here \(\widehat g\) is the affine jet at the same \(K,B\).

**Computer-assisted theorem.** The derivative
\[
             \Phi_U+(h'_{\rm aff}+c)\Phi_h
\]
is nonzero on the union
\[
 \boxed{\quad K\ge K_* \quad\text{or}\quad t\ge2^{-13}
 \quad\text{or}\quad t\le 2t_D
 \quad\text{or}\quad -\log 2\le cV\le1 .\quad}
\]
Here \(K_*=3/8192\). This includes \(V\le18z\)
since \(e^9<8192\). The theorem applies to any component,
without assuming that it can be reached from Kerr. It concerns
the limiting section. The computer-assisted proof is outside Lean.

## 1. The range from one to two

By the [previous result](RATIO_FLOW.md) we may assume \(s\ge500\),
\(t\le1/768\), \(S\ge1\). We first cover the whole closed
range \(1\le S\le2\). For \(P\le1/10\) use the
[independent jet grid](SIDE_X.md). For \(P\ge1/10\) put
\[
 x=(1-m)/\sqrt P,\qquad \eta=1-2m,\qquad
 g=\eta x\sqrt S,\quad P=(1-m)^2/x^2,\quad D=4m^3x/\sqrt S .
\]
Then \(x>1/4\) by \(P<11/4\), and
\(x\le(1-500/1024)\sqrt{10}<13/8\).
The [new ratio grid](double_wedge.py) covers
\(1/4\le x\le27/16\), so the grids overlap with room to spare.

For \(I_i=[i,i+1]\) take
\(m\in I_n/1024,\ S\in I_{j-100}/8,\ x\in I_i/16\).

| Solver | \(n\) | \(j\) | \(i\) |
|---|---|---|---|
| core | 500–511 | 108–115 | 4–22 |
| flank | 500–511 | 108–115 | 23–26 |

The side argument is 1. For flank the last argument is 0.
The driver tests each full tile, with the interval cut \(768t\le1\),
the [earlier necessary conditions](RATIO_FLOW.md#4-a-volume-bound-relative-to-the-double-end)
\(P\le11/4,\ D\le4,\ t\ge28K^2\) and the harmless
ratio bounds \(1/4\le x\le12.25\). These conditions are used
only for exclusion by strict interval comparisons.

For the variation use \(y=\widehat g/\eta\) and
\[
 F(y)=(1-\eta y)\big[(1-m)^2 S-\eta y^3\big]-2m^3 y^3/S .
\]
The [scaled bisection](RATIO_FLOW.md#4-a-volume-bound-relative-to-the-double-end)
still encloses the root. On \([0,2]\), \(4\eta y<3\)
so \(F\) decreases, \(F(0)>0\) and
\(F(2)\le2(1-500/1024)^2-8(500/1024)^3<0\).
Use the unchanged \(\chi=d\log\widehat g/dU\) and
\[
 c=\log(y/(x\sqrt S))/V,\qquad \delta S=1,\quad
 \delta x=x(\chi-1/2+c)/S,\quad\delta m=0 .
\]
The factor \(1/V\) is enclosed from zero as before, even on the
last mass panel. The direction is the fixed-\(K,c\) variation
with \(\delta U=1/S>0\).

For the initial scalar expansion use \(N=30\). On core the
thresholds .43, .68, .83, 1.09 on the trial input's unsheared
first lower endpoint select successively the cuts
\(1/4,3/8,1/2,9/16,5/8\), using the earlier cut below a
threshold. Flank uses \(19/32\). These choices affect efficiency
only. The [adjoint calculation](adjoint_start.cpp) integrates
\(b=G^2L\) at scale one by the
[adjoint equation and tails](AXIS_ADJOINT.md#6-taylor-coefficients-and-explicit-remainder).
In particular \(J=2gPD\,G/b^2\) at the cut. This avoids
reconstruction of \(L\) by cancellation of scalar derivatives.

The [same arithmetic](THIRTEEN_SMALL_X.md#3-starting-series-and-incoming-test)
applies with at most 31 products per convolution and 34 terms
per series sum. Including both quadratic updates per product
and final scaling gives fewer than 256 roundings on a signed
path, covered by \(2^{-44}\). The nonnegative tail sums use
fewer than 4096 operations before the \(2^{-38}\) widening.
All cuts are dyadic. The shears, enclosure of the physical
variation and cone tests after the cut are the ones of the
[earlier ratio grid](RATIO_FLOW.md#3-the-fixed-direction-variation-and-the-flow).
Every trial ends in certified exclusion, transversality or
subdivision. A depth or restart failure fails that entire tile.

## 2. Separating the two signs

Suppose a stationary shot remains. We have \(S>2\) by §1.
Combining the [small-\(X\) grids](FIFTEEN_SMALL_X.md) at
\(P\ge2/9\) and [large-\(X\) grids](FAR_X.md) at \(P\le2/9\)
gives \(t<1/8192\) in both cases, hence \(s>509\)
by \(2t_D(509/1024)>1/8192\). Throughout,
\[
        PD^2=4A^2/S<1/32,\qquad K^2=4AtPD^2 .
\]

* **Large \(P\).** If \(P\ge2/9\), the
  [grids at small \(g\)](AXIS_ZERO_G.md) give \(D<1/16\)
  and \(cV>1\). Thus \(S>5.68\), using
  \(4A(509/1024)^2\cdot256/(11/4)>5.68\).
  The basic angular estimate is
  \(K^2<(1/2)2^{-13}(11/4)2^{-8}=11/2^{24}\).
  For the sharper bound \(K<3/8192\) use the angular
  tiles of that same calculation.
* **Small \(P\).** If \(P\le2/9\) then \(t<2^{-16}\)
  by the large-\(X\) result. The
  [scalar separation](JET_SEPARATION.md) gives
  \(g+D/2>8P\). Consequently
  \[
     3Vc=\log\frac{P}{g+D/(2(1-\widehat g))}<-\log 8.
  \]
  We also have \(P<3/64\). The [lower grid](MICRO_X.md)
  improves the volume estimate to \(t<2^{-20}\), hence \(V>27z\)
  and \(K^2<(1/2)2^{-20}/32=2^{-26}\), so \(K<1/8192\).

In particular the common face \(P=2/9\) cannot support a stationary
shot. Both rows imply \(K<K_*\). Since \(k(639/1280)>3/8192\) and \(k\) decreases, a remaining
shot would have \(m>639/1280\), or \(s>511.2\). Both rows prove the claimed
displacement interval. In either row we can now require
\(g+P>2^{-24}\) and \(g+D>2^{-24}\) by the
[positive-\(J\) vertex proof](VERTEX_FLOW.md).

## 3. Counts and connectivity

For \(K_*\le K<32/729\) each fixed signed \(c\ne0\)
has exactly one simple nonconstant limiting shot. Indeed
[properness](TUBE.md#6-from-the-derivative-to-connectivity) makes
the count constant on each open half-line, and the count at
large absolute direction is one. Both signed projected counts
therefore vanish. The interval occupies **99.166%** of the
full \(K\) interval, measured in the angular constant.

The new closed interval from \(K_*\) to \(k(125/256)\) is compact
in the interior. Apply the [compact matching argument](ELEVENTH_FLOW.md#5-what-follows-for-connectivity)
there. A loss of regularity along orders going to infinity would
give a singular limiting stable shot or a failure of the
homogeneous-end estimate. Both are excluded. The marked circle
at the previous endpoint thus transports over this interval
for all sufficiently high orders. Combining the two thresholds
gives one completed circle and one interval per sign after
deleting the two Kerr resonances, uniformly for \(K_* \le K<K_n\)
at sufficiently high orders. At and above \(K_n\) the
[cap cases](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection)
apply. The threshold in order is existential.

Below \(K_*\), write \(W_b=\log(1/(b t_D))\), positive here
for \(b=2,5.68\). For a remaining stationary shot, \(V<W_2\)
on the negative side and \(V<W_{5.68}\) on the positive side.
Hence for
\[
       -\frac{\log 2}{W_2}\le c\le\frac1{W_{5.68}},\qquad c\ne0 ,
\]
there is also exactly one simple shot. The displacement bounds
exclude all stationary points in this interval and properness
continues the [known count near zero](UNIFORM_MODE.md) on
each side. In particular all negative directions are settled
for \(K\ge1/8192\), by the same argument starting at large
negative \(c\). The upper bound on \(V\) here is a restriction on
stationary shots only.

The [small positive interval](ZERO_DIRECTION.md) supplies an
existential \(K_s>0\) with both counts zero. We have no
quantitative lower bound for that particular \(K_s\) here.
The [subsequent all-angle proof](FULL_PROJECTION.md) closes the
gap directly and gives the uniform high-order diagram. The
topology at every finite order remains open.

The [third-vertex calculation](G_VERTEX.md) further extends the
negative ray to \(c\le-171/512\) for all \(K\),
\(c\le-1/3\) for \(K\ge2^{-1575}\) and
\(c\le-5/16\) for \(K\ge2^{-53}\).

## 4. Replay

Use Python 3 with assertions, SymPy, and Clang C++20 under
the [binary64 assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first command checks algebra, comparisons, grid bookkeeping
and saved records. The second also recompiles and reintegrates
a tile per solver. The final two commands repeat the full
calculation in §1 for \(P\ge1/10\).

~~~sh
python3 -B verify_double_wedge.py
python3 -B double_wedge.py --sample double_wedge_tiles.txt
python3 -B double_wedge.py --jobs 8 --record fresh_wedge.txt
cmp fresh_wedge.txt double_wedge_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Excluded | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| core | 96 | 5,505,656 | 5,491,572 | 198,866,034 | 855,475 | 1,884,181 | 14,084 | 31 |
| flank | 96 | 1,287,782 | 1,287,740 | 40,062,990 | 79,656 | 564,385 | 42 | 19 |
| Total | 192 | 6,793,438 | 6,779,312 | 238,929,024 | 935,131 | 2,448,566 | 14,126 | 31 |

The [saved rows](double_wedge_tiles.txt) give the zero-based
solver index, executable arguments, then nodes, axis attempts,
trial steps, transverse leaves, exclusions, cuts and maximum
depth. Both generated sources matched those used for all
retained tiles byte for byte. Sample replays matched the recorded
counts. Counts cover the subdivision trees, including rejected
attempts. Auditing them does not reproduce the interval inequalities.

Across all eight records the [combined audit](double_wedge_replay.txt)
checks 25,074 tiles with 1,478,038,937 trial steps. These totals
include overlapping regions and failed attempts within successful
subdivisions. The scalar calculations in
[JET_SEPARATION.md](JET_SEPARATION.md) and
[the third-vertex proof](G_VERTEX.md) have separate replays.

For the other integrations see [the side cover](SIDE_X.md),
[the large-\(X\) calculation](FAR_X.md), [its extension](MICRO_X.md),
[the small-\(X\) calculation](FIFTEEN_SMALL_X.md),
[the additional angular tests](AXIS_ZERO_G.md),
[scalar separation](JET_SEPARATION.md) and the
[vertex calculation](VERTEX_FLOW.md#4-the-exits-and-verification).
