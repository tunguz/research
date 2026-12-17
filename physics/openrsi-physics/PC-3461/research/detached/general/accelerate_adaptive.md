# Adaptive exclusion in the sum of the two endpoint jets

Let \(n\ge4\cdot10^{21}\) and \(0<K\le7/160\). Order the ends
by increasing inward slope and normalize the first slope to 1. Put
\(g=G(0)\), \(P=G_x(0)+2g(1-g)\), \(K=2gPD\) and \(H=P+D\).
Consider a non-affine profile at which the matching equations fail
to give regular local coordinates including \(K\).

**Computer-assisted exclusion.** Such a critical point cannot have

1. \(g\ge1/2\) and \(H\ge1/128\), or
2. \(g\le1/2\) and \(H\le7/16\).

The first assertion uses the raw finite jet bounds directly. The
second also uses the [fine scalar mask](accelerate_guards.md).
Together with the [vertex calculation](accelerate_faces.md),
this leaves only \(g<1/2,\ H>7/16\). Excluding these two regions
alone does not decide connectivity. The argument is outside Lean.

## 1. Why one successful direction suffices

At a critical point the [finite selection and comparison](effective_shadow.md)
apply. In particular, at least two of the three jets exceed \(2^{-41}\).
The [axis bounds](effective_band.md#2-the-direct-angular-calculation)
and increasing volume through the incoming cut give
\[
 0<g<1,\quad 0<P<11/4,\quad 0<D<4,\qquad
 g^2P\le A=2m^3(1-m)\le1/8,\qquad
 (6g-4)gP+P^2+2gD>0 .
\]
Here \(K=k(m)=8m^3(1-m)^2(1-2m)\), \(1/3<m<1/2\). The driver
checks \(k((1+(81/1024)^2)/3)>7/160\) for the comparison budget.
It clips angular enclosures at binary64 \(0.04376\), strictly
between \(7/160\) and \(k(343/1024)\), and uses monotone bisection
on \([343/1024,1/2]\). There is no positive lower cutoff on \(K\).

Try the four raw tangent vectors
\[
 (\delta g,\delta P,\delta D)=\pm(g,-P,0),\qquad
                              \pm(g,0,-D).
\]
Each has \(\delta K=0\), so all annihilate the reduced residual
at a hypothetical critical point. The regular initial station is
\(x=5/32\) or \(3/8\), with degree 28 axis arithmetic. Both lie
between \(1/8\) and \(1/2\), so \(x(1-x)\le Q\le x(1+2x)\) gives
the same \(.1<s<2\) and variation budget as in the
[comparison proof](effective_shadow.md#3-applying-the-lemma-to-interval-calculations).
The raw jet velocities are bounded by 4. At most 450 physical steps
of length at most \(3/8\) keep the tests before \(s=200\).

The raw Taylor arithmetic and pressure conditioning use the
[padded solver](effective_shadow.py) with the
[canonical radial and cone tests](scale_upper.md#3-earlier-decisions-at-high-warp).
Finite trajectory exclusions use \(0<G<1\), \(L>0\), \(Lp>0\),
\(G^3L\le A\), \(R_f>-.75\) and \(R_f+a_f/2>-\sqrt{G/2}\)
by the [finite bounds](effective_zero.md#2-finite-state-guards) and
[radial comparison](effective_shadow.md#2-a-stable-trajectory-with-a-corrected-tangent).
Within cone tests the enlarged intervals enclose a corrected stable
trajectory and derivative. A successful positive cone for **any**
one vector contradicts tangency. All state, derivative and shared
pressure radii retain their \(2^{-500}\) comparison allowances.
An inconclusive enclosure triggers subdivision.

## 2. Closed charts and adaptive subdivision

Use chart variables \(s=g-F(P,H),P,H\), with \(s\) now a chart
coordinate. Reconstruct \(g=s+F,\ D=H-P\) in the axis Taylor
arithmetic. For every direction use
\[
 \delta H=\delta P+\delta D,\qquad
 \delta s=\delta g-F_P\delta P-F_H\delta H .
\]
The signed linear part is evaluated for each vector, and common
derivative remainders use componentwise maxima of their absolute
weights. No division by a vanishing jet occurs.

For \(g\ge1/2\), \(P\le1/2\) and \(H<9/2\). Cover
\(2^{-a}\le H\le 2^{1-a}\), \(-2\le a\le7\), using the following
charts. The column `n` in the [replay table](accelerate_adaptive.tsv)
denotes \(a\), independent of the order of the solution.

* For \(a\le1\), set \(r=2^{-a-1}\), \(t=\min(2r,1/4)\).
  Use \(P\in[0,2t]\), \(F=-(P+H-3r)/2\) and
  \(s\in[1/2-r/2,1+t+r/2]\). These are the four wide roots.
* For \(2\le a\le7\), set \(h=2^{-a-3}\) and center the
  \(P,H\) intervals of radius \(h\) at \((2i+1)h,(9+2j)h\)
  respectively, \(0\le j<4,\ 0\le i\le4+j\). Their union
  covers \(0\le P\le H\). With \(x,y\) the centered coordinates
  multiplied by \(2^a\), take
  \[
  F=c_0+x(c_1+c_3x+c_4y)+y(c_2+c_5y).
  \]
  The six [integer coefficients](accelerate_adaptive.coeffs)
  in row \(32(a-2)+8j+i\), counted from zero, are scaled by
  \(2^{-22}\). They were chosen by local least squares on
  exploratory shooting data. Interval evaluation verifies
  \(-1<F<2\) on each tile, so \(s\in[-2,2]\) always covers
  \(0\le g\le1\). **No accuracy assumption on the fit is used.**
  Split \((a,i,j)=(2,0,1)\) into \(8\times8\) equal closed
  subtiles. This gives 223 upper roots in total.

For \(g\le1/2\) the fine scalar mask already forces \(512H>161\).
Cover \([5/16,7/16]\) using \(a=2,\ j=1,2\) above with \(2\times2\)
and \(4\times4\) subtiles respectively. This gives 136 lower roots.
Each retained mask row \(u,v,w,z\) gives bits at
\((u,v,k)\) for \(w\le k<z\) in the grid \((256g,128P,512D)\).
Only bits with \(4v+k\le256\) can meet \(H\le1/2\).
For a surviving point its grid indices obtained by flooring
belong to the queried integer intervals, clamped at the domain faces.
The face \(g=1/2\) can use index 127. At any grid tie all incident
closed cells within the mask domain must survive if the point exists.
Thus a query with no live bit excludes the entire chart box.
This test is confined to the lower roots.

The signed `f` column distinguishes the upper split (\(-8\))
from the lower splits (\(2,4\)), with `b,d` indexing the \(P,H\)
subtiles. Unsplit upper roots use \(f=0\). Split roots use the
later station \(3/8\), the others \(5/32\).
For a fitted chart put \(m_r=\max(r_P,r_H)\) using interval radii.
Bisect \(s\) when
\[
   r_s>\max(\sigma m_r,\min(4m_r,|s_{\rm center}|/4)),
\]
otherwise bisect the larger base interval. Here \(\sigma=1/8\)
on split roots and \(1/2\) elsewhere. The wide roots use
power weights in the center of \(H\) only to select the next
coordinate. The driver checks the dyadic bit budget from the
actual maximum depth, the two-child tree count for each root,
and multiplicity one on a common refinement of the root interiors.
The C++ recursion checks exact center offsets at every bisection.
Both children include the dividing face.

## 3. Replay and a controlled comparison

| Region | Roots | Nodes | Cone leaves | Exclusions | Step trials | Depth |
|---|---:|---:|---:|---:|---:|---:|
| Upper | 223 | 1,679,913 | 313,308 | 526,760 | 52,800,897 | 39 |
| Lower | 136 | 831,974 | 120,196 | 295,859 | 32,800,818 | 31 |
| Total | 359 | 2,511,887 | 433,504 | 822,619 | 85,601,715 | 39 |

On \(P\in[0,1/512],\ H\in[1/128,5/512]\) with \(g\ge1/2\),
keeping the adaptive settings fixed, a flat chart \(F=3/4\)
required 45,145 nodes and 1,544,081 step trials. The fitted
chart took 4,805 nodes and 139,200 trials. That is a factor
of 11.1 in step count on this tile. It is a local comparison.

Run from the PC-3461 root. The lower proof also requires the
[scalar mask replay](accelerate_guards.md). The `--algebra` mode
checks bookkeeping and arithmetic margins only.

```sh
python3 research/detached/general/accelerate_adaptive.py --algebra
python3 research/detached/general/accelerate_adaptive.py --jobs 4
python3 research/detached/general/accelerate_adaptive.py --benchmark
```
