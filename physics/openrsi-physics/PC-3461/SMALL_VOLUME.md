# A small-volume test beyond \(m=13/32\)

Use [the preceding notation](VOLUME_FLOOR.md) on ordered nonconstant
regular stable shots with inward slope one. In particular
\[
  z=3m-1=d^2,\quad K=k(m)=8m^3(1-m)^2(1-2m),\quad
  A=2m^3(1-m),\quad t=g^2 P/A,\quad V=-\log t,\quad
  D=K/(2gP),\quad X=\sqrt{2m(1-m)/P}.
\]

**Computer-assisted theorem.** The fixed-direction derivative
\(\mathcal D_c\Phi\) is nonzero in both of these regions.
\[
 \begin{array}{ll}
   13/32\le m\le27/64,& t\le1/16,\\
   13/32\le m\le 53/128,& t\le1/8.
 \end{array}
\]
The calculation is independent of accessibility and outside Lean.
It concerns only the projection to \(c\) on the limiting section.

## 1. Initial reductions

On the whole angular range in the first row,
\(K\ge k(27/64)=134730135/4294967296>2^{-44}\).
As in [the preceding cover](VOLUME_FLOOR.md#1-four-covers),
the [volume and direction bounds](VOLUME_CUT.md) and the
[jet estimate](TRIJET.md) show that any stationary shot with
\(t\le1/8\) satisfies
\[
  1/512<2K^2<t,\qquad P<11/4,\quad D<4,\quad
  V>7z,\quad -5/16<c<1/4.
\]
Indeed \(7z<2<\log 8\). We use
\(X^2>16/99\) and \(|\log X+cV|\le V/6\).

**Small initial \(g\).** Exclude
\(g\le1/16\) by the scalar calculation of [the preceding proof](VOLUME_FLOOR.md).
In the initial box \([0,11/4]\times[0,4]\times[0,1/16]\)
in \((P,D,g)\) enforce \(t\le1/8\) and
\(k(27/64)\le K\le k(13/32)\).
These tests use the inherited interval bisections for \(A\).
The new cell limit is 1,500,000. All scalar leaves are excluded
without using a direction assumption.

**Lower chart.** For \(t\le1/16\) take \(g\ge1/16\).
Since \(2m(1-m)(1-2m)\) decreases to a value exceeding \(4/53\),
the formula \(D=2m(1-m)(1-2m)X/\sqrt{t}\) gives \(X<53\sqrt t\).
Together with \(X\le t^{-23/48}\), this implies
\(X^{47/23}<53\) and \(X<7\).
Use the unchanged lower chart of [the volume floor](VOLUME_FLOOR.md)
with the new angular range and enable the [positive-end cone](MID_CONE.md).
The affine cuts test the necessary signs for
\(-5/16\le c\le1/4\).

**Upper chart.** For \(1/16\le t\le1/8\) the previous
direction exclusion leaves \(|c|\le1/4\), so
\(6/16<X\le16^{5/12}<52/16\).
Here we center the [tilted volume calculation](TILTED_STRIP.md)
on the left angular endpoint by using
\[
     S=t+4(m-13/32),\qquad \nabla t=(0,1,-4).
\]
The tilt follows the variation of the double-end volume.
At fixed \(m\) the derivative is still taken with \(\delta S=1\).
The dyadic centers in this formula are exact. Subtracting
\(13/32\) from the center of \(m\) is exact by Sterbenz's lemma.
The shift is a multiple of \(2^{-52}\), which is also an integer
multiple of one unit in the last place of the \(S\) center.
The difference is positive and no larger than the \(S\) center.

Use the two polynomial direction cuts at \(1/4\), the bounds
on \(t,V\), and the same physical flow and tangent calculation.
For the incoming test use [rows B and C](UNIFORM_MODE.md#1-three-incoming-cones)
with their own guards, except on \((j,n)=(9,423)\). For that tile
use [the larger incoming cone](HALF_CONE.md) through \(d=1/2\).
Here \(d^2\le3(53/128)-1=31/128<1/4\). In the radial width
replace \(A_0\) by \(A_0-\alpha(1+\sup R)\) and then subtract
\(b\sqrt{\sup M}\) as before. The existing \(10^{-8}\) downward
allowance covers binary64 evaluation of these bounded constants.
The test at the positive end remains enabled.

## 2. Mesh and replay

Write \(I_i=[i,i+1]\). In both physical charts take \(X\in I_i/16\).
Use \((j,n)\) for the tile indices.
All intervals are closed, with inclusive integer ranges.

* Lower chart. Use \(t\in[2^{-j},2^{1-j}]\), \(m\in I_n/256\),
  with \(6\le i\le111,\ 5\le j\le9,\ 104\le n\le107\).
* Upper chart. Take \(m\in I_n/1024\), \(S\in I_j/64\)
  with \(6\le i\le51,\ 416\le n\le 423\).
  Put \(b=\lfloor(n-416)/4\rfloor\) and take \(4+b\le j\le8+b\).

For each upper tile, the shift \(4(m-13/32)\) lies in
\([b,b+1]/64\) on that angular row. The stated grid therefore
covers the entire \(t\) interval there and stays within
\(3/64\le t\le9/64\).

Use the [replay script](small_volume.py) with Python 3 and
Clang C++20. It retains the original arithmetic assumptions and
source digest checks. The first command recomputes the new interval
inequalities, using the cone theorems above. The second verifies
only rational margins, mesh
indices and the [stored subdivision counts](small_volume_tiles.txt).

~~~sh
python3 -B small_volume.py --jobs 3
python3 -B small_volume.py --audit small_volume_tiles.txt
~~~

Every tile passed. The first column gives the solver, and the
depth is the maximum for the corresponding tiles.

| Solver | Tiles | Nodes | Axis attempts | Trial steps | Tangent successes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Jet | 1 | 521,671 | 459,114 | 4,531,690 | 0 | 198,294 | 62,542 | 28 |
| Lower | 20 | 1,112,148 | 1,099,546 | 33,750,224 | 0 | 544,532 | 12,602 | 15 |
| Upper | 40 | 638,042 | 597,371 | 30,547,985 | 74,165 | 205,105 | 40,671 | 23 |
| Total | 61 | 2,271,861 | 2,156,031 | 68,829,899 | 74,165 | 947,931 | 115,815 | 28 |

Every leaf either failed a necessary condition for a stable shot
or passed a tangent test.
This proves the stated exclusion, leaving larger angles and
volumes for separate analysis.
