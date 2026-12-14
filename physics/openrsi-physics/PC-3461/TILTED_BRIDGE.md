# The projected band from seven to eight times the scale

Write \(z=3m-1=d^2\), and use \(t=e^{-V},X,c\) and
\(\mathcal D_c\Phi\) of [the preceding volume calculation](VOLUME_FLOOR.md).

**Computer-assisted theorem.** Every nonconstant regular stable shot
with ordered axes in the following closed band satisfies
\(\mathcal D_c\Phi\ne0\).
\[
         92/256\le m\le94/256,\qquad 7z\le V\le8z .
\]
Both signs and all directions are covered. There is no accessibility
assumption. This calculation is outside Lean.

## 1. An incoming cone through \(d=.36\)

We give the new row separately, as it applies beyond this band.
Use the [incoming cone notation and equations](ALL_CONE.md).
In this section \(M=-U\) and \(X=U+.75d^2 E^2\) are the canonical
variables. At a cut of a regular stable half-line assume
\[
     .27\le d\le.36,\qquad M\le1,\quad p\le2,\quad
     |E|\le1.25,\quad R\le1.2 .
\]
For a variation at fixed \(m\), put \(D_1=\delta Y+L\delta X\).
Sufficient conditions for transversality are
\[
 \begin{gathered}
 D_1\ne0,\qquad |\delta X|\le1.03|D_1|,\qquad
 |Y\delta R|\le(2.42-1.60\sqrt M)|D_1|,\\
 M\left(H^2(\delta E)^2+(\delta B)^2\right)\le1.25^2D_1^2 .
 \end{gathered}
\]

Here are the changes to the [incoming test](ALL_CONE.md#1-stable-states).
The [interval replay](tilted_bridge.py) in 24, 16 and 80 bins
respectively on \(0\le d\le.36,0\le M\le1,|E|\le1.25\) verifies
\[
 F<1.21,\quad A>.20,\quad b_0>.28,\quad |b_1|<.22,\quad
 b_2>2.2\Omega^2,\quad \Omega^2>2.98,\quad .75d/\Omega<.16.
\]
As \(.22(1.25)<.28\), we have
\(D\ge-2M+2.2\Omega^2E^2\). The same continuation keeps
\(R\le1.2,\ p\le2+1.2M_{\rm cut}\le3.2\).
At a first exit \(|E|=1.25\) one would have
\[
       D\ge-2+2.2(2.98)(1.25)^2>2.4(3.2)\ge2Rp,
\]
which contradicts the energy identity.

Use the symmetric barriers with \(g=1.48>1/\Omega^2\).
For \(R\ge0\), at or between them, the squared angular radius is
bounded by
\[
 \frac{\Omega^2E^2+Z^2}{M}
 \le \frac{2+2.4(1+.36^2\cdot1.48)}{2.2-2.4(.16)}<1.7^2 .
\]
For \(R<0\), use \(2Rp<0\) to get the smaller bound \(2/2.2\).
With these replacements the earlier barrier and
[variational face tests](ALL_CONE.md#2-the-cone) apply unchanged,
except for the guards \(p/M>.05,\ Y/M>.25\) and
\(D_1'/D_1>.015\). These positive bounds suffice for continuation
and exponential growth. The full cone test uses
\(.27\le d\le.36\), all four quarter rotations and 16 closed
direction bins per quarter. It passed 317,806 cells with 158,935
leaves.

## 2. Physical coordinates and coverage

Return to the initial jet coordinate \(X=\sqrt{2m(1-m)/P_i}\).
The grid bounds also work through \(m=96/256\), though the tile
list in this proof ends at \(94/256\). In \(5/64\le z\le1/8\)
we have \(V\le1\) and \(t>1/8\), so [the volume proof](VOLUME_CUT.md)
allows us to restrict to \(|c|\le1/4\). This gives
\[
 10/16<e^{-5/12}\le X\le e^{5/12}<25/16 .
\]
Following [the previous tilted calculation](TILTED_STRIP.md),
now take
\[
 S=t+12(m-23/64)=t+4(z-5/64).
\]
With \(w=z-5/64\) we have
\[
 16/32<e^{-5/8}(1-8w)+4w\le S\le e^{-7z}+4w<20/32.
\]
These bounds use the tangent line to \(e^{-8z}\) at \(5/64\)
and the maximum of a convex function at an endpoint.
The rational checks use the degree 11 positive exponential sum
and twice the first omitted term for its tail.

Use 32 tiles in \((S,m)\), with the following input intervals.
\[
 X\in[i,i+1]/16,\quad S\in[j,j+1]/32,\quad m\in[n,n+1]/1024,
 \qquad 10\le i<25,\quad16\le j<20,\quad368\le n<376.
\]
The physical \(t\) stays in \([5/16,5/8]\) on the whole grid.
In the [initial series](TILTED_STRIP.md#2-transport-and-cuts)
the row of derivatives of \(t\) becomes \((0,1,-12)\).
The center is still exact. The difference in \(m\) is a multiple
of \(2^{-54}\), and its product by 12 is a multiple of
\(2^{-52}\) with magnitude below one. Subtracting this from
the \(S\) center gives a multiple of \(2^{-53}\) in \((0,1)\).

Use both inherited polynomial cuts at \(1/4\), the bounds
\(7z\le V\le8z\), and the original physical propagation, derivative,
arithmetic and termination rules. For \(n=368,369\) the cut tests
remain as before. From \(n=370\) onward add the row of §1 to
the incoming test and require \(|E|<1.25\) in that test.

## 3. Replay

Run from the problem directory with Python 3 and Clang C++20.

~~~sh
python3 -B tilted_bridge.py --jobs 3
python3 -B tilted_bridge.py --audit tilted_bridge_tiles.txt
~~~

The first command recomputes the rational bounds, cone inequalities
and flow enclosures. The second checks only the rational bounds,
[tile counts](tilted_bridge_tiles.txt) and subdivision totals.
Use `--cone-only` to replay just the rational bounds and §1.

All 32 tiles passed. The solver visited 391,974 cells, with
385,921 axis attempts and 35,137,997 trial steps. The terminal
counts were 125,598 tangent successes, 64,576 flow exclusions
and 6,053 input cuts. Maximum subdivision depth was 24.
Together with the smaller-deficit and direction exclusions this
establishes the stated theorem. Larger deficits still need
separate arguments.
