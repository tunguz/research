# An explicit order threshold on an upper angular interval

Work in the negative cosmological constant problem with ordered
axes and arbitrary slope ratio. Write
\[
 k(m)=8m^3(1-m)^2(1-2m),\quad K=k(m),\quad
 \gamma=\sqrt{3m-1},\qquad 1/3<m<1/2 .
\]
Define
\[
 K_b=7/160,\quad K_e=k((1+(81/1024)^2)/3),\quad K_*=32/729 .
\]
Thus \(K_b=.04375,\ K_e=.04388928436294655\ldots\) and
\((K_*-K_b)/K_*=17/5120\), about \(0.332\%\).
Here \(K_n\) denotes the homogeneous resonance and \(M_n\) the
order maximum. Completion includes the affine resonances.

**Computer-assisted results.** Each row gives a sufficient bound.

| Order | Angular range | Conclusion |
|---|---|---|
| \(n\ge4\cdot10^{21}\) | \(K_b\le K\le K_e\) | Regular projection to \(K\). The completed fibers form a product with two marked sections. |
| \(n\ge10^{10^{12}}\) | \(K\ge K_b,\ n\gamma\ge8\cdot10^{10}\) | Exactly one circle with two affine marks at each level. One open arc of each sign. |
| \(n\ge10^{5\cdot10^{15}}\) | \(K_b\le K<K_*\) | Completed disk, full angular diagram and signed connectivity on the strip. |
| Every order | \(0<\gamma\le e^{-10^{16}}\) | Full angular diagram on this much thinner strip. |

In the first row the argument does not count any additional circles.
The second and third rows exclude detached components meeting the
specified intervals. The fourth is the [separate upper theorem](effective_top.md).
The very large bounds in the middle rows come from having to reach a
known fiber across a region of very small \(\gamma\).
**No numerical order cutoff for the whole angular range follows.**
The [all-angle search](effective_search.md) gives a terminating
procedure for computing one. The [depth-four trial](effective_enclosures.md#4-replay-and-limits)
left 8,990 leaves unresolved.

The [subsequent computation](accelerate_band.md) extends the upper
interval, proves a separate regular lower interval and localizes the
remaining search. The tables here record the original calculation.

## 1. A bound for transferring cone tests

At the smaller-slope axis use unit inward slope. Put
\[
 g=G(0),\quad P=G_x(0)+2g(1-g),\quad K=2gPD,\quad
 S=2(1-g)(P-g)-D,\qquad X=\partial_P+2(1-g)\partial_D .
\]
The [strict limiting sign](scale_upper.md) holds for every regular
stable half-line. The [finite comparison](effective_shadow.md)
allows the cone tests used to prove it to be applied at a finite match
under the explicit condition
\[
 n\gamma^2\ \ge\ 10^6(2.1\cdot10^{13}+2100\log\mathcal M),
 \qquad \mathcal M=10^{220}\gamma^{-10}.                         \tag{1}
\]
The comparison corrects the pressure and its derivative at a late
cut and propagates both changes backwards. The comparison orbit
approaches the positive equilibrium but need not be regular at the
original axis. Consequently every exclusion used to locate the
initial data must be justified on the **finite** trajectory.

Two applications will be used.

* At a failure of regular projection every axis variation at fixed
  \(K\) annihilates the reduced finite matching residual. A positive
  cone for just one such corrected variation is impossible.
* At the [selected maximum on a detached component](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity)
  the finite derivative in direction \(X\) vanishes. By
  [finite selection](effective_zero.md#1-which-axis-is-selected)
  the selected end is the smaller-slope end. A positive cone on
  the corrected variation in this direction is impossible as well.

When \(\gamma\ge81/1024\), we have \(\log\mathcal M<600\).
Thus \(n\ge4\cdot10^{21}\) implies (1) **all the way to
arbitrarily small positive \(K\)**. This controls the comparison
error. The angular and jet coverage of successful tests is a
separate issue.

## 2. The direct angular calculation

We prove that both failures in §1 are impossible on the entire
closed slab \(K_b\le K\le K_e\) under (1). Only the
[finite pressure and jet bounds](effective_zero.md#5-finite-upper-bounds-for-both-jets-and-the-initial-volume)
are needed to start. They hold in the first case by the same proof
using [positive pressure at a critical profile](../../../FINITE_VERTICES.md#1-positive-pressure-through-the-cut).
In particular
\[
 0<g<1,\quad 0<P<11/4,\quad 0<D<4,\quad g^2P\le1/8 .
\]
Let \(c_*\) be the binary64 value of .0438893 and put \(s=c_*-K\)
in the interval code. The [driver](effective_band.py) uses
\[
 64g\in[i,i+1],\quad 32P\in[j,j+1],\quad
 0\le s\le10/65536,\qquad 0\le i<64,\quad 0\le j<88 .
\]
Since \(c_*>K_e\) and \(c_*-10/65536<K_b\), this covers both
endpoints. Omit \(i^2j>16384\) by the volume bound and
\(8(i+1)(j+1)\le89\) by \(8gP>K\ge K_b\).
For \(18\le i\le22,\ 12\le j\le16\) split each tile into
\(8\times16\) equal closed subtiles. There are 5,360 roots.
The partition check also counts every fine cell independently.

The pressure test \(P U_x(0)=P^2/g+(6g-4)P+2D>0\)
for \(U=\log(G^2P_{\rm warp})\) gives the equivalent polynomial
lower bound
\[
 K>P^2((4-6g)g-P)
  =32/729-(P-4/9)^2(P+2/9)-6(g-1/3)^2 P^2 .
\]
We use this, the displayed jet bounds and the angular interval
in the initial tests. The series takes \(D=(c_*-s)/(2gP)\)
directly in the Taylor arithmetic, as in the
[angular chart](scale_top.md#continuous-cover). A failed division
requires subdivision. There is no sign restriction on \(S\),
small-curvature exclusion, or fitted relation between the jets.

The two passes use the following variations in \((g,P,s)\).

1. Pass X tests \((0,1,-K/P-4gP(1-g))\), which fixes \(g,S\).
   Its angular increment \(2g(D+2(1-g)P)\) is positive.
2. Pass K tries \(\pm(1,0,0)\) and \(\pm(0,1,0)\) with zero
   angular increment. The absolute weights \((1,1,0)\) bound
   all four in the derivative remainders. At each cone evaluation
   use the actual signed linear combination. Any one success
   suffices in this pass. The choice may vary between boxes.

Start with the degree-28 axis calculation at \(x=1/8\) if the
pressure lower bound exceeds \(3/4\), otherwise at \(x=3/8\).
There are at most 480 steps of physical time at most \(3/8\).
All uncorrected exclusions use the finite bounds through the
incoming cut, including the strengthened \(R_f>-.75\) of the
[comparison proof](effective_shadow.md#2-a-stable-trajectory-with-a-corrected-tangent).
Use the [canonical radial guard and wide cone](scale_upper.md#3-earlier-decisions-at-high-warp)
and the ordinary fallback cones. This removes the extra barriers
of the earlier angular calculation which required \(x\ge1/4\).
State, derivative and pressure-conditioning radii include the
[comparison allowances](effective_shadow.md#3-applying-the-lemma-to-interval-calculations).
The cone inequalities use the corrected orbit and its future.
The fixed-level case allows zero forcing in the varying-angular
test by the same inequalities.

The frame choice follows the angular chart. Subdivide \(s\)
when its radius exceeds \(.016\max(r_g,.72r_P)\), otherwise
split the larger weighted base interval. The solver verifies
the exact displacements. The driver checks every exit status,
returned key, binary tree count, source digest and overall totals.
A failed test cannot be counted as an exclusion.

## 3. Counting by continuation

For \(\gamma\le81/1024\) the [two upper corridors](effective_corridor.md)
give the same regularity conclusion under (1). At any level
satisfying (1), we have \(K<K_n\) by the
[deficit estimate](../../../STRIP_ATTACHMENT.md#1-from-the-slope-count-to-attachment).
The two affine points are regular for the completed projection by
[transversality at a resonance](../../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).
Hence the projection is regular on each entire closed band
covered by §2 and the corridors under (1).

By [fixed-order compactness](../../../COMPACTNESS.md) the band is
compact. Lift unit speed in \(K\) by a vector field tangent to the
two affine sections, using local charts and a partition of unity.
The flow identifies each fiber, including its two marks, with the
fiber at one endpoint. This proves the first row and explains
why regularity alone leaves the number of unmarked circles open.

Take \(\gamma_0=e^{-10^{12}}\). For \(n\ge10^{10^{12}}\),
\(\gamma\ge\gamma_0\) implies
\(\log\mathcal M<11\cdot10^{12}\) and
\(n\gamma^2\ge e^{.3\cdot10^{12}}>10^{24}\) using \(\log10>2.3\).
Thus the product applies all the way from \(K_b\) to
\(k((1+\gamma_0^2)/3)\). At the latter endpoint, and beyond
it while \(n\gamma\ge8\cdot10^{10}\), the
[long-case calculation](effective_top.md#1-lowering-the-scaled-length-in-the-long-case)
counts exactly one circle directly. This proves the second row.

For \(n\ge10^{5\cdot10^{15}}\) the [completed disk](effective_top.md)
is available above the same endpoint. The marked product attaches
a collar along its boundary circle, preserving the two signs. As in
[the disk argument](../../../BOUNDED_CAP.md#7-a-uniform-order-bound-on-a-larger-strip),
the result is a closed disk with only one angular critical point.
Both signs are connected and each meets Kerr in its closure.
For ordered axes the full list on this strip is therefore

| Level within the strip | Non-affine fiber |
|---|---|
| \(K<K_n\) | One open arc of each sign |
| \(K=K_n\), even \(n\) | Empty |
| \(K=K_n\), odd \(n\) | One negative open arc |
| \(K_n<K<M_n\), odd \(n\) | One negative circle |
| \(K=M_n>K_n\), odd \(n\) | One negative point |
| \(K>M_n\) | Empty |

Here \(M_n=K_n\) for even orders. This is a count of angular
fibers with the slope ratio free.

## 4. What is excluded below the strip

At \(n\ge10^{5\cdot10^{15}}\), any detached component would lie
**entirely** at \(0<K<K_b\). Take the positive maximum of
\(g|S|\) on its union with its reflection. Existence and selection
follow from [the maximum argument](equal_switch.md#1-a-single-derivative-sufficient-for-connectivity).
The following two exclusions at such a maximum require just
\(n\ge4\cdot10^{21}\) if the maximizing level itself is below \(K_b\).

* At least two of \(g,P,D\) exceed \(2^{-41}\). Indeed otherwise
  the [normalized exit](effective_zero.md#4-a-test-with-error-allowances)
  supplies a positive test with tolerances \(2^{-600}\). The
  [comparison](effective_shadow.md) fits inside those tolerances,
  contradicting vanishing on \(X\). The exit normalization absorbs
  any time spent near the vertex before applying the error estimate.
* The maximum lies outside [the polynomial band (1)](bend_normal.md).
  In that band, repeat [the four tests](scale_upper.md#2-cover-of-the-full-interior)
  with the enlarged radii. The input clipping uses only the band,
  positive initial pressure and the actual angular range. Each
  surviving leaf proves positivity on the four variations
  \[
      X\ \pm (37/64)(1,0,0)\ \pm (17/64)(0,-2(1-g),1)
  \]
  in coordinates \((2\log g,P,D)\). All four change \(K\).
  Correct their tangents on a common stable orbit using the
  [varying-level estimate](effective_interior.md). The late
  normal is linear, and each evaluation on it is strictly
  positive. Their average would have to be tangent by §1.
  This gives the contradiction. We do not need an estimate on
  the minimum angle of the *finite* matching surface.

Thus the remaining search for a detached maximum below the strip
can impose, in addition to the earlier slope and mode estimates,
\[
\begin{gathered}
 0<g<1,\quad 0<P<11/4,\quad 0<D<4,\quad K=2gPD<K_b,\\
 2K^2 A<g^2P\le A=2m^3(1-m),\quad K>P^2((4-6g)g-P),\\
 \text{at least two jets above }2^{-41},\qquad
 (g,P,D)\ \text{outside band (1) of the curvature test}.
\end{gathered}
\]
The incoming trim is 5 throughout this remaining search by
[the finite volume estimate](effective_zero.md#5-finite-upper-bounds-for-both-jets-and-the-initial-volume).
The comparison needs only bounded propagation even as \(K\downarrow0\).
The [existing localization proof](slope_contact.md#7-inside-the-polynomial-band)
is for exactly regular stable half-lines. Applying its exclusions
directly to the corrected orbit would assume regularity at its
past axis. Proving corresponding exclusions at the true finite
axis or completing the cone cover on the remaining jets would
suffice for an explicit all-angle connectivity cutoff via the
maximum argument. The corresponding fixed-level count would need
a separate test for angular regularity.

## 5. Reproduction

From the PC-3461 directory use Python with assertions, SymPy and
the existing [C++ interval arithmetic conventions](../../../MIDDLE_FLOW.md).
Use the [transfer](effective_interior.md#6-scope-and-replay) and
[vertex](effective_zero.md#4-a-test-with-error-allowances) replays
for their prerequisites. Run the following new checks.

~~~sh
python3 -B research/detached/general/effective_interior.py
python3 -B research/detached/general/effective_zero.py --jobs 4
python3 -B research/detached/general/effective_zero.py --jets --jobs 4
python3 -B research/detached/general/effective_top.py
python3 -B research/detached/general/effective_corridor.py --jobs 4
python3 -B research/detached/general/effective_band.py --jobs 4
python3 -B research/detached/general/effective_shadow.py --jobs 4
~~~

The last two drivers support `--algebra` for partitions, margins
and solver hashes only. Use `--source K` or `--source X` with the
[angular driver](effective_band.py), and `--source` followed by
`L`, `B`, `W`, `X`, `Z` or `U` with the
[polynomial driver](effective_shadow.py) to inspect a generated
translation unit. The full replays use the same closed tiles
including seams as in the respective proofs.

| Calculation | Roots | Nodes | Cone leaves | Excluded | Trial steps | Max depth |
|---|---:|---:|---:|---:|---:|---:|
| Angular X | 5,360 | 2,191,498 | 109,243 | 989,186 | 54,615,721 | 18 |
| Angular K | 5,360 | 2,272,562 | 139,707 | 999,254 | 58,535,036 | 18 |
| Polynomial band | 1,700 | 5,520,894 | 856,238 | 1,905,059 | 279,710,389 | 26 |

The [replay summary](effective_replay.txt) includes the generated source
hashes and the auxiliary checks. The interval computations test continuous boxes. The proof also
uses analytic estimates, terminal elimination and a compactness
argument. These new steps have no Lean verification.
