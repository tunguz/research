# A continuous angular strip and the exclusion through \(11z\)

Use [the regular limiting section](NINTH_FLOW.md) with both axes
ordered and unit inward slope. For a nonconstant stable shot put
\[
\begin{gathered}
 1/3<m<1/2,\quad z=d^2=3m-1,\quad K=k(m)=8m^3(1-m)^2(1-2m),\quad A=2m^3(1-m),\\
 g=G(0),\quad P=P_i=G_x(0)+2g(1-g),\quad D=K/(2gP),\quad
 X=\sqrt{2m(1-m)/P},\\
 B=g^2P,\quad t=B/A,\quad V=-\log t,\qquad
 U=\log B,\quad h=-\tfrac12\log P,\qquad
 c=\log(\widehat g/g)/V .
\end{gathered}
\]
The affine jet \(\widehat g\) is taken at the same \(B,K\).

**Computer-assisted theorem.** The projected derivative
\[
               \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h
\]
is nonzero throughout the union
\[
      \boxed{\quad m\le119/256\qquad\text{or}\qquad V\le11z
                  \qquad\text{or}\qquad t\ge1/76 .\quad}
\]
This calculation includes components that might be inaccessible
by continuation from Kerr. It is outside Lean.

## 1. Cover of the stable section

By [the preceding proof](NINTH_FLOW.md), we may assume
\(m\ge462/1024\), \(V\ge10z\) and \(t<1/34\).
Write \(s=1024m\). In all regions where we use the physical flow
below, the [large-\(X\) proof](AXIS_TAIL.md) already covers
\(P\le2/9\), since either \(t\ge1/128\) or \(V\le11z\).
For \(P\ge2/9\) we have \(X\le3/2\).

**Upper volume.** First suppose \(t\ge1/64\). Then \(s<484\)
because \(e^{10(3\cdot484/1024-1)}>64\).
For \(462\le s\le475\) use the tilt and turn grids for
\(11/16\le X\le3/2\). When \(X\le11/16\),
\[
           P\ge 2(462/1024)(1-462/1024)/(11/16)^2>1 .
\]
Use the axis grid for this part and for all \(P\ge2/9\) at
\(475\le s\le484\). This treats \(t\ge1/64\) at every angle.

**Angular strip.** Use the scalar jet grid at \(462\le s\le472\),
\(t\le1/64\), and the floor grid at \(472\le s\le476\),
\(t\le1/128\). Indeed \(K\ge k(119/256)>2^{-44}\),
so a stationary shot would have \(c>-5/16\).
The [affine estimate](VOLUME_CUT.md#2-the-band-and-the-two-outer-directions)
gives \(X\le t^{-23/48}\) and \(g=mX\sqrt t<1/2\).
These two grids cover all \(P\) without requiring \(V\le11z\).

**Lower volume.** Take \(472\le s\le480\) and
\(1/128\le t\le1/64\). For \(s>476\) also impose \(V\le11z\).
Use the lower and last grids for \(11/16\le X\le3/2\).
Use the corner grid for \(X\le11/16\).
Combining this with the floor grid and upper volume argument
gives transversality at every volume through \(s=476\).
The lower volume calculation also suffices throughout
\(10z\le V\le11z\) in this angular interval since
\(e^{11(3\cdot480/1024-1)}<128\).

**Remaining angles.** At \(s\ge480\), the [small-\(X\) proof](ELEVEN_SMALL_X.md)
covers \(X\le3/2\) for \(10z\le V\le11z\). The large-\(X\)
proof covers the rest. This gives the full \(11z\) exclusion.

In particular \(t\ge1/128\) at a stationary shot requires
\[
           476<1024m<492,\qquad P>2/9 .
\]
The first inequality uses the unrestricted lower grid through 476.
The second angular endpoint follows from \(V>11z\) and
\(e^{11(3\cdot492/1024-1)}>128\).
For \(476<1024m\le480\), the corner grid also forces \(X>11/16\)
in this volume range. Since \(e^{11(3\cdot476/1024-1)}>76\),
we have \(t<1/76\) in every case.

## 2. The scalar and tilted grids

Use closed bins \(I_j=[j,j+1]\).
For both scalar grids take
\[
      (P,D,g)\in[0,11/4]\times[0,4]\times I_j/32,\qquad
                   0\le j\le15.
\]
This is the [scalar calculation](NINTH_FLOW.md#3-scalar-exclusions-and-a-uniform-volume-estimate)
with the following angular and volume bounds.

| Grid | \(K\) | \(t\) |
|---|---|---|
| jet | \([k(472/1024),k(462/1024)]\) | \(\le1/64\) |
| floor | \([k(476/1024),k(472/1024)]\) | \(\le1/128\) |

Use the shorter initial step already for \(P_{\rm center}>5/4\).
All leaves are excluded by necessary conditions for stability.

For the tilted flow use
\[
       m\in I_n/1024,\quad X\in I_i/16,\quad
       S\in I_{j-100}/256,\quad t=S+\tau_n(m-m_*),\quad
       m_*=(n+1/2)/1024 .
\]
Take \(11\le i\le23\), \(P\ge2/9\), \(V\ge10z\) in every row.

| Grid | \(n\) | \(j\) | \(t\) | Further condition |
|---|---|---|---|---|
| tilt | 462–471 | 103–107 | \([1/64,1/32]\) | |
| turn | 472–474 | 103–107 | \([1/64,1/32]\) | |
| lower | 472–475 | 101–104 | \([1/128,1/64]\) | |
| last | 476–479 | 101–104 | \([1/128,1/64]\) | \(V\le11z\) |

The first two rows need cover only through \(t=.03\) since
\(t\le e^{-10z}<.03\). As on the [preceding deep grid](NINTH_FLOW.md#4-the-volume-grids),
round \(t_D'(m_*)\) to the nearest multiple of \(1/64\).
For \(462\le n\le479\) the values of \(-64\tau_n\) are
\[
       89,86,83,80,78,75,73,70,68,65,63,61,58,56,54,52,50,48 .
\]
Thus \(|t-S|\le(3/2)/2048\), within both endpoint allowances
of each required volume interval. As before, at fixed \(m\),
\(\delta S=\delta t=1\) and
\(\delta X=X(h'_{\rm aff}+c)/t\). The same center, shear,
direction and rounding bounds apply. In particular the two
necessary affine comparisons with exponents \(1/4,5/16\)
apply throughout. We retain the incoming tests from the parent
grid, adding the row through \(d=.62\) from
[the broader cones](BROADER_CONE.md) and, except on tilt,
the row through \(d=.65\) from [the higher cones](HIGHER_CONE.md).
Each row requires its own two angular guards and its own
state and tangent bounds with the parent rounding margins.
A cut with no certificate leads to further transport or
subdivision. Unresolved cells fail the tile.

## 3. Axis grids

Use the [bridge solver](TEN_BAND.md) on the following
closed boxes, without a preliminary screen.
\[
      (P,g,D)\in I_a/8\times I_i/64\times I_j/8 .
\]

| Grid | \(s=1024m\) | \(a\) | \(i\) | \(j\) | \(t\) |
|---|---|---|---|---|---|
| axis | \([462,484]\) | 1–21 | 1–8 | 0–4 | \([1/64,.03]\) |
| corner | \([472,480]\) | 8–21 | 1–2 | 0–2 | \([1/128,1/64]\) |

Here \(V\ge10z\). Retain \(P\ge2/9\) on axis and impose
\(P\ge1\) when the upper angular bound is strictly below \(475/1024\).
On corner require \(P\ge1\). This grid is used only for
\(X\le11/16\). Both are applied to the physical subset for which
\(P<11/4,\ X^2>16/99\). The bisection for \(m\) uses the displayed
angular brackets, on which \(k\) decreases and \(A\) increases.
The [rational checks](verify_eleventh_flow.py) at the respective
endpoints give the following enclosures.

| Grid | \(K\) | \(B=At\) | \(X_{\max}\) |
|---|---|---|---|
| axis | \([.01284,.02162]\) | \([.00157,.00335]\) | \(3/2\) |
| corner | \([.01453,.01780]\) | \([.00080,.00171]\) | \(11/16\) |

With the lower and upper endpoints denoted by subscripts 0 and 1,
use
\[
    m_0\sqrt{16t_0/99}<g\le m_1X_{\max}\sqrt{t_1},\qquad
    0<D\le(1-2m_0)X_{\max}/(2\sqrt{t_0}).
\]
This gives precisely the required inclusions in the \(g,D\)
ranges. The volume and affine conditions, physical series,
pressure restriction, shear and final tangent test are inherited.
In particular, the log volume deficit is bounded by
\(\log128<5\), within the solver allowance of 10.
An axis tile whose initial cut rules out every input needs no
integration.

## 4. Replay

Use Python 3 with assertions, SymPy and Clang C++20.
The [driver](eleventh_flow.py) checks the source digests of the
three parent solvers and requires unique replacements. The
[binary64 assumptions](VOLUME_CUT.md#4-verification-and-consequences)
are unchanged. The first command checks the mesh, rational bounds,
identities and [saved counts](eleventh_flow_tiles.txt). The other
two rerun all integrations in this note and compare the records.
Choose a fresh output path.

~~~sh
python3 -B verify_eleventh_flow.py
python3 -B eleventh_flow.py --jobs 8 --record fresh_eleventh.txt
cmp fresh_eleventh.txt eleventh_flow_tiles.txt
~~~

The first column of each record is the zero-based index in the
following table. Next are the executable arguments and seven counts.
The audit also checks malformed records and lists the source and
log hashes in [the replay record](eleventh_flow_replay.txt).
The successful runs were made in batches. Every generated source
was compared with the one used in its batch. One tile per solver
was run again from the final driver and matched its saved row.
Counts check subdivision bookkeeping and cannot replace the
interval computations.

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Excluded | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| tilt | 50 | 3,285,312 | 3,227,245 | 166,975,125 | 273,462 | 1,311,452 | 58,067 | 24 |
| turn | 15 | 1,097,641 | 1,074,241 | 61,265,889 | 153,397 | 372,121 | 23,400 | 28 |
| axis | 840 | 462,844 | 370,359 | 12,069,534 | 20,800 | 118,918 | 92,124 | 26 |
| jet | 16 | 6,504,964 | 6,149,341 | 124,750,651 | 0 | 2,897,030 | 355,460 | 41 |
| lower | 16 | 2,974,572 | 2,945,446 | 157,712,790 | 480,800 | 977,464 | 29,126 | 28 |
| corner | 84 | 105,322 | 85,879 | 1,566,319 | 716 | 33,018 | 18,969 | 23 |
| last | 16 | 1,618,182 | 1,542,665 | 84,625,135 | 145,353 | 588,325 | 75,517 | 28 |
| floor | 16 | 374,594 | 315,485 | 4,494,656 | 0 | 128,358 | 58,947 | 29 |
| Total | 1,053 | 16,423,431 | 15,710,661 | 613,460,099 | 1,074,528 | 6,426,686 | 711,610 | 41 |

The unrestricted lower pilot is used only through \(s=476\).
For \(476\le s\le480\) the last grid was run separately with
the extra \(V\le11z\) cut. Only completed integrations enter the
record. The two grids meet on the full required face.
The [previous proof](NINTH_FLOW.md), [extended large-\(X\) proof](AXIS_TAIL.md),
[small-\(X\) extension](ELEVEN_SMALL_X.md) and
[additional incoming cones](HIGHER_CONE.md) have separate replays.

The verifier also calls the saved-grid audits for all seven new
flow records. Together they contain 8,750 tiles and 1,703,832,616
trial steps. These totals include overlapping charts and rejected
integration attempts. They do not count distinct stable shots.
The cone checks and the pre-existing results through \(8z\) are
separate from these totals.

## 5. What follows for connectivity

Write
\[
 K_{11}=k(119/256)=\frac{284658743439}{17592186044416}
                   \simeq0.01618097619 .
\]
The upper strip \(K_{11}\le K<32/729\) now occupies
\(63.138\%\) of the angular interval. For each such \(K\), every
signed \(c\ne0\) has exactly one simple nonconstant limiting shot.
Indeed the fixed-direction derivative never vanishes, so
[properness](TUBE.md#6-from-the-derivative-to-connectivity) gives a
locally constant count on each open half-line. Its value is one
by the count at large \(|c|\). Both signed projected sums vanish.

The new part \([K_{11},K_{10}]\) is a compact angular interval.
As in the [previous strip](NINTH_FLOW.md#6-replay-and-consequences),
a loss of regularity of the marked fibers at orders tending to
infinity there would force either a singular limiting stable
shot or a violation of the homogeneous-end test. This is excluded,
so the marked circle at the old endpoint transports over the
compact interval at all sufficiently high orders. Taking the larger
cutoff gives one circle with two Kerr resonances, hence one open
interval per sign, uniformly for \(K<K_n\) in the upper strip.
At and above \(K_n\) use the [cap cases](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection).

There is no explicit order threshold here. The
[full angular proof](FULL_PROJECTION.md) subsequently eliminates
the remaining projected stationary points. General signed
connectivity at every order remains open.
