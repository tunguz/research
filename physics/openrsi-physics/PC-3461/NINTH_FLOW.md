# Closing the ten boxes and continuing past \(9z\)

Use the [ordered limiting section](EIGHTH_FLOW.md), with unit inward
slope and all regular nonconstant stable half-lines. Put
\[
\begin{gathered}
 1/3<m<1/2,\quad z=3m-1=d^2,\quad A=2m^3(1-m),\quad
 K=k(m)=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=P_i=G_x(0)+2g(1-g),\quad D=K/(2gP),\\
 X^2=2m(1-m)/P,\quad B=g^2P,\quad U=\log B,\quad h=-\tfrac12\log P,\\
 t=B/A,\qquad V=-\log t,\qquad c=\log(\widehat g/g)/V .
\end{gathered}
\]
Here \(\widehat g\) is the affine jet at the same \(K,B\).

**Computer-assisted theorem.** Every such shot satisfies \(t>24K^2\).
The fixed-direction derivative
\[
 \mathcal D_c\Phi=\Phi_U+(h'_{\rm aff}(U)+c)\Phi_h
\]
is nonzero throughout the union
\[
 \boxed{\qquad V\le10z\qquad\text{or}\qquad m\le231/512
                \qquad\text{or}\qquad t\ge1/34.\qquad}
\]
The proof includes the whole section, whether or not a shot can
be reached from Kerr. It is outside Lean. The parts below are
separated so that the proof through \(9z\) can be checked without
the more expensive extension.

The [following proof](ELEVENTH_FLOW.md) extends these
exclusions to \(11z\) and through \(m=119/256\).

## 1. The ten remaining boxes

The [previous proof](EIGHTH_FLOW.md#1-decomposition) already
gives transversality if \(m\le424/1024\), \(V\le8z\) or \(t\ge1/8\).
At \(8z<V\le9z\) it leaves only ten boxes in
\((P,g,D)\in I_a/8\times I_i/64\times I_j/8\), \(I_k=[k,k+1]\).
These are exactly
\[
 (2,9\ldots12,2),\quad (3,7\ldots10,2),\quad (4,7,1),\quad (5,6,1).
\]
Each belongs to one of the following two closed sets.

| \(P\) | \(g\) | \(D\) |
|---|---|---|
| \([1/4,1/2]\) | \([7/64,13/64]\) | \([1/4,3/8]\) |
| \([1/2,3/4]\) | \([6/64,8/64]\) | \([1/8,1/4]\) |

The same proof gives \(m<473/1024\) and \(t>1/24\). In these sets
\[
       (12/16)^2<(4/9)/(3/4)\le X^2\le2<(23/16)^2.
\]
Rather than bisecting the original boxes further, use the **band**
grid of §4 for \(439/1024\le m\le473/1024\). For smaller \(m\),
\[
             e^{9(3\cdot439/1024-1)}<16,\qquad t>1/16.
\]
Thus **upper** in §4 covers the entire rest. On both grids retain
the union of both rows whenever testing this band. Overlaps and
outer faces are included. All 238 band and 96 upper tiles pass.
This proves the exclusion through \(9z\). It uses no positive
information from the failed subdivisions in the original coordinates.

## 2. Joining the angular intervals

Any remaining stationary shot at \(t\ge1/16\) must have \(P>1/4\).
For \(V\le9z\) this follows already from the ten-box restriction
and its outer faces. For \(V\ge9z\) use the [ninth band](NINTH_BAND.md).
At \(V\ge9z\), the condition \(t\ge1/16\) requires \(m<447/1024\),
since \(e^{9(3\cdot447/1024-1)}>16\). Now \(X^2\le2\).
The **upper** and **join** grids cover this part too. In particular,
using \(P\ge1/4\) in these grids is independent of their own results.

For \(t\le1/16\) the [earlier calculation](SMALL_VOLUME.md)
reaches \(432/1024\). Take \(432\le1024m\le447\).
We use the [previous unconditional bounds](VOLUME_CUT.md)
\[
    P<11/4,\quad D<4,\quad t>2K^2,\quad
    X^2>16/99,\quad |\log X+cV|\le V/6 .
\]
For these \(m\), \(K\ge k(7/16)>2^{-44}\), so the remaining
directions obey \(-5/16<c<1/4\). In particular
\(X\le t^{-23/48}\).

* For \(g\le1/16\) the **jet** grid of §3 excludes all shots.
* For \(g\ge1/16\) and \(t\le1/32\), use **lower**.
  Here \(2k(7/16)^2>1/1024\). Also
  \(D=2m(1-m)(1-2m)X/\sqrt t\) and the coefficient decreases to
  \(63/1024>4/66\) at \(7/16\). Thus \(X<66\sqrt t\) and
  \(X^{47/23}<66\), giving \(X<8\).
* For \(g\ge1/16\) and \(1/32\le t\le1/16\), use **middle**.
  Here \(X\le32^{23/48}<86/16\).

This reaches \(447/1024\) at every volume. The [interior band](TUBE.md)
continues through \(449/1024\). The formerly separate band now lies
in one interval of vanishing projected counts.

## 3. Scalar exclusions and a uniform volume estimate

Use the scalar solver of [the small-volume calculation](SMALL_VOLUME.md)
on \((P,D,g)\). It uses the regular physical equations, the positive
volume and derivative conditions and the upper bound \(B(x)\le A\)
along a stable orbit, as in [the volume floor](VOLUME_FLOOR.md).
Enclose \(A\) by bisection of the decreasing branch of \(k\), with
the inherited safeguard below \(m=1/3\). All four grids have
\(0\le D\le4\). The **jet** and **deepjet** grids take \(0\le P\le11/4\)
and \(g\in I_j/16\).

| Grid | \(1024m\) | \(t\) | \(j\) |
|---|---|---|---|
| jet | \([424,448]\) | \(\le1/16\) | 0 |
| deepjet | \([449,462]\) | \(\le1/64\) | 0–7 |

The second grid will only be needed at \(g\le1/2\). It is independent
of the first one.

For the **ratio** and **fine** grids remove both the angular
restriction and the upper cut on \(t\). Since \(0<g<1\), use
\(0\le g\le1\). Test only the part where
\[
        96APD^2\ge1,\qquad\text{equivalently}\qquad t\le24K^2,
        \qquad \frac{K^2}{t}=4APD^2.
\]
Use \(P\in I_j/8\) for \(1\le j\le21\) and \(P\in I_j/128\)
for \(0\le j\le15\). The latter replaces the entire first coarse
bin, which exceeded its node limit. The initial series uses the
shorter step already at \(P_{\rm center}>5/4\). Both grids exclude
every box by necessary stability conditions, without any bound on
direction. This proves the strict uniform inequality. In particular
the [small-direction argument](UNIFORM_MODE.md) now gives one simple
limiting shot whenever
\[
             0<|c|\le\frac{1}{4\,000\,000\log(1/(24K^2))}.
\]
Indeed \(|c|V\le1/4\,000\,000\) in this range, so there is no
stationary shot. Properness and the count near zero give the claim.

## 4. The volume grids

Use the tilted calculation of [the previous proof](EIGHTH_FLOW.md#3-tilted-grids).
The following ranges are inclusive, and every real bin is closed.
Use
\[
 X\in I_i/16,\qquad m\in I_n/1024,\qquad
 t=S+\tau_n(m-m_*),\quad m_*=(n+1/2)/1024,\quad b=j-100 .
\]

| Grid | \(n\) | \(i\) | \(j\) | \(S\) | Target \(t\) |
|---|---|---|---|---|---|
| band | 439–472 | 12–22 | 102–108 | \(I_b/64\) | \([1/24,1/8]\) |
| upper | 424–439 | 6–22 | 103–108 | \(I_b/64\) | \([1/16,1/8]\) |
| join | 440–446 | 6–22 | 103–108 | \(I_b/64\) | \([1/16,1/8]\) |
| lower | 432–446 | 6–127 | 106–110 | \([2^{-b},2^{1-b}]\) | \([1/1024,1/32]\) |
| middle | 432–446 | 6–85 | 101–104 | \(I_b/64\) | \([1/32,1/16]\) |
| deep | 449–461 | 6–23 | 101–105 | \(I_b/128\) | \([1/64,1/23]\) |

For \(I_b/64\) the slopes are given by this table.

| First \(n\) | 424 | 429 | 435 | 441 | 447 | 455 | 463 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(-\tau_n\) | 3.75 | 3.25 | 2.875 | 2.375 | 2 | 1.625 | 1.25 |

Set \(\tau_n=0\) on lower. On deep take \(t_D=(1-2m)^2(1-m)/(2m^3)\)
and round \(t_D'(m_*)\) to the nearest multiple of \(1/64\).
The positive integers \(-64\tau_n\) are
\(131,127,124,120,117,113,110,107,104,101,98,95,92\).
This roundoff is immaterial to coverage. Even a slope of magnitude
3 moves \(S\) by at most \(3/2048\) on deep, and the other grids
move it by at most \(3.75/2048\). These displacements preserve
coverage of each target interval, with \(0<t<1\) on the full
enclosing grids. The lower cut .04166 on band lies below \(1/24\),
and the upper cut \(3/64\) on deep exceeds \(1/23\).

Use \(V\ge8z\) except on deep where \(V\ge10z\) is required.
On band impose \(V\le9z\) as well. On upper and join only use
the two-row reduction when \(V<9z\) holds throughout a box.
The remaining restrictions are exactly the necessary ones in
§§1–3 and §5. In particular, for \(r=t^{1/4}\) use the
[affine comparisons](EIGHTH_FLOW.md#1-decomposition)
\[
 2(1-gq)(P-gq^3)-Dq^3\ge0,\qquad
 2(r-g)(Pr^3-g)-Dr\le0 \quad\text{if } g<r .
\]
Use \(q=r\) on upper and join and when the entire band box has
\(t\ge1/16\), by the earlier exclusion of \(|c|\ge1/4\) there.
Otherwise \(q=t^{5/16}\) suffices. These grids have \(K>2^{-44}\).
The inherited weaker comparisons at exponent \(1/2\) still apply.

The volume tilt has gradient \((0,1,\tau_n)\) in \((X,S,m)\).
At fixed angular constant,
\[
       \delta S=\delta t=1,\qquad
       \delta X=(X/t)(h'_{\rm aff}+c),\qquad
       \delta U=1/t,\quad \delta h=\delta X/X .
\]
The transported derivative is therefore \(\mathcal D_c\Phi/t\).
Shearing \(X\) subtracts the corresponding coefficient in the
second direction, as in the parent calculation. Subtraction
of \(m_*\) at the center is exact, the product is smaller than
\(1/512\) in magnitude and the addition is smaller than one.
This fits the \(2^{-46}\) center allowance. We retain the
[direction weight bound](COMPACT_FLOW.md#3-keeping-the-derivative-bound-on-narrow-boxes),
the regular series and the [state and tangent tests](EIGHTH_FLOW.md#4-earlier-transversality-test).
On upper, join, middle and deep the initial step is shortened
at small \(X\) and additional [incoming tests](BROADER_CONE.md)
are available.

* Upper uses the row ending at .54, restricted to \(.50<d<.54\)
  and \(M\le.32,\ p\le.80,\ |E|\le.75\).
* Join and middle also use the row on \(.53<d<.58\).
* Deep also uses the row on \(.57<d<.60\).

Each added row requires strict containment of the angular
enclosure and tightened state and tangent bounds. The same
rounding margins as in the parent test are used. A violated
stable barrier excludes the shot. A successful tangent test
proves transversality. A failed enclosure requires further
subdivision or fails the tile.

## 5. Beyond the ninth band

For \(9z\le V\le10z\), §2 has already reached \(449/1024\).
Above that value, use the [tenth band](TEN_BAND.md) for
\(X\le3/2\) and the [large-\(X\) calculation](TEN_X.md) for
\(X\ge3/2\). The latter applies because \(P\le2/9\) there.
This proves the global volume exclusion through \(10z\).

Finally take \(449\le1024m\le462\) and \(V\ge10z\).
Here \(K>2^{-44}\), so \(g=mX\sqrt t\le mt^{1/48}<1/2\)
by the bound in §2. The **deepjet** grid therefore covers
\(t\le1/64\). For larger \(t\),
\[
           1/64\le t\le e^{-10(3\cdot449/1024-1)}<1/23 .
\]
Use the [axis slice](AXIS_SLICE.md) at \(P\le2/9\) and **deep**
at \(P\ge2/9\). In the latter case \(X^2\le9/4\).
This completes the angular extension. Since \(e^{10(3\cdot462/1024-1)}>34\),
any stationary point left after these calculations has \(t<1/34\).

## 6. Replay and consequences

The [driver](ninth_flow.py) checks both parent source digests
and requires unique replacements. The inherited
[binary64 assumptions](VOLUME_CUT.md#4-verification-and-consequences)
apply. Use Python 3 with assertions, SymPy and Clang C++20.
The first command checks identities, rational bounds, the full
mesh and the saved record. It does not integrate the flow.
The second replays the integrations in this note. Use a fresh
output path.

~~~sh
python3 -B verify_ninth_flow.py
python3 -B ninth_flow.py --jobs 8 --record fresh_ninth.txt
cmp fresh_ninth.txt ninth_flow_tiles.txt
~~~

To rerun only the new integrations needed for the ten boxes,
use the two commands below together with the earlier proofs
and the new incoming cone through \(d=.54\).

~~~sh
python3 -B ninth_flow.py --part band --jobs 8
python3 -B ninth_flow.py --part upper --jobs 8
~~~

The dependencies have their own replays. In particular use
[the new cones](BROADER_CONE.md), [tenth band](TEN_BAND.md),
[large-\(X\) proof](TEN_X.md) and [axis slice](AXIS_SLICE.md).
The [record](ninth_flow_tiles.txt) contains the zero-based solver
index in the table below, executable arguments and seven counts.
The last count is maximum depth. The [audit](ninth_flow_replay.txt)
includes the log and generated source digests. Integrations ran
in batches, with source equality checked against the final generator.
At least one nontrivial tile per solver was separately recompiled
and rerun from that generator and matched its saved counts.
Counts alone cannot certify a flow inequality.

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Excluded | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| band | 238 | 409,268 | 370,211 | 18,756,195 | 24,703 | 142,183 | 39,057 | 19 |
| upper | 96 | 1,890,690 | 1,864,620 | 111,136,072 | 207,243 | 712,848 | 26,070 | 32 |
| join | 42 | 633,804 | 609,056 | 36,358,634 | 59,210 | 233,301 | 24,748 | 20 |
| jet | 1 | 1,057,861 | 970,336 | 10,598,953 | 0 | 441,421 | 87,510 | 31 |
| lower | 75 | 1,289,758 | 1,262,944 | 43,660,288 | 0 | 622,640 | 26,814 | 11 |
| middle | 60 | 2,035,396 | 1,975,960 | 83,508,605 | 65,859 | 894,803 | 59,436 | 21 |
| deepjet | 8 | 844,396 | 749,836 | 8,334,988 | 0 | 327,731 | 94,471 | 30 |
| deep | 65 | 3,139,992 | 3,034,528 | 117,588,158 | 24,283 | 1,440,834 | 105,464 | 23 |
| ratio | 21 | 2,101,499 | 2,046,806 | 29,262,723 | 0 | 996,162 | 54,598 | 32 |
| fine | 16 | 1,341,200 | 1,314,318 | 27,968,341 | 0 | 643,804 | 26,804 | 26 |
| Total | 622 | 14,743,864 | 14,198,615 | 487,172,957 | 381,298 | 6,455,727 | 544,972 | 32 |

In particular the new strip reaches
\[
 K_{10}=k(231/512)=\frac{24332603993775}{1125899906842624}
       \simeq0.02161169376 .
\]
It occupies \(50.766\%\) of \(0<K<32/729\).
At each \(K\ge K_{10}\) in this interval, the stable test is
simple at every signed direction. By [properness](TUBE.md#6-from-the-derivative-to-connectivity)
the number of shots is locally constant on each open half-line,
hence one by the known outer counts. Both projected discriminants
vanish. The interval \([K_{10},K_8]\) is compact inside the angular
domain. By the same matching argument as in
[the previous extension](EIGHTH_FLOW.md#5-replay-and-consequences),
the absence of a stationary limiting shot, together with the
homogeneous-end estimate, permits transport of the marked fibers
over this interval at every sufficiently high order. Joining to
the previous strip gives one completed circle with two resonances,
hence one open interval per sign after deleting them, for
\(K<K_n\) in the combined strip. At and above \(K_n\)
use the [cap cases](HIGH_ORDERS.md#deleting-resonances-and-taking-reflection).

This argument gives no numerical cutoff in order. It concerns
the direction projection on the limiting section and the resulting
high-order topology. It leaves the full finite-order connectivity
question open.
