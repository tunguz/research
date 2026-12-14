# Small \(X\) and the jet cover through \(13z\)

Use [the regular limiting section](ELEVENTH_FLOW.md) with ordered axes
and unit inward slope. For a nonconstant stable shot write
\[
\begin{gathered}
 1/3<m<1/2,\quad s=1024m,\quad z=3m-1,\quad
 K=k(m)=8m^3(1-m)^2(1-2m),\quad A=2m^3(1-m),\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad B=g^2P,\quad
 t=B/A,\quad V=-\log t,\quad X=\sqrt{2m(1-m)/P},\\
 U=\log B,\quad h=-\tfrac12\log P,\quad c=\log(\widehat g/g)/V ,
\end{gathered}
\]
where \(\widehat g\) is the affine jet at the same \(K,B\).

**Computer-assisted theorem.** The projected derivative
\[
             \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h
\]
is nonzero on the union of these regions.

| \(s\) | \(P\) | Volume condition |
|---|---|---|
| \(\le500\) | \(\ge1\) | All \(t\) |
| \(\ge488\) | \(\ge2/9\) | \(V\le12z\) |
| \(\ge496\) | \(\ge2/9\) | \(V\le13z\) |
| \(\ge492\) | \(\ge2/9\) | \(t\ge1/256\) |
| \(\ge488\) | \(\ge1/2\) | \(t\ge1/256\) |

In particular this covers \(X\le11/16\) through \(s=500\).
Indeed for \(s\ge476\) we have
\(2m(1-m)\ge2(476/1024)(1-476/1024)>(11/16)^2\).
The [preceding theorem](ELEVENTH_FLOW.md) already covers \(s\le476\)
or \(V\le11z\) without conditions on \(P\). The tests do not assume
accessibility by continuation. The calculation is outside Lean.

## 1. Division of the parameter region

In view of the preceding theorem take \(s\ge476\) and \(V\ge11z\).
Use five closed grids, with \(s=512\) only a bounding endpoint.

| Grid | \(s\) | \(P\) | Volume |
|---|---|---|---|
| corner | \([476,488]\) | \(\ge1\) | \(V\ge11z,\ t\ge1/256\) |
| band | \([488,512]\) | \(\ge2/9\) | \(11z\le V\le12z\) |
| extra | \([488,500]\) | \(\ge2/9\), also \(\ge1/2\) if \(s<492\) | \(V\ge12z,\ t\ge1/256\) |
| floor | \([476,500]\) | \(\ge1\) | \(t\le1/256\) |
| end | \([496,512]\) | \(\ge2/9\) | \(12z\le V\le13z\) |

For \(s\ge500\), \(e^{12z}>256\), so \(t\ge1/256\)
requires \(V<12z\). On floor, \(t\le1/256\) implies \(V>11z\)
since \(e^{11/2}<256\). The [universal bound](NINTH_FLOW.md)
gives
\[
 t>24K^2 \quad\Longleftrightarrow\quad 96APD^2<1 .
\]
In particular floor satisfies \(t>24k(500/1024)^2>.000781\).
These comparisons give the coverage asserted in the table of
the theorem, including the shared faces.

On this angular interval \(A\) increases and \(k\) decreases.
Indeed \(m(1-m)(1-2m)k'(m)/k(m)=(3m-1)(4m-3)\).
The following closed bounds apply. The final two columns
are strict upper bounds.

| Grid | \(K\) | \(t\) | \(B\) | \(g\) | \(D\) |
|---|---|---|---|---|---|
| corner | \([.0111,.01619]\) | \([1/256,.0131]\) | \([.00027,.00151]\) | \(3/64\) | \(4/8\) |
| band | \([0,.01113]\) | \([.00247,.0089]\) | \([.00027,.00151]\) | \(5/64\) | \(6/8\) |
| extra | \([.0057,.01113]\) | \([1/256,.0058]\) | \([.00044,.00069]\) | \(4/64\) | \(5/8\) |
| floor | \([.0057,.01619]\) | \([.00078,1/256]\) | \([.00008,.00049]\) | \(2/64\) | \(3/8\) |
| end | \([0,.00756]\) | \([.0015,.00436]\) | \([.00017,.00055]\) | \(4/64\) | \(5/8\) |

For corner and floor use \(g^2\le B\). On corner
\(D^2=K^2/(4PB)\le k(476/1024)^2/(4A(476/1024)/256)\).
On floor use \(96APD^2<1\). For band, extra and end, \(X\le3/2\)
so that
\[
  g=mX\sqrt t\le\tfrac34\sqrt t,\qquad
  D=2m(1-m)(1-2m)X/\sqrt t\le\tfrac34(1-2m)/\sqrt t .
\]
The [driver](thirteen_small_x.py) checks the rational margins and
the exponential comparisons, including the panels used for \(B\)
below.

## 2. Jet cover and interval test

By [the jet bound](TRIJET.md), \(P<11/4\).
Use \(I_j=[j,j+1]\) and closed boxes
\[
       (P,g,D)\in I_a/8\times I_i/64\times I_j/8 .
\]
Start \(a\) at 8 on corner and floor, 1 otherwise, and include
through \(a=21\). Start \(i,j\) at zero and end just below the
numerators of the respective bounds on \(g,D\).

Screen each box against the unit panels \(s\in I_n\) in the grid
range. Write \(l=n/1024,\ r=(n+1)/1024,\ z(x)=3x-1\).
Use the [preceding exponential bounds](TEN_BAND.md)
\[
 E_-(x)=\sum_{i=0}^{31}x^i/i!,\qquad
 E_+(x)=E_-(x)+x^{32}/(32!(1-x/33)).
\]
The tail estimate is valid throughout \(0\le x\le6\), since
the ratio after the degree 32 term is at most \(6/33\).
Take \(k(r)\le K\le k(l)\) and these bounds on \(B\).

| Grid | Lower | Upper |
|---|---|---|
| corner | \(A(l)/256\) | \(A(r)/E_-(11z(l))\) |
| band | \(A(l)/E_+(12z(r))\) | \(A(r)/E_-(11z(l))\) |
| extra | \(A(l)/256\) | \(A(r)/E_-(12z(l))\) |
| floor | \(24A(l)k(r)^2\) | \(A(r)/256\) |
| end | \(A(l)/E_+(13z(r)/2)^2\) | \(A(r)/E_-(12z(l))\) |

Intersect \(P\) with the required range, using \(P\ge1/2\)
on extra when \(n<492\). The panel \(n=492\) includes the
face \(s=492\) with \(P\ge2/9\). Keep a box if at least one
panel has nonempty intervals with all three overlaps
\[
              B=g^2P,\qquad K=2gPD,\qquad K^2=4PBD^2 .
\]
On floor require also \(96A(l)\inf P\,(\inf D)^2<1\).
This is a necessary-condition screen. The interval solver
runs on each full retained box with the full angular bracket
for that grid.

Use the [preceding axis calculation](ELEVEN_SMALL_X.md) with
the displayed bounds on \(K,B,t,V,P\). After bisection for the
angle, extra imposes the stricter \(P\ge1/2\) only when the upper
endpoint lies strictly below \(492/1024\). Floor retains the
test \(96APD^2\le1\). The threshold before evaluating the
logarithm is \(\inf t>.001\), or \(\inf t>.0005\) on floor and end.
As before, \(\inf P>.003,\ \inf g>0\) are required too.
Failure of these threshold checks leads to subdivision.

As \(t>.00078>81/2^{32}>2^{-48}\), the
[direction cuts](VOLUME_CUT.md) and [deep exclusion](DEEP_FLOW.md)
allow restriction to \(-5/16\le c\le1/4\).
Use the [two affine comparisons](TEN_BAND.md#1-reductions)
with exponents \(1/4,5/16\) and the necessary initial inequality
\((6g-4)gP+P^2+2gD\ge0\).
The initial allowance of 10 for the logarithmic volume deficit
suffices since \(V<8\). Retain the shear of \(P\), the conditional
[pressure bound](WIDER_X.md), transport of the tangent and the
positive-end tests.

## 3. Starting series and incoming test

Use the [regular series](DEEP_FLOW.md#3-starting-the-flow-in-the-second-chart)
with \((N,x_*)=(20,3/8)\) on \(a\le9\) and \((24,1/4)\) on \(a\ge10\).
The general recurrence and all four tail inequalities use the chosen
\(N,x_*\) directly. Both step sizes are dyadic. Here the signed
series sums have at most 28 entries or 24 convolution pairs.
Counting two coefficient updates per quadratic pair with the product
and final scaling still gives fewer than 200 rounded operations along
a signed path, within the inherited \(2^{-44}\) allowance.
The positive tail sums have at most 28 entries each and fewer than
4096 operations along a product path before widening by \(1+2^{-38}\)
with the same underflow guard.

Before the positive-end tests, apply the
[incoming test](EIGHTH_FLOW.md#4-earlier-transversality-test).
For the physical volume at this cut use
\[
   u=3\log(G/m)+\log(L/L_0),\qquad L_0=2-2m,\qquad
   \delta u=3\delta G/G+\delta L/L .
\]
Intersect the derivative with the alternative expression from
the differentiated constraint when \(2G-J>.005\). This uses no
division by \(J\) or \(J_0\), which is important as \(m\to1/2\).
In canonical coordinates set \(M=-u/z\). As in the preceding test
the state restrictions apply only to values. The variation still
encloses the full fixed-direction derivative.

For \(R_{\rm can}\le0\), try the three rows of the
[radial energy test](ENERGY_CONE.md) in order of increasing
\(d_+\). Require the full interval \(d=\sqrt z\) to lie inside
the row with inward margin \(10^{-8}\), and use upper bounds
\(.269999,.199999,.139999\), respectively, on \(M\).
If no row applies, use the inherited
[higher cone](HIGHER_CONE.md) through \(d=.65\) or the
[quadratic cone](QUADRATIC_MODE.md#3-a-larger-cone-for-an-earlier-test)
under their own hypotheses. Here \(d>.62\), so the lower rows in
the parent solver are inactive. The \(10^{-8}\) outward changes
of the barrier constants, \(10^{-8}\) inward changes of the tangent
thresholds and \(10^{-7}\) decrease of the radial intercept
dominate rounding exactly as in the preceding test. The energy
rows have \(M\le.27,\ 0<1+R_{\rm can}\le1\). A violated barrier
excludes the state, and a successful tangent test proves
transversality. If neither works, continue with the original solver.

## 4. Replay

Use Python 3 with assertions and Clang C++20 under the
[inherited binary64 assumptions](EIGHTH_FLOW.md#5-replay-and-consequences).
The [driver](thirteen_small_x.py) verifies both parent solver digests
before generating the ten C++ sources. The first command checks
the margins, mesh and [record](thirteen_small_x_tiles.txt) only.
The second reruns all integrations. Use a fresh output path.

~~~sh
python3 -B thirteen_small_x.py --audit thirteen_small_x_tiles.txt
python3 -B thirteen_small_x.py --jobs 5 --record fresh_thirteen_small_x.txt
cmp fresh_thirteen_small_x.txt thirteen_small_x_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Tangent successes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| corner | 51 | 140,253 | 113,338 | 1,757,242 | 1,679 | 42,617 | 25,856 | 22 |
| band | 96 | 1,571,890 | 1,311,766 | 30,916,818 | 56,402 | 472,213 | 257,378 | 27 |
| extra | 68 | 596,080 | 483,289 | 12,583,504 | 22,609 | 163,739 | 111,726 | 25 |
| floor | 49 | 551,351 | 469,243 | 9,725,037 | 16,734 | 179,682 | 79,284 | 29 |
| end | 81 | 1,920,213 | 1,623,935 | 36,097,601 | 56,892 | 609,236 | 294,019 | 29 |
| Total | 345 | 4,779,787 | 4,001,571 | 91,080,202 | 154,316 | 1,467,487 | 768,263 | 29 |

Every tile passed. Each terminal box passed the tangent test or
violated a necessary condition for stability. Depth is the maximum
subdivision depth. Several exploratory runs exceeded the subdivision
limits with other series parameters. The record includes only full
successful integrations at the parameters of §3, with no unresolved
boxes carried over. The runs were made in batches. All ten generated
sources matched the ones used for these runs byte for byte. One tile
per source was rerun from the final generator and matched its record.

The result restricts the location of a stationary shot. It does not
give general connectivity on its own.

## 5. Separate extension through \(14z\)

**Additional computer-assisted theorem.** Independently of the
small-\(P\) calculation, the projected derivative above is nonzero
when
\[
    s\ge500,\qquad P\ge2/9,\qquad
    \big(V\le14z\ \text{or}\ t\ge1/680\big).
\]
This extension uses §§1–4 only for \(V\le13z\) and as the source
of the solver. None of those grids uses §5.

For combining with other covers, \(V\le14z\) implies
\(t>e^{-7}>1/1100\), using \(E_+(7/2)^2<1100\).
The converse fails. The supplementary grid does not claim
transversality at every \(t\ge1/1100\).

It suffices to cover the displayed domain with \(V\ge13z\).
The disjunction matters near \(s=500\), where \(e^{-14z}>1/680\).
Use the same monotonicity and exponential estimates as in §1 to get
\[
 \begin{gathered}
 0<K<.00572,\qquad .00091<t<.00238,\qquad .00010<B<.00030,\\
 g<3/64,\qquad D<5/8 .
 \end{gathered}
\]
Indeed \(t\ge\min(1/680,e^{-7})\) and
\(t\le e^{-13z(500/1024)}\). Use \(g\le(3/4)\sqrt t\) and
\(D\le(3/4)(1-2m)/\sqrt t\) as before. In particular \(t>.00078\),
so the same direction and log-volume bounds apply.

For \(500\le n<512\), take \(s\in I_n\) with \(l,r\) as in §2.
Use \(k(r)\le K\le k(l)\) and
\[
 A(l)\min\big(1/680,\ E_+(14z(r)/2)^{-2}\big)
     \le B \le A(r)E_-(13z(l)/2)^{-2}.
\]
Apply the same three overlap tests on
\(I_a/8\times I_i/64\times I_j/8\) with
\(1\le a\le21,\ 0\le i<3,\ 0\le j<5\) and \(P\ge2/9\).
This leaves 68 closed boxes. Apply the end solver of §§2–3
with these bounds, retaining \(V\ge13z\). The disjunction
excludes a box only if both \(\inf(V-14z)>0\) and
\(\sup(680t)<1\). Use the following axis series.

| \(a\) | \(N\) | \(x_*\) |
|---|---:|---:|
| 1–9 | 20 | \(3/8\) |
| 10–14 | 24 | \(5/16\) |
| 15–21 | 24 | \(1/4\) |

The middle row again uses a dyadic cut with degree at most 24,
so the estimates in §3 apply unchanged.

The [supplemental driver](fourteen_small_x.py) verifies the digests
of the two parent sources before generating three variants. The
first command audits bounds and the [counts](fourteen_small_x_tiles.txt).
The other two rerun the interval integrations and compare the log.

~~~sh
python3 -B fourteen_small_x.py --audit fourteen_small_x_tiles.txt
python3 -B fourteen_small_x.py --jobs 5 --record fresh_fourteen_small_x.txt
cmp fresh_fourteen_small_x.txt fourteen_small_x_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Tangent successes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 14z | 68 | 2,187,292 | 1,819,440 | 38,625,904 | 59,916 | 676,154 | 357,610 | 30 |

Every tile passed. All three generated sources matched those used
for the run. A new compilation and integration of one tile per source
reproduced its recorded counts. This calculation is outside Lean.

## 6. Extension to \(t\ge1/768\)

**Additional computer-assisted theorem.** The projected derivative
is nonzero for
\[
                s\ge500,\qquad P\ge2/9,\qquad t\ge1/768 .
\]
By §5 it suffices to consider \(V\ge14z\) and
\(1/768\le t\le1/680\). Since
\(E_-(7z(504/1024))^2>768\), the condition \(s\ge504\)
would force \(t\le e^{-14z}<1/768\).
Thus we need only the closed strip \(500\le s\le504\).

Use the panels of §2 with \(500\le n<504\),
\(k(r)\le K\le k(l)\) and \(A(l)/768\le B\le A(r)/680\).
For the full strip the bounds become
\[
 .0037<K<.00572,\qquad .00015<B<.00018,\qquad
 g<2/64,\qquad D<4/8.
\]
The last two follow from the \(X\le3/2\) estimates of §1.
We again have \(t>.00078\). Use the same three overlap tests
on \(I_a/8\times I_i/64\times I_j/8\) with \(P\ge2/9\)
and \(1\le a\le21,\ 0\le i<2,\ 0\le j<4\).
Retain 42 boxes and apply the solver of §5 with these
angular and jet bounds. The new volume tests require
\(680t\le1,\ 768t\ge1,\ V\ge14z\), using interval products
with exact integer coefficients. The axis series parameters
and cone tests are unchanged.

The [driver](jet_768.py) checks all three parent solver digests.
The first command checks bounds and the [record](jet_768_tiles.txt).
The remaining commands repeat the integrations and compare the record.

~~~sh
python3 -B jet_768.py --audit jet_768_tiles.txt
python3 -B jet_768.py --jobs 5 --record fresh_jet_768.txt
cmp fresh_jet_768.txt jet_768_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Tangent successes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(1/768\) | 42 | 413,694 | 311,357 | 7,972,032 | 14,813 | 92,120 | 99,935 | 30 |

All 42 tiles passed. The three generated sources matched those
used in the runs byte for byte. A fresh replay of all 42 tiles
reproduced the entire record exactly. This verification is outside Lean.
