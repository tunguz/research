# Negative directions away from the two vertices

Use ordered nonconstant regular stable half-lines with unit inward
slope as in [the combined volume argument](DOUBLE_WEDGE.md). Write
\(g=G(0), P=P_i, D=K/(2gP)\). A stationary shot is a zero of
\(\Phi_U+(h'_{\rm aff}+c)\Phi_h\) on the stable section.

**Computer-assisted exclusion.** A stationary shot with \(c<0\)
cannot have \(g<1/8\) and \(\max(g,P)\ge 1/1024\).
This includes the entire omitted panel \(8<(P+D)/g<16\) of the
[earlier calculation](G_VERTEX.md#2-covering-the-region-away-from-the-third-vertex).
No positive lower bound on the smaller of \(g,P\) is used. The proof
applies also to shots outside the component reaching Kerr. It is
outside Lean.

## 1. Enclose the direction without logarithms

The [volume bounds](DOUBLE_WEDGE.md#2-separating-the-two-signs) imply
\[
 m>639/1280,\quad K<2^{-13},\qquad
 A=2m^3(1-m),\quad B=g^2P=At<2^{-23},\quad t<2^{-20},
 \quad P<3/64,\quad PD^2<1/32 .
\]
If \(g\le1/16\), the [scalar estimate](D_END_LOCAL.md)
gives \(1<D<13/8\), hence \(P<1/32\).
For \(1/16\le g<1/8\) the only remaining case has
\(8<(P+D)/g<16\) by the [third-vertex proof](G_VERTEX.md).
Here \(P<2^{-15}\) by the bound on \(B\), and
\(3/8<1/2-2^{-15}<D<2\). Both cases have \(c>-1/3\)
by the same proof. Indeed \(3V(c+1/3)=\log(TA/g^3)\) with
\(T^{-1}=1+D/(2g(1-\widehat g))\) and \(\widehat g^3\le B\),
so \(g^3/T<(1/8)^2(1/8+256/127)<.124<A\).

By the [jet identities](ALL_D.md#1-the-projection-in-jet-coordinates)
\(1/3\le\chi\le2/3\). Thus \(0<\sigma=\chi+c<2/3\).
Multiply the variation at fixed \(K,c\) and unit \(\dot U\)
by \(1/(1-\sigma)>0\), giving
\[
   \boxed{\quad \Delta D=-D,\quad \Delta g=g w,\quad
       \Delta P=P(1-w),\qquad w=\sigma/(1-\sigma)\in[0,2].\quad}
\]
The same direction bound is valid down to the small-jet chart in
[D_END.md](D_END.md). It permits interval boxes that touch \(P=0\)
or \(g=0\). All assertions of transversality are for positive data.

## 2. Closed cover

The first coordinate is \(D\), the one whose normalized derivative
is separated from zero. Write \(I_k=[k,k+1]\). The [driver](g_panel.py)
uses the following closed boxes, with arguments \(n,i,j\).
All index ranges are inclusive.

| Grid | \(D\) | \(g\) | \(P\) | Indices |
|---|---|---|---|---|
| Small | \(I_n/8\) | \(I_i/1024\) | \(I_j/1024\) | \(8\le n\le12,\ 0\le i\le7,\ 0\le j\le31,\ i+j>0\) |
| Middle | \(I_n/8\) | \(I_{i-7}/128\) | \([0,2^{-9}]\) | \(8\le n\le12,\ 8\le i\le14,\ j=0\) |
| Upper | \(I_n/8\) | \(I_{i-7}/128\) | \([0,2^{-15}]\) | \(3\le n\le15,\ 15\le i\le22,\ j=0\) |

The small grid covers every required point with \(g\le1/128\),
including the two edges of the omitted square where \(\max(g,P)=1/1024\).
For \(1/128\le g\le1/16\), \(P=B/g^2<2^{-9}\) gives the middle
grid. The upper grid uses §1.

The solver checks \(D>0,\ B\le2^{-23},\ K\le2^{-13}\),
\(t\le2^{-20},\ PD^2\le2A^2\) by necessary interval comparisons.
The last inequality follows from \(PD^2=4A^2/S,\ S>2\).
Enclose \(m\) by two 16-step bisections on \([511/1024,1/2]\).
A change to \(y=D-\alpha(g-g_*)-\beta(P-P_*)\) uses the original
[interval shear](NEGATIVE_JETS.md#3-direction-and-coordinate-change).
The new first velocity is \(-D-\alpha\Delta g-\beta\Delta P\).
Each change checks the radius needed to contain all the old box and
keeps its original \(D\) constraint. Every split checks the exact
dyadic displacements.

## 3. Transport and verification

Use the order-30 [axis series](MICRO_X.md#3-projected-derivative-calculations)
at \(x=9/16\) with the [adjoint](AXIS_ADJOINT.md) \(b=G^2L\).
Write \(C=\sqrt{Q/2}\), \(d x/d\tau=C\), \(a=C G_x/G\),
\(p=(\log(G^3L))_\tau\), \(R=Q_x/(4C)\).
The six input variables for the [regularized flow](NEGATIVE_JETS.md#1-physical-variables-without-division-by-a-small-axis-jet)
are \(R,G,a,L,W,N\), where
\[
    L=b/G^2,\qquad N=aL,\qquad W=Lp=N+Cb_x/G^2 .
\]
The last identity follows by differentiating \(\log(Gb)\).
It avoids dividing by \(b\). The input series, cut and tail
estimates agree with the last level in MICRO_X. The new products
use the same interval Taylor operations. There are at most 31
pairs in an axis convolution, 34 terms in a series sum, fewer
than 256 signed operations per coefficient path and fewer than
4096 operations in each widened positive sum. The six-dimensional
transport uses the original degree 12 and moving frame.
The [conditional pressure bound](VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut)
at a cut tightens only the state bounds using \(W\). The tangent
encloses the full propagated variation. Apply the
[positive-end cones](MID_CONE.md) where the state permits them.

A trial that does not certify exclusion or transversality requires
subdivision. There is a limit of 500 propagation steps per trial,
100,000 restarts per tile and depth 55. An unresolved leaf fails
the calculation. All tiles passed, including a second integration
of all three grids with matching integer records.

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Small | 1,275 | 164,403 | 159,751 | 7,238,518 | 40,364 | 37,823 | 4,652 | 28 |
| Middle | 35 | 49,025 | 44,547 | 1,707,013 | 8,965 | 11,087 | 4,478 | 25 |
| Upper | 104 | 8,412 | 7,769 | 175,841 | 402 | 3,213 | 643 | 14 |
| Total | 1,414 | 221,840 | 212,067 | 9,121,372 | 49,731 | 52,123 | 9,773 | 28 |

Use Python 3 with assertions and Clang C++20 with the
[existing arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
Each [record](g_panel_tiles.txt) gives PASS, three indices, then
the seven columns from nodes onward. The first command checks counts
and bounds. The second integrates one tile per grid. The last two
repeat the full computation and compare the output.

~~~sh
python3 -B g_panel.py --audit g_panel_tiles.txt
python3 -B g_panel.py --sample g_panel_tiles.txt
python3 -B g_panel.py --jobs 6 --record fresh_panel.txt
cmp fresh_panel.txt g_panel_tiles.txt
~~~
