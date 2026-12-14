# Negative directions with a small initial value of \(G\)

Consider the regular nonconstant stable half-lines with ordered axes
and unit inward slope in [the combined volume proof](DOUBLE_WEDGE.md).
Write
\[
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad A=2m^3(1-m),
 \quad t=g^2P/A,\quad S=t/t_D,\quad V=-\log t .
\]

**Computer-assisted theorem.** No stationary point of the signed
projection with \(c<0\) has \(g\le1/128\). The conclusion includes
components that might be inaccessible from Kerr. This calculation
uses interval arithmetic outside Lean.

## 1. A bounded variation at both faces

By [the two-sign separation](DOUBLE_WEDGE.md#2-separating-the-two-signs),
a candidate has \(t<2^{-20}\), \(P<3/64\), \(S>2\),
\(m>639/1280>511/1024\) and \(K<2^{-13}\).
In particular \(g^2P<2^{-23}\), \(PD^2<1/32\).
The [scalar calculation](D_END_LOCAL.md) gives \(1<D<13/8\).
Also \(g+P>2^{-24}\) by [the vertex test](VERTEX_FLOW.md).

Write \(h_*=\widehat g\) for the affine jet at the same \(K,U\),
where \(U=\log(g^2P)\). We use the
[variation formulas](JET_SEPARATION.md#3-quantitative-normalization-of-the-tangent)
\[
 T=\frac{1}{1+D/(2g(1-h_*))},\quad
 \chi=\frac{2-T}{3+h_*(1-T)/(1-h_*)},\quad
 \sigma=\chi+c,\qquad
 3V(c+1/3)=\log(TA/g^3).
\]
Indeed \(h_*^3=Tg^2P<2^{-23}\) implies \(h_*<1/128\), so
\[
 g^3/T<\frac1{128^2}\left(\frac1{128}+\frac{13}{8}\frac{64}{127}\right)
      <2(511/1024)^3(1-511/1024)<A .
\]
Thus \(-1/3<c<0\). As \(1/3\le\chi\le2/3\), the variation at fixed
\(K,c\) with unit derivative of \(U\) can be multiplied by
\(1/(1-\sigma)>0\) to give
\[
 w=\sigma/(1-\sigma)\in[0,2],\qquad
 \Delta D=-D,\qquad \Delta g=wg,\qquad \Delta P=(1-w)P.
\]
These bounds do not require computing a logarithm of a quantity
whose interval contains zero.

Use the independent coordinates
\[
                 D,\qquad r=P+g/8,\qquad \eta=g/8 .
\]
The positive linear combination \(r\) helps keep the growing
pressure terms correlated. Its coefficient \(1/8\) is a choice of
coordinates and involves no approximation. The solver uses
\(\Delta\eta\in[0,2]\eta\) and \(\Delta r\in[-1,2]r\), since
\(\Delta r/r\) is a convex combination of \(w\) and \(1-w\).
Under the optional shear
\(y=D-\alpha(r-r_*)-\beta(\eta-\eta_*)\), the first tangent entry
becomes \(-D-\alpha\Delta r-\beta\Delta\eta\). The solver checks
coverage of all eight corners at every shear as in
[the regularized calculation](NEGATIVE_JETS.md#3-direction-and-coordinate-change).

## 2. A finite cover

For \(d=2^{-i}\) take \(D\in[n,n+1]/8\), \(8\le n\le12\),
and \(r\in[d,2d]\). All boxes are closed. The table gives
the ranges for each calculation, including the upper bounds
imposed on \(P,g\) by the solver.

| Grid | \(i\) | \(\eta\) | \(P\le\) | \(g\le\) |
|---|---|---|---|---|
| 0 | 10–27 | \([0,\min(2d,2^{-13})]\) | \(2^{-10}\) | \(2^{-10}\) |
| 1 | 5–13 | \([0,\min(2d,2^{-10})]\) | \(3/64\) | \(2^{-7}\) |

Since \(r\ge(g+P)/8>2^{-27}\), grid 0 covers all candidates with
\(g,P\le2^{-10}\). If either jet exceeds \(2^{-10}\), then
\(2^{-13}<r<3/64+2^{-10}<2^{-4}\), so grid 1 applies.
The grids overlap. On grid 1 at \(n=12\) and \(i=12,13\)
divide the listed \(\eta\) interval into eight equal closed panels
indexed by \(0\le j<8\). Elsewhere \(j=0\) uses the entire interval.
Tests concern the positive jets within the boxes. The boundary at
zero is used solely in enclosures.

The cuts use the above bounds and \(D>0\), the
[axis volume derivative](AXIS_ZERO_G.md#1-jet-cover)
\((6g-4)gP+P^2+2gD\ge0\), and
\(PD^2\le8m^6(1-m)^2\). Use two 16-step bisections for the mass
on \([511/1024,1/2]\) with \(K=2gPD\).
The upper mass endpoint bounds the right hand side of the last
inequality, since it is increasing on the mass interval.

## 3. Regular transport to the positive end

Start the [adjoint and scalar series](AXIS_ADJOINT.md)
at scale one with \(N=30\) and evaluate them at \(x=9/16\).
Set \(b=G^2L\), \(C=\sqrt{Q/2}\). The state there is
\[
  R=Q_x/(4C),\quad G,\quad a=CG_x/G,\quad L=b/G^2,\quad
  W=Cb_x/G^2+N_1,\quad N_1=aL .
\]
Here \(W\) denotes the regularized pressure \(Lp\), since
\(p=C(\log(G^3L))_x=C(\log(Gb))_x\). This choice avoids division
by \(b\) in the axis series. The initial columns use the exact
linear relation \(g=8\eta,\ P=r-\eta\) with interval subtraction
for the constant term of \(P\).

The [six-variable equations](NEGATIVE_JETS.md#1-physical-variables-without-division-by-a-small-axis-jet)
and variational equations transport the state and tangent. They use
only polynomial operations in \((R,G,a,L,W,N_1)\) between cuts.
The [pressure estimate](VOLUME_CUT.md#1-using-the-volume-equation-at-a-cut)
intersects the allowed values of \(W\) twice at the cone test.
No such intersection is differentiated. Recover \(p=W/L\) and
\(H=p-3a\) only if \(L\) is separated from zero at that cut.
The [positive-end tests](MID_CONE.md) apply to the physical
fixed-\(K\) variation, including any change of elapsed flow time.

The axis recurrence has at most 31 products per convolution and
34 terms per sum as in [the volume proof](DOUBLE_WEDGE.md#1-the-range-from-one-to-two).
The change of startup variables uses individual polynomial products
and previously bounded reciprocals and square roots. The inherited
signed and nonnegative roundoff allowances cover fewer than 256
and 4096 operations per path respectively. The physical solver
uses the [regularized arithmetic](NEGATIVE_JETS.md#5-arithmetic-and-replay).
The code checks each dyadic subdivision. Every trial must prove
exclusion or transversality, or be subdivided. Exceeding a depth or
restart budget without a decision fails the tile.

## 4. Verification

Use Python 3 with assertions and Clang C++20 under the
[usual arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The [driver](d_end.py) checks the digests of the parent solvers.
The first command replays the scalar estimates. The second checks
the input ranges and [saved counts](d_end_tiles.txt).
The third reintegrates one tile of each type. The last two commands
reintegrate both full grids and compare every result.

~~~sh
python3 -B d_end_local.py
python3 -B d_end.py --audit d_end_tiles.txt
python3 -B d_end.py --sample d_end_tiles.txt
python3 -B d_end.py --jobs 4 --record fresh_d_end.txt
cmp fresh_d_end.txt d_end_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Cone passes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 90 | 63,368 | 60,604 | 4,087,328 | 14,931 | 14,034 | 2,764 | 31 |
| 1 | 59 | 214,971 | 194,864 | 6,681,258 | 23,213 | 64,195 | 20,107 | 22 |

Each row of the record gives the grid, (n,i,j), and the last
seven columns of the table. The combined 10,768,586 trial steps
include the overlapping regions and failed attempts followed by
subdivision.
