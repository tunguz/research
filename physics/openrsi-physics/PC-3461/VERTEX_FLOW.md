# A transversality test for two zero-volume limits at positive \(K\)

Use the ordered, regular, nonconstant stable half-lines, with unit
inward slope, in [the ratio proof](RATIO_FLOW.md). At the axis let
\(g=G(0), P=P_i, D=K/(2gP)\). As there, \(c\) is the signed direction
and \(U=\log(g^2P)\).

**Computer-assisted theorem.** At any \(0<K<32/729\),
\[
 \boxed{\quad \min(g+P,g+D)\le2^{-24}
 \quad\Longrightarrow\quad
 \Phi_U+(h'_{\rm aff}+c)\Phi_h\ne0 .\quad}
\]
Each neighborhood includes every ratio of the two small jets.
There is no positive lower cutoff on their sum. We do not assert
this estimate for the third vertex, where \(P+D\) is small and
\(g\to1\). The proof uses interval integration and is outside Lean.

The main issue is the time spent close to \(A_+\), which can be
arbitrarily long. We use two finite integrations separated by an
invariant cone argument. Unlike the [zero angular calculation](TAIL_FACES.md#vertex),
this test allows \(J>0\) and its variation. The cone also allows
\(\Delta\log L\) to grow as \(L\downarrow0\).

## 1. Initial conditions and bounded variation

Write \(r\) for the sum of the two small jets, \(\lambda=g/r\)
and \(M\) for the remaining jet. The
[scalar isolations](JET_SEPARATION.md)
apply since each small jet is at most \(2^{-20}\). Use the following
closed ranges, with \(0\le r\le2^{-24},\ 0\le\lambda\le1\).

| \(M\) | Small jets in order | \(512M\) | Axis cut \(\xi_*\) |
|---|---|---|---|
| \(D\) | \(g,P\) | \([789,793]\) | \(1/2\) |
| \(P\) | \(g,D\) | \([1299,1303]\) | \(5/16\) |

At positive jets normalize the fixed-\(K,c\) variation to
\(\Delta M=-M\). This rescales the projected direction by a
positive factor. For \(M=D\), \(D>2P\) and the
[adjoint jet bounds](AXIS_ADJOINT.md#5-quantitative-signs-of-the-dominant-jet-variations)
give \(|\Delta\lambda|\le3/4,\ |\Delta\log r|\le2\).

For \(M=P\) we are in the second row of the
[separation theorem](JET_SEPARATION.md). Indeed \(g<1/2\),
\(A=2m^3(1-m)>4/81\), \(g^2P/A<1/768\) and
\(S=4A^2/(PD^2)>8\). Its equation (6) gives
\[
 0\le\Delta\lambda\le5,\qquad
 |\Delta\log r|\le B(r):=\tfrac12(1+\tfrac52\log(8/(3r^2))).
\]
Here the logarithmic term inside the maximum exceeds \(65/3\).
On \(\lambda\le1/4\) also use \(\Delta\lambda\le22\lambda\)
from the same estimate for \(\Gamma\).
For \(\alpha=1/4,1\), \(r^\alpha B(r)\) increases on the
indicated range. Its logarithmic-coordinate derivative has the
sign of \(\alpha B(r)-5/2>0\). At \(r_*=2^{-24}\),
\(B(r_*)\le(1+2.5(2+1.5\cdot24))/2=48\) by
\(\log 2<3/4\). Thus on the **whole** grid, with \(C=2,48\)
respectively, use
\[
 |\Delta r|\le C r_*,\qquad
 r^{1/4}|\Delta\log r|\le C r_*^{1/4}.
\]
The unweighted logarithmic bound need not stay finite at zero.

At \(\xi_*\) use the [scaled adjoint](AXIS_ADJOINT.md) with
scale \(r\), \(N=26\), and the ordinary scalar series. In
particular \(gP/r=\lambda P,\ gD/r=\lambda D,\ PD/r=(1-\lambda)M\)
and \(gPD/r^2=\lambda(1-\lambda)M\). Compute \(L/r\) directly
as the scaled adjoint divided by \(G^2\). The initial bounds for
\((L/r)^{1/4}\) and \(r^{1/4}|\Delta\log L|\) use a positive lower
bound for \(L/r\) and the triangle inequality applied to
\(\log L=\log r+\log(L/r)\). Every division is enclosed or the
trial is subdivided. The closures at zero serve only to bound
the positive data.

## 2. Entry in six physical variables

Use the [physical time](MIDDLE_FLOW.md#2-what-is-propagated)
and write \(a=(\log G)'\), \(p=(\log(G^3L))'\), \(H=p-3a\).
Along the physical constraint
\[
 6G=4-L-J+4Rp-2Z,\qquad Z=(p^2+pH+H^2)/3=p^2-3pa+3a^2,
\]
the following quadratic system transports both state and variation.
\[
 \begin{aligned}
 R'&=(3G-1)/2-R^2,& G'&=Ga,& a'&=G-1+L/2-Ra,\\
 L'&=L(p-3a),& p'&=Rp-p^2+3pa-3a^2,& J'&=J(3a-2p).
 \end{aligned}
\]
The equations for \(R,G,a\) depend on the other three variables
only through \(L\). This avoids recovering \(G\) from a difference
of pressure terms at every step. We exclude violations of
\(R\ge-1,\ 0<G<1,\ L,J>0,\ p\ge0,\ 8G^3L\le1\)
and the [scalar barrier](JET_SEPARATION.md#1-a-scalar-barrier-with-no-inverse-volume)
\(R+a/2>-\sqrt{G/2}\).

For each accepted step, let \(b\ge0\) bound \(\int H\,dT\)
above and let \(d\) bound \(|\int\Delta H\,dT|\). Integrate the
degree-12 Taylor coefficients of \(p-3a\) term by term with
factor \(h/(j+1)\) on a step of length \(h\). Use the upper
endpoint clipped from below at zero for the constant term and
absolute values for the other terms. Add the absolute tails of
\(p\) and three times those of \(a\), times \(h\). For the
variation use absolute values throughout. Update the two upper
bounds by
\[
 (L/r)^{1/4}\ \text{multiplied by}\ (1-b/64)^{-16},\qquad
 r^{1/4}|\Delta\log L|\ \text{increased by}\ r_*^{1/4}d.
\]
Require \(b<64\). The first factor bounds \(e^{b/4}\).
Four times the product bounds
\((256L)^{1/4}|\Delta\log L|\), even on panels reaching \(r=0\).

## 3. Passage and the cone

In this section put \(\nu=(\sqrt5-1)/2,\ q=3/(2(2+\nu))\).
Use the physical coordinates
\[
 \begin{pmatrix}R\\p\\L\\H\end{pmatrix}=
 \begin{pmatrix}1\\1\\0\\1\end{pmatrix}+
 \begin{pmatrix}
 q&\nu&0&1/4\\
 3/2&2\nu-1&1&7/8\\
 0&0&0&1\\
 -q/(1+\nu)&1&1&-5/8
 \end{pmatrix}
 \begin{pmatrix}u\\v\\w\\L\end{pmatrix}.
\]
Keep \(J\) as the fifth variable. Test the block
\[
 |u|\le1/16,\quad |v|,|w|\le1/512,\quad 0<L\le1/256,
 \quad 0<J\le1/2048,
\]
and, up to a common sign, the following cone for \(Y=\Delta u>0\).
\[
 |\Delta v|,|\Delta w|\le Y/16,\qquad |\Delta J|\le Y/512,\qquad
 (256L)^{1/4}|\Delta\log L|\le2Y.                         \tag{1}
\]
In particular \(|\Delta L|\le Y/128\) everywhere inside the block.

In the \(u,v,w\) equations subtract their diagonal linear parts
with rates \(\nu,-1-\nu,-1\). The [symbolic check](verify_vertex_flow.py)
expands each remaining polynomial in \(u,v,w,L,J\), including the
linear \(J\) terms. Sum absolute monomials at the radii above, and
likewise for the partial derivatives times the cone radii at \(Y=1\).
This gives the following strict upper bounds.

| Quantity | Absolute value | Absolute variation divided by \(Y\) |
|---|---:|---:|
| \(H-1\) | .03 | .49 |
| \(p-1\) | .10 | 1.59 |
| \(G-1-u\) | .004 | — |
| \(u\) remainder | .0008 | .021 |
| \(v\) remainder | .0012 | .035 |
| \(w\) remainder | .0004 | .005 |

The \(v,w\) faces point inward. The upper \(u\) face violates
\(G<1\). Also \(J'=-(p+H)J<0\) and \(L'=LH>.97 L\).
Thus on a stable shot there is finite exit through \(u=-1/16\)
or \(L=1/256\).
While (1) holds, \(Y'>.59Y\). On either transverse \(v,w\)
boundary the outward rate divided by \(Y\) is at most
\(-1/16+.035\). At the \(J\) boundary it is at most
\(-1.87/512+2.08/2048<0\).
At the weighted logarithmic boundary the rate divided by \(Y\)
is at most \(1.03\cdot2/4+.49<2\cdot.59\).
The cone is invariant right up to the exit. Variations refer to
the reference trajectory's time, without differentiating the
exit time.

## 4. The exits and verification

At \(u=-1/16\) the full face is excluded by finite physical
propagation. At \(L=1/256\) use 16 equal closed \(u\)-intervals
and propagate (1) with \(Y=1,\ |\Delta L|\le1/128\). The
[exit driver](vertex_exit.cpp) uses the five physical variables
\(R,p,L,H,J\) with the [earlier pressure and positive-end tests](RATIO_FLOW.md#3-the-fixed-direction-variation-and-the-flow).
Here \(K=G^3L^2J\le2^{-29}<k(511/1024)\), so
\(511/1024\le m\le1/2\) suffices. Use the lower bound zero
on the initial volume ratio. The two linear parameter columns
are \(u,v\), with the \(u\) column also representing the central
tangent. Remaining widths and uncertainties in the tangent use
the eigenbasis frame with a fifth column for \(J\). Interval
inversion charges the coordinate errors to this frame.
The mass is bounded independently in the pressure test, since
the last linear parameter is now \(v\). Every accepted leaf is
excluded or transverse. In particular no stable tangent can obey
(1) at entry.

For the [entry driver](vertex_entry.cpp) use the eight equal
subintervals of width \(1/1024\) in each \(M\) range and 16 equal
subintervals in \(\lambda\), always with the entire radial
interval. Each trial must either exclude a stable trajectory or
reach the block with (1). The degree-two Taylor models in
\(M,\lambda,r\) use all three velocity bounds in the linear and
quadratic coefficients. The inherited
[arithmetic](THIRTEEN_SMALL_X.md#3-starting-series-and-incoming-test)
uses six frame columns at entry and five at exit. Each quadratic
ODE product has its own accumulator. There are at most 12 product
pairs per step coefficient, 27 per axis convolution and 30 entries
per axis sum. Even with the product updates and rescaling a signed
coefficient path takes fewer than 256 roundings, covered by
\(2^{-44}\). The nonnegative sums, including the adjoint tail
products, use fewer than 4096 roundings before the \(2^{-38}\)
widening, with the same underflow guard. All splits check exact
dyadic displacements. Failed trials are subdivided and an
exhausted budget fails the tile.

| Grid | Tiles | Nodes | Trial steps | Cone passes | Exclusions | Depth |
|---|---:|---:|---:|---:|---:|---:|
| \(D\) entry | 128 | 85,014 | 8,997,539 | 26,529 | 16,042 | 13 |
| \(P\) entry | 128 | 131,614 | 12,382,879 | 32,688 | 33,183 | 14 |
| Negative \(u\) exit | 1 | 11 | 387 | 0 | 6 | 3 |
| Upper \(L\) exit | 16 | 2,626 | 193,682 | 768 | 553 | 13 |

Use Python 3 with assertions and SymPy, and Clang C++20 with
the [usual arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first two commands reproduce the scalar localization and
jet bounds. The third checks the algebra and the saved counts.
The last two reproduce the integrations and compare all rows.

~~~sh
python3 -B verify_jet_separation.py
python3 -B verify_jet_vertices.py
python3 -B verify_vertex_flow.py
python3 -B vertex_flow.py --jobs 7 --record fresh_vertex.txt
cmp fresh_vertex.txt vertex_flow_tiles.txt
~~~

The [record](vertex_flow_tiles.txt) gives the solver index
(0 entry, 1 exit), its arguments, and counts of nodes, cone
passes, exclusions, trial steps and maximum depth. An audit
of these counts alone does not verify the flow inequalities.
