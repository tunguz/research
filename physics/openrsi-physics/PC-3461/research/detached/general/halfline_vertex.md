# Fixed initial curvature at all three collapsing caps

Use the [limiting half-line criterion](curvature_extremes.md) with unit
inward slope, \(g=G(0),P=P_i,D=K/(2gP)\), and the raw jet direction
\(X=\partial_P+2(1-g)\partial_D\). Let \(\Phi\) be actual minus stable
log-volume velocity on a late cut.

**Computer-assisted theorem.** Every regular stable half-line at
\(0<K<32/729\) satisfies
\[
 \boxed{\min(g+P,g+D,P+D)\le 2^{-24}\quad\Longrightarrow\quad X\Phi>0.}
\]
There is no restriction on the ratio of the two small jets. This
makes the [vertex asymptotics](curvature_zero.md) quantitative on
the stable half-line. It gives no finite-order cutoff. The proof is
outside Lean.

## 1. Two representations of the same orbit

Use physical time \(T\) starting at a fixed positive cut in the
unit inward coordinate \(x\), with \(dx/dT=C=\sqrt{Q/2}\). In
[vertex variables](../../../VERTEX_FLOW.md#2-entry-in-six-physical-variables)
put
\[
 R=Q_x/(4C),\quad a=G'/G,\quad L=P(x)/G,\quad
 p=(\log(G^3L))',\quad H=p-3a,\quad J=K/(G^3L^2).
\]
Primes use \(T\). We propagate the base in the original
\((R,G,a,L,p,J)\) system. Variation at fixed \(T\) from the cut can
differ from variation at fixed time from the axis by a multiple of
the flow. The stable normal vanishes on that multiple.

The difficulty with \(X\) is that \(\delta p\) can be large when
\(L\) is small. Use a second copy for the variation, writing
\(F=Lp,\ B=La\). The equations are polynomial,
\[
\begin{aligned}
 R'&=(3G-1)/2-R^2,& G'&=Ga,& a'&=G-1+L/2-Ra,\\
 L'&=F-3B,& F'&=RF-3aB,&
 B'&=aF-3aB+L(G-1+L/2)-RB .
\end{aligned}
\]
These follow by the product rule and \(p'=Rp-p^2+3pa-3a^2\).
At the cut the [axis adjoint](../../../AXIS_ADJOINT.md)
\(b=G^2L\) gives
\[
         L=b/G^2,\qquad B=La,\qquad F=B+Cb_x/G^2.
\]
In particular the second initialization never divides by \(b\).
The two copies use the same cut and identical subsequent time steps.
There is no need to identify their interval errors.

Let \(r\) be the sum of the two small jets and \(M\) the large jet.
By [jet separation](../../../JET_SEPARATION.md#5-isolation-within-1128-at-all-three-vertices)
and [the third-vertex bound](../../../G_LOCAL.md) the following
three boxes suffice. The first copy uses the scaled adjoint \(b/r\)
and the parameters \(M,\lambda,r\). The second uses the unscaled
adjoint and the raw inputs \(g,P,D\), evaluated by intervals from
the same box. Its derivative weights are \(0,1,2(1-g)\).

| \(M\) | \(\lambda\) | \(1024M\) | Cut \(x\) | Axis degree |
|---|---|---|---|---|
| \(D\) | \(g/r\) | \([1578,1586]\) | \(1/2\) | 26 |
| \(P\) | \(g/r\) | \([2598,2606]\) | \(5/16\) | 26 |
| \(g\) | \(P/r\) | \([1023,1024]\) | \(3/16\) | 28 |

Here \(0\le r\le 2^{-24}\) and \(0\le\lambda\le1\). Only the positive
data are asserted to give actual shots. The original scalar and
adjoint Taylor majorants apply to each initialization. In the raw
copy the three initial products of the adjoint are \(gP,gD,PD\)
without any rescaling. The uniform degree-12 physical integration
uses the same list of bilinear terms in the polynomial recurrence
and in the two absolute tail estimates. Base exclusions are unchanged.

## 2. A bounded tangent through the long passage

Put \(\nu=(\sqrt5-1)/2,\ q=3/(2(2+\nu))\). Use the coordinates
\[
 \begin{pmatrix}R-1\\p-1\\L\\H-1\end{pmatrix}
 =\begin{pmatrix}
 q&\nu&0&1/4\\
 3/2&2\nu-1&1&7/8\\
 0&0&0&1\\
 -q/(1+\nu)&1&1&-5/8
 \end{pmatrix}
 \begin{pmatrix}u\\v\\w\\L\end{pmatrix}.
\]
The [base block and exit proof](../../../VERTEX_FLOW.md#3-passage-and-the-cone)
give the following on a stable shot entering
\[
 |u|\le1/16,\quad |v|,|w|\le1/512,\qquad
 0<L\le1/256,\quad 0<J\le1/2048.
\]
It stays inside until \(L=1/256\), and at that exit
\(-6/128\le u\le-5/128\). This only uses the base exclusions of
[the earlier exit calculation](../../../G_END.md#1-the-shared-incoming-calculation).
In the block use
\[
 |R-1|\le.039,\quad .93\le G\le1,\quad |a|\le.042,\quad
 |H-1|\le.03,\quad |p-1|\le.10 .
\]

For \((x_1,y,z,\ell)=\delta(R,G,a,L)\) set
\(\psi=\delta F-p\ell=L\delta p\). Direct differentiation gives
\[
\begin{aligned}
 x_1'&=1.5y-2Rx_1,&y'&=ay+Gz,&z'&=y+\ell/2-ax_1-Rz,\\
 \ell'&=H\ell+\psi-3Lz,&
 \psi'&=(R-p)\psi+L(px_1+(3p-6a)z).
\end{aligned}
\]
Write
\[
 y=\ell/2+\xi+\eta,\qquad z=\ell/2+\nu\xi-(1+\nu)\eta,\qquad
 j=x_1-\ell/4 .
\]
The entrance test requires the base block, \(\ell\ge1\), and
\[
             |\xi|\le\ell/2,\quad |\eta|\le\ell/16,\quad
             |j|\le11\ell/32,\quad |\psi|\le5\ell/256.       \tag{1}
\]
These inequalities persist. To check them divide by \(\ell>0\),
or equivalently take \(\ell=1\) when testing a boundary. Then
\(\ell'>.93\). For a boundary \(\sigma b=c_b\ell\),
\(b\in\{\xi,\eta,j,\psi\}\) and \(\sigma=\pm1\), the quantity
\(c_b\ell'-\sigma b'\) is separately affine in each of
\((R,G,a,H,p,L,\xi,\eta,j,\psi)\). Its minimum on that face is
attained at a corner. The [rational check](halfline_vertex_check.py)
gives lower bounds \(.079,.099,.106,.0038\) respectively on
the normalized faces. It uses the independent base bounds above
and \(0\le L\le1/256\). Thus even an arbitrarily long passage needs
no subdivision in its duration.

## 3. Orientation on the exit

At \(L=1/256\) apply the variation
\[
                \widetilde\delta=(L/\ell)\delta-H^{-1}d/dT .
\]
It preserves the sign of the normal and has \(\widetilde\delta L=0\).
For the following bounds take \(\delta/\ell\), so that
\(\ell=1\). With \(s=\sqrt5\), matrix inversion gives
\[
\begin{aligned}
 \delta u&=(s/15+1/3)j+(1/2+3s/10)(z-1/2),\\
 \delta v&=(1/2+3s/10)j-3(1/4+s/20)(z-1/2),\\
 \delta w&=-j-1.5(z-1/2)-7/8+\psi/L .
\end{aligned}
\]
Use \(|z-1/2|\le\nu/2+(1+\nu)/16,\ |y|\le17/16\).
By the [block remainders](../../../VERTEX_FLOW.md#3-passage-and-the-cone),
\[
 -u'\ge 5\nu/128-.0008,\quad
 |v'|\le(1+\nu)/512+.0012,\quad |w'|\le1/512+.0004 .
\]
For \(r_*=2^{-24}\), the three input boxes give
\(K\le1.5r_*^2\) and \(0<XK=2g[D+2(1-g)P]\le12r_*\).
Thus \(1/2-2^{-35}\le m<1/2\). At exit,
\[
 J\le\frac{1.5r_*^2}{.93^3 L^2}<2^{-29},\qquad
 |\delta J|\le\frac{12r_*}{.93^3L^2}
              +J(3|y|/.93+2/L),\qquad |J'|\le2.13J.
\]
In this estimate \(\ell\) before normalization is at least one.
The [same rational calculation](halfline_vertex_check.py) now gives
\(A=\widetilde\delta u>.020\) and
\[
 \frac1A\big(|\widetilde\delta v|,|\widetilde\delta w|,
 |\widetilde\delta J|,\widetilde\delta K\big)
   \ \le\ (1/2,3/2,1/64,2^{-16}) .                             \tag{2}
\]
The last component is positive. The exit solver normalizes to
\(\delta u=1\). It uses two equal subintervals in the normalized
\(v\) variation and four in the \(w\) variation. The second linear
parameter has zero state width and unit tangent weight, carrying
the centers of these variations. Their radii are entered in the
homogeneous tangent frame, with interval inversion for the errors
as in the earlier exit solver.

The solver applies the [varying-angular positive-end test](halfline_interval.md#2-positive-end-test-and-orientation).
It uses the rows with \((R_{\min},s_*)=(.87,.15),(.87,.19),(.80,.10)\)
and the upper bound \(2^{-16}/(m^3L_0^2(3m-1)^2)\) on the forcing
coefficient from (2). For the log-volume variation it uses
\(3\delta G/G+\delta L/L\). The guards require **positive** canonical
velocity variation. Consequently success for the remaining exit
panel proves \(X\Phi>0\) with the original orientation.

## 4. Verification

From the PC-3461 directory use Python 3.9+, SymPy and Clang C++20.
The first command checks the polynomial identities and all passage
inequalities. The second includes the positive-end cone verification.
The third integrates all three entrances and the eight exit tests.

~~~sh
python3 -B research/detached/general/halfline_vertex_check.py
python3 -B research/detached/general/halfline_interval.py --sample research/detached/general/halfline_interval.txt
python3 -B research/detached/general/halfline_vertex.py --jobs 4
~~~

The [driver](halfline_vertex.py) accepts **--part entry** or **--part exit**
for separate replay. Use **--source DIRECTORY** to export the generated
C++ solvers. The initial tiles have unit width in \(1024M\) and
width \(1/16\) in \(\lambda\). The table counts binary subdivision
nodes, successful cone leaves, state exclusions, attempted physical
steps and maximum depth. One entrance step advances both copies.

| Chart | Tiles | Nodes | Cone leaves | Exclusions | Steps | Depth |
|---|---:|---:|---:|---:|---:|---:|
| \(D\) | 128 | 85,012 | 26,527 | 16,043 | 8,997,410 | 13 |
| \(P\) | 128 | 131,566 | 32,654 | 33,193 | 12,379,493 | 14 |
| \(g\) | 16 | 68,452 | 26,444 | 7,790 | 6,024,481 | 15 |
| Exit | 8 | 94,520 | 23,503 | 23,761 | 8,783,516 | 17 |

The floating-point assumptions, compiler flags and absolute
remainder bounds are those of the [original vertex proof](../../../VERTEX_FLOW.md#4-the-exits-and-verification).
The extra solver uses at most ten quadratic products per coefficient
recurrence, each with its own accumulator. The cut uses the same
majorants with at most 29 convolution pairs and 32 terms per sum.
It stays within the inherited budgets of 256 signed and 4096
nonnegative operations per widened path. These calculations depend
on the cited base exclusions and cone proofs.
