# The upper-volume band beyond \(9z\) for \(P_i\le1/4\)

Consider regular nonconstant stable half-lines with ordered axes
and unit inward slope. Use the [volume-cut notation](VOLUME_CUT.md)
\[
 \begin{gathered}
 1/3<m<1/2,\quad z=3m-1,\quad A=2m^3(1-m),\quad
 K=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad
 B=g^2P,\quad U=\log B,\quad h=-\tfrac12\log P,\\
 t=B/A,\quad V=-\log t,\quad X=\sqrt{2m(1-m)/P},\quad
 c=\log(\widehat g/g)/V,
 \end{gathered}
\]
where \(\widehat g\) is the affine jet at the same \(K,U\).

**Computer-assisted theorem.** The projected derivative
\[
                   \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h
\]
is nonzero whenever
\[
             m\ge13/32,\quad V\ge9z,\quad
             1/16\le t\le1/8,\quad P\le1/4 .
\]
The last condition is equivalent to \(X^2\ge8m(1-m)\).
In this band \(X\ge\sqrt{63/32}\) therefore suffices.
No accessibility assumption enters the argument. This proof
is outside Lean. It leaves open the portion with \(P>1/4\).

## 1. Bounds for the axis data

Since \(9z\le V\le\log16<45/16\), we have
\(13/32\le m<7/16\). Thus \(8m(1-m)<63/32\).
Use monotonicity of \(K(m)\) and \(A(m)\), and
\(D/g=2(1-m)(1-2m)/t\), to obtain
\[
 .02649<K<.03546,\qquad .00497<B<.0118,\qquad
                 9/8\le D/g\le57/16 .                       \tag{1}
\]
The lower bound on \(B\) and \(P\le1/4\) give \(g>9/64\).

By [the direction result](VOLUME_CUT.md#2-the-band-and-the-two-outer-directions)
we need consider only \(|c|\le1/4\). With \(q=t^{1/4}\), its
affine-polynomial tests give
\[
 \begin{aligned}
 2(1-gq)(P-gq^3)-Dq^3 &\ge0,\\
 2(1-gq)(Aq-g^3)-Dg^2 &\ge0,\\
 2(q-g)(Pq^3-g)-Dq &\le0\qquad (g<q).
 \end{aligned}
\]
The second is the first multiplied by \(g^2/q^3\). Since
\(0<gq<1\), the second and (1) imply
\[
 g^3\le\frac{2Aq}{2+9/8}
 <\frac{2A(7/16)(3/5)}{2+9/8}<(22/64)^3.
\]
Consequently \(P>.00497/(22/64)^2>1/32\) and
\(D\le57g/16<10/8\).

## 2. Finite cover

Take the closed boxes
\[
 (P,g,D)\in[n,n+1]/32\times[i,i+1]/64\times[j,j+1]/8,
 \quad 1\le n\le7,\quad 9\le i\le21,\quad 0\le j\le9 .
\]
By (1), discard a box only if one of the ranges for \(2gPD\),
\(g^2P\), or \(D/g\) misses its corresponding closed interval
in (1). Each extremum used here is at a corner.
The [driver](ninth_band.py) computes the 171 remaining triples
by integer products and checks them independently by rational arithmetic.

Subdivide the following six boxes into 16 children each.
\[
 (n,i,j)\in\{(5,12,3),(6,11,3),(6,12,3),
             (7,10,2),(7,10,3),(7,11,2)\}.
\]
The child indices are \((4n+a,2i+b,2j+d)\) at spacings
\((1/128,1/128,1/16)\), with \(0\le a\le3\) and
\(b,d\in\{0,1\}\). The executable accepts broader input
ranges for exploratory runs. Only the grid above is asserted.

Use the [refined five-variable solver](WIDER_X.md#3-refinement-and-conditional-log-volume-estimate)
with the angular bracket \([13/32,7/16]\). Apply (1), the
three affine tests, the initial volume inequality, and the
conditions on \(t,V\). The threshold \(1/4\) on \(P\) is
built into the grid. The axis series, tangent, flow and
positive-end test are unchanged.

There is one additional exclusion after a shear of \(P\).
Before changing the first input coordinate to
\(P-\alpha(g-g_*)-\beta(D-D_*)\), save the current physical
interval for \(P\). Descendants must meet both that interval
and the initial tile's \(P\) interval when evaluated in physical
coordinates. Each branch makes at most one nontrivial shear.
The same interval assertion as in the parent solver ensures
the enlarged first-coordinate radius contains the image of
the old box. If the descendant misses either saved interval
strictly, it cannot represent any required point of the old box.

## 3. Replay

Use Python 3 with assertions enabled and Clang C++20.
The [previous arithmetic assumptions and error bounds](WIDER_X.md#4-replay)
apply. The first command recomputes the interval tests. The second
checks the exact margins, covering grid and
[stored tree counts](ninth_band_tiles.txt) without reintegration.

~~~sh
python3 -B ninth_band.py --jobs 4
python3 -B ninth_band.py --audit ninth_band_tiles.txt
~~~

| Cover | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Band | 165 | 240,011 | 190,419 | 8,202,293 | 20,424 | 50,072 | 49,592 | 25 |
| Refined | 96 | 410,350 | 372,726 | 20,583,864 | 86,390 | 81,209 | 37,624 | 23 |
| Total | 261 | 650,361 | 563,145 | 28,786,157 | 106,814 | 131,281 | 87,216 | 25 |

The record includes only completed tiles in the stated cover.
Every leaf either failed a necessary condition or passed the
positive-end tangent test.
