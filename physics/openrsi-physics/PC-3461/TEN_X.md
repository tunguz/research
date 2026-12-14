# The band from \(9z\) to \(10z\) at large \(X\)

Use the [projected stable test](D_TURNS.md) on regular nonconstant
stable half-lines with ordered axes and unit inward slope. Write
\[
 \begin{gathered}
 1/3<m<1/2,\qquad z=3m-1,\qquad A=2m^3(1-m),\qquad
 K=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad
 B=g^2P,\quad t=B/A,\quad V=-\log t,\\
 X=\sqrt{2m(1-m)/P},\qquad U=\log B,\qquad
 h=-\tfrac12\log P,\qquad c=\log(\widehat g/g)/V .
 \end{gathered}
\]
Here \(\widehat g\) denotes the affine jet at the same \(K,B\).

**Computer-assisted theorem.** The projected derivative
\[
                \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h
\]
is nonzero in the closed band \(9z\le V\le10z\) under either condition

* \(P\le1/8\),
* \(P\le 2/9\) and \(m\ge7/16\).

Since \(2m(1-m)\le1/2\), the first condition holds for \(X\ge2\),
and the second holds for \(X\ge3/2\) with \(m\ge7/16\).
Joining the [previous large-X result](WIDER_X.md)
and [middle grid](EIGHTH_FLOW.md#2-axis-grids) gives
transversality throughout
\[
 V\le10z,\qquad \left[X\ge2\quad\text{or}\quad
                    (X\ge3/2,\ m\ge7/16)\right].
\]
No accessibility hypothesis enters the calculation.
The theorem concerns a subregion of the limiting projection and is outside Lean.

## 1. Reduction

The [eighth-band proof](EIGHTH_FLOW.md) disposes of \(t\ge1/8\)
and \(m\le53/128\).
The [ninth-band proof](NINTH_BAND.md) applies at
\(1/16\le t\le1/8\), since \(P\le2/9<1/4\) and \(53/128>13/32\).
The [small-volume argument](SMALL_VOLUME.md) at \(t\le1/16\)
allows the further restriction \(m\ge27/64\).

Thus we need only the ranges
\[
 m_0=27/64\le m<1/2,\quad 1/150<e^{-5}<t\le1/16,\quad
 -5/16\le c\le1/4 .
\]
Here \(V\le10z<5\). The direction bounds follow from
[the volume cut](VOLUME_CUT.md) and [the exterior result](DEEP_FLOW.md)
since \(1/150>81/2^{32}>2^{-48}\). The argument covers arbitrarily
small positive \(K\).

## 2. Bounds for the input grid

Monotonicity of \(K\) and \(A\) gives
\[
  0<K<.0314,\qquad K<.026496\ \text{if }P>1/8,\qquad
  .00055<A(m_0)/150<B\le1/128.
\]
For the conditional bound use \(K(7/16)=27783/1048576\).
By \(\widehat g^3\le At\) and \(c\ge-5/16\), we have
\[
   g=\widehat g\, t^c\le t^{1/48}/2<1/2 .
\]
It follows that \(P=B/g^2>.002\) and, since \(P\le2/9<.223\),
\(g>3/64\). To bound the third input put \(y=1/2-m\). Then
\[
 \frac Dg=\frac{2(1-m)(1-2m)}t
 \le4(1-m_0)y e^{5-30y}
 \le\frac{4(1-m_0)e^4}{30}<\frac{17}4 .
\]
The middle inequality uses the maximum at \(y=1/30\). Hence \(D<17/8\).

Take the closed boxes
\[
 (P,g,D)\in[n,n+1]/32\times[i,i+1]/64\times[j,j+1]/8,
 \qquad 0\le n\le7,\quad3\le i\le31,\quad0\le j\le16.
\]
Retain boxes whose coordinate intervals allow
\(.00055\le g^2P\le 1/128\),
\(2gPD\le.0314\) and \(4D\le17g\), testing each comparison at
its most favorable corner. This leaves 923 boxes. The
[driver](ten_x.py) uses integer products and separately checks the
result by rational arithmetic. Replace the following boxes by 16
children each.

| \(n\) | \(j\) | \(i\) |
|---:|---:|---|
| 2 | 4 | 13, 14 |
| 3 | 4 | 10, 11, 12, 14 |
| 4 | 4 | 8, 9, 10 |
| 5 | 3 | 8, 9, 10 |
| 6 | 3 | 7, 8, 9 |

The children have indices \((4n+a,2i+b,2j+d)\) at spacings
\((1/128,1/128,1/16)\), with \(0\le a\le3\),
\(b,d\in\{0,1\}\). The grid includes all shared faces.

## 3. Interval calculation

Use the [ninth-band solver](NINTH_BAND.md#2-finite-cover) with
the initial angular bracket \([27/64,1/2]\). Apply the bounds of §2
and the restrictions \(.0066\le t\le1/16,\ 9z\le V\le10z\).
With \(q=t^{1/4}\), \(v=t^{1/16}\), \(s=qv=t^{5/16}\),
the necessary [affine signs](VOLUME_CUT.md#2-the-band-and-the-two-outer-directions)
are
\[
 \begin{aligned}
 2(1-gs)(P-gs^3)-Ds^3&\ge0,\\
 2(1-gs)(Av-g^3)-Dg^2&\ge0,\\
 2(q-g)(Pq^3-g)-Dq&\le0\qquad(g<q).
 \end{aligned}
\]
The second is the first multiplied by \(g^2/s^3\), since
\(t/s^3=v\). Use the initial volume inequality
\((6g-4)gP+P^2+2gD\ge0\) as in [the previous proof](WIDER_X.md#2-two-charts).
Require lower endpoints \(P>.001,\ t>.003,\ g>0\) before the logarithm
and axis tests, subdividing otherwise.

The inherited shear of \(P\), variational equation, axis series,
five-variable flow, conditional volume estimate and tangent test
are unchanged. The initial bound 10 in the
[log-volume estimate](WIDER_X.md#3-refinement-and-conditional-log-volume-estimate)
is valid because \(V<5\). No division by \(K\) is needed to close the
boxes near \(m=1/2\).

## 4. Replay

Use Python 3 with assertions enabled and Clang C++20 under the
[previous arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first command recomputes the interval tests and includes a hash
check on the parent solver. The second checks the margins, coverage,
and [subdivision counts](ten_x_tiles.txt) without integration.

~~~sh
python3 -B ten_x.py --jobs 3
python3 -B ten_x.py --audit ten_x_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Band | 908 | 2,627,742 | 966,140 | 30,419,142 | 90,209 | 359,834 | 864,282 | 25 |
| Refined | 240 | 1,182,538 | 1,007,536 | 52,445,875 | 216,222 | 200,165 | 175,002 | 29 |
| Total | 1,148 | 3,810,280 | 1,973,676 | 82,865,017 | 306,431 | 559,999 | 1,039,284 | 29 |

Only successful tiles from the final covering grid are included.
Every leaf failed a necessary condition or passed the tangent test.
