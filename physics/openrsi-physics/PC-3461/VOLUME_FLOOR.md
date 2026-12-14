# Excluding small volume and extending the full angular strip

Use ordered, regular nonconstant stable half-lines with unit
inward slope. Keep the notation of [the volume proof](VOLUME_CUT.md).
In particular
\[
 \begin{gathered}
  z=3m-1,\quad A=2m^3(1-m),\quad
  K=k(m)=8m^3(1-m)^2(1-2m),\qquad 1/3<m<1/2,\\
  g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad
  t=g^2P/A,\quad V=-\log t,\quad X=\sqrt{2m(1-m)/P},\\
  c=\log(\widehat g/g)/V .
 \end{gathered}
\]
The reference \(\widehat g\) denotes the affine jet at the same
volume and \(K\). Write
\(\mathcal D_c\Phi=\Phi_U+(h_{\rm aff}'+c)\Phi_h\).

**Computer-assisted theorem.** For every such shot,
\[
 \boxed{\quad m\le 23/64
  \quad\text{or}\quad (m\le13/32,\ t\le1/8)
  \quad\Longrightarrow\quad \mathcal D_c\Phi\ne0.\quad}          \tag{1}
\]
The second assertion gives a floor on \(t\) for any remaining
stationary point through \(m=104/256\). The first assertion reaches
\(m=92/256\) without a volume restriction. Thus on
\[
     \frac{184074543}{4294967296}=k(23/64)
         =0.0428581943269819\ldots \le K<32/729
\]
both projected counts vanish. Each prescribed signed \(c\ne0\)
has one simple shot. This covers about \(2.363676\%\) of the
full angular interval.

## 1. Four covers

The [preceding strip](TILTED_STRIP.md) covers \(m\le17/48\).
For \(17/48\le m\le13/32\), use [the direction and volume exclusions](VOLUME_CUT.md)
and [the jet bound](TRIJET.md). A stationary point would satisfy
\[
  V>7z,\qquad -5/16<c<1/4,\qquad
  P<11/4,\qquad D<4,\qquad t>2K^2>1/512.
\]
Here \(k(13/32)=2379351/67108864>2^{-44}\).
When \(t\ge1/8\), we also have \(|c|<1/4\).

**Scalar cover.** The [scalar three-jet method](TRIJET.md#1-a-scalar-cover)
excludes every stable shot with
\[
       g\le1/16,\qquad t\le1/8,\qquad K\ge k(13/32).
\]
Use the full box \([0,11/4]\times[0,4]\times[0,1/16]\)
in \((P,D,g)\), including the boundaries. Evaluate \(K=2gPD\),
the inherited jet inequalities, and the two new cuts on \(K,t\)
with the original interval bisections for \(A\).
The scalar equation, axis series, step rule, and tests for violation
of volume monotonicity are unchanged. The solver accepts no box
by inclusion in a target chart.

**Small volume.** Here \(t\le1/8\), so \(V>7z\) throughout
the stated angular range. Assume \(g\ge1/16\) by the scalar cover.
The [affine estimates](COMPACT_FLOW.md#1-reduction-to-bounded-charts) give
\[
 X^2>16/99,\qquad |\log X+cV|\le V/6,
 \qquad X\le t^{-23/48}.
\]
Also \(D=2m(1-m)(1-2m)X/\sqrt t\), with coefficient
decreasing to a value above \(4/45\) at \(m=13/32\).
Thus \(X<45\sqrt t\) and \(X^{47/23}<45\), giving \(X<7\).
In this chart use the reverse polynomial signs in
[VOLUME_CUT, equation (5)](VOLUME_CUT.md#2-the-band-and-the-two-outer-directions)
at \(1/4\) on the positive side and \(5/16\) on the negative side.
In particular the latter uses \(t^{5/16}=r\sqrt{\sqrt r}\)
for \(r=t^{1/4}\). Keep \(g\ge1/16, P\le11/4, D\le4\).
This calculation disables both tangent tests. Every leaf is excluded
by an input or flow inequality.

**Middle volume.** From here take \(17/48\le m\le23/64\)
and \(t\ge1/8\). If \(V\ge12z\), then \(V\ge3/4\), so
\(t<1/2\). Use \(6/16<X\le8^{5/12}<39/16\). Retain the
two cuts on the direction at \(1/4\) and the earlier tangent tests.

**Tilted band.** In the last range \(7z\le V\le12z\)
reuse \(S=t+16(m-11/32)\) from [the preceding strip](TILTED_STRIP.md).
Here \(1/16\le z\le5/64\). We have
\[
 e^{-3/4}\big[1-12(z-1/16)\big]+\tfrac{16}3(z-1/32)
 \le S\le e^{-7z}+\tfrac{16}3(z-1/32).
\]
Use the tangent line of the convex exponential on the left and
check both bounds at the endpoints to get \(20/32<S<27/32\).

A tighter bound on \(X\) keeps the preceding mesh valid.
At fixed \(m\), let \(y=\widehat g\). Then
\(X=(y/m)e^{(1/2-c)V}\).
By \(|h_{\rm aff}'|\le1/6\), the derivative of \(\log y\)
in \(V\) lies in \([-2/3,-1/3]\).
The lower envelope \((y/m)e^{V/4}\) decreases in \(V\),
and the upper envelope \((y/m)e^{3V/4}\) increases. It therefore
suffices to check both at \(V=15/16\), the maximum of \(12z\).

Put \(r=e^{-15/64}\), \(B=Ar^4\) at that endpoint. In each of
64 equal \(m\) bins the [rational checks](volume_floor.py) give
\[
 F((11/16)mr)>0,\qquad F((22/16)mr^3)<0,\qquad
 F(v)=4(1-v)B(B-v^3)-Kv^3 .
\]
To verify the first sign, take the largest trial \(v\),
smallest \(B\) and largest \(K\), checking \(v^3<B\).
For the second, use the opposite endpoints, since \(v^3\ge B\)
already implies a negative sign. Use the degree 11 positive
exponential series with twice the first omitted term for its tail.
The [affine sign criterion](TRIJET.md#1-a-scalar-cover)
gives \(11/16<X<22/16\). Apply both cuts at \(1/4\).

## 2. Numerical domains and replay

The last three covers use the [volume solver](TILTED_STRIP.md#2-transport-and-cuts).
Write \(I_j=[j,j+1]\). All bins below are closed and all integer
ranges are inclusive. Each \((j,n)\) tile starts with
\(X\in I_i/16\) for all its indicated indices.

| Cover | Volume coordinate | \(m\) | \(i\) | \(j\) | \(n\) |
|---|---|---|---:|---:|---:|
| Tilted | \(S\in I_j/32\) | \(I_n/1024\) | 11–21 | 20–26 | 362–367 |
| Middle | \(t\in I_j/32\) | \(I_n/256\) | 6–38 | 4–15 | 90–91 |
| Small | \(t\in[2^{-j},2^{1-j}]\) | \(I_n/256\) | 6–111 | 4–9 | 90–103 |

The two untilted charts set \(S=t\) and use \(\nabla t=(0,1,0)\).
All inherited arithmetic assumptions apply. For replay, use
Python 3 with assertions and Clang C++20.

~~~sh
python3 -B volume_floor.py --jobs 3
python3 -B volume_floor.py --audit volume_floor_tiles.txt
~~~

The first command checks the bounds and runs every integration.
The second checks only the rational margins, coverage indices and
subdivision identities of [the saved counts](volume_floor_tiles.txt).

All 151 tiles passed. Depth is the maximum over the corresponding tiles.

| Cover | Tiles | Nodes | Axis attempts | Trial steps | Tangent successes | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Scalar | 1 | 448,729 | 405,795 | 3,639,890 | 0 | 181,446 | 42,919 | 28 |
| Tilted | 42 | 124,384 | 122,904 | 11,422,122 | 40,748 | 20,195 | 1,480 | 23 |
| Middle | 24 | 6,218 | 5,470 | 169,795 | 0 | 2,757 | 748 | 6 |
| Small | 84 | 1,745,172 | 1,714,944 | 48,215,930 | 0 | 846,810 | 30,228 | 15 |
| Total | 151 | 2,324,503 | 2,249,113 | 63,447,737 | 40,748 | 1,051,208 | 75,375 | 28 |

This proves (1) without accessibility assumptions.
[Properness and matching](PROJECTED_STRIP.md) give the full signed
count and, by the same compact-band argument, one open interval
per sign for regular fibers on the added strip at sufficiently high
orders. The argument is outside Lean and provides no finite order
cutoff.
