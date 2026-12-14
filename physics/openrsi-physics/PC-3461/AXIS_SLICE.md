# A large-\(X\) slice at \(V\ge10z\)

Use the [stable-section notation](TEN_X.md) with ordered axes,
unit inward slope and a nonconstant regular stable shot. In particular
\[
 \begin{gathered}
 A=2m^3(1-m),\quad K=8m^3(1-m)^2(1-2m),\quad z=3m-1,\\
 P=P_i,\quad g=G(0),\quad D=K/(2gP),\quad X^2=2m(1-m)/P,\\
 B=g^2P,\quad t=B/A,\quad V=-\log t,\quad U=\log B,\quad h=-\tfrac12\log P.
 \end{gathered}
\]

**Computer-assisted theorem.** The projected derivative
\(\Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\) is nonzero in the closed set
\[
     449/1024\le m\le462/1024,\qquad V\ge10z,\qquad
      t\ge1/64,\qquad P\le2/9 .
\]
This includes all \(X\ge3/2\) in the stated \(m,V,t\) range.
The calculation does not assume accessibility from Kerr and is
outside Lean.

## 1. Input bounds

Write \(l=449/1024,\ r=462/1024\). Since
\(e^{10(3l-1)}>1000/43\), we have \(t<.043\).
Using monotonicity, \(K=2gPD\) and \(B=At\), obtain
\[
 \begin{aligned}
 .0216&< K(r)\le K\le K(l)<.0262,\\
 .00147&< A(l)/64\le B<.043A(r)<.0044,\\
 19/8&< a:=D/g=2(1-m)(1-2m)/t<9.
 \end{aligned}
\]
The [volume and exterior bounds](TEN_X.md#1-reduction)
reduce this to \(-5/16\le c\le1/4\) because
\(1/64>81/2^{32}>2^{-48}\). The second
[affine test](TEN_X.md#3-interval-calculation)
with \(s=t^{5/16}\), \(v=t^{1/16}\) gives
\[
       2(1-gs)(Av-g^3)\ge ag^3.
\]
Since \(0<gs<1\), this implies \((2+a)g^3\le2A(r)\).
As \(a^3/(2+a)\) is increasing on \(a>0\),
\[
       g^3\le\frac{2A(r)}{2+19/8}<(3/8)^3,\qquad
       D^3\le\frac{2A(r)9^3}{11}<(5/2)^3.
\]
Consequently \(.01<P\le2/9<.223\),
\(g^2=B/P>.00147/.223>(5/64)^2\) and \(D>1/8\).

## 2. Closed grid

Use the [same axis solver](ten_x.py) on
\[
 (P,g,D)\in[n,n+1]/32\times[i,i+1]/64\times[j,j+1]/8,
 \quad 0\le n\le7,\quad 5\le i\le23,\quad 1\le j\le19 .
\]
Require the intervals for \(2gPD,g^2P,D/g\) to intersect
\([.0216,.0262],[.00147,.0044],[19/8,9]\), respectively.
All extrema are at corners. This leaves 362 boxes.
Subdivide the following three into 16 children each.

| \(n\) | \(j\) | \(i\) |
|---:|---:|---|
| 4 | 4 | 10 |
| 5 | 3 | 8 |
| 6 | 3 | 7 |

The child indices are \((4n+b,2i+d,2j+f)\) at spacings
\((1/128,1/128,1/16)\), with \(0\le b\le3\), \(d,f\in\{0,1\}\).

Start angular bisection on \([l,r]\), apply §1 and require
\(V\ge10z\), \(1/64\le t\le.043\). The three affine signs, axis
inequality, tangent, shear, conditional pressure projection, flow
and end test are unchanged from the [previous solver](TEN_X.md#3-interval-calculation).
The upper bound 10 for the negative log volume remains valid because
\(V\le\log64<5\).

## 3. Replay

Use Python 3 with assertions and Clang C++20 under the
[previous arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The [driver](axis_slice.py) checks the parent source digest, the
exact margins and the cover before recomputing all interval tests.
The audit mode checks the margins, grid and
[tree counts](axis_slice_tiles.txt) without repeating the integration.

~~~sh
python3 -B axis_slice.py --jobs 4
python3 -B axis_slice.py --audit axis_slice_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Band | 359 | 239,359 | 153,844 | 4,280,170 | 3,395 | 51,830 | 64,634 | 25 |
| Refined | 48 | 81,126 | 65,798 | 3,021,859 | 8,152 | 17,107 | 15,328 | 21 |
| Total | 407 | 320,485 | 219,642 | 7,302,029 | 11,547 | 68,937 | 79,962 | 25 |

Every leaf passed the tangent test or violated a necessary condition.
The record includes only completed tiles of the stated cover.
