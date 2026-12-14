# Lower volumes with \(S\ge2\) and \(P\le2/9\)

Use the [ratio chart](RATIO_FLOW.md) on nonconstant regular stable
half-lines with unit inward slope and ordered axes. Put
\[
 \begin{gathered}
 1/3<m<1/2,\quad z=3m-1,\quad A=2m^3(1-m),\quad
 K=8m^3(1-m)^2(1-2m),\\
 g=G(0),\quad P=P_i,\quad D=K/(2gP),\quad
 X^2=2m(1-m)/P,\qquad B=g^2P,\\
 t=B/A,\quad V=-\log t,\qquad
 t_D=\frac{(1-2m)^2(1-m)}{2m^3},\quad S=t/t_D,\\
 U=\log B,\qquad h=-\tfrac12\log P,\qquad
 c=\log(\widehat g/g)/V .
 \end{gathered}
\]
The affine jet \(\widehat g\) has the same \(B,K\).

**Computer-assisted theorem.** At every \(0<K<32/729\),
\[
 P\le2/9,\quad S\ge2,\quad t\ge2^{-16}
 \quad\Longrightarrow\quad \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\ne0 .
\]
This includes \(X\ge3/2,\ S\ge2,\ V\le22z\), since
\(2m(1-m)\le1/2\) and \(e^{22z}<e^{11}<65536\).
The calculation is for the limiting stable section. It does not
assume accessibility from Kerr and is outside Lean.

## 1. Reduction

The [preceding proof](RATIO_FLOW.md) permits the restrictions
\(1024m\ge500,\ t\le1/768,\ V\ge14z\).
The key extra test in the \(P,g,D\) coordinates is
\[
                 PD^2=\frac{4A^2}{S}\le2A^2\le1/32.             \tag{1}
\]
Indeed \(K^2=4BPD^2\) and \(K^2=16A^3t_D\).
This test removes the cells closest to the affine double end
without introducing any division by the vanishing \(t_D\).

Use three closed ranges with left angular bound \(m_0\).

| Grid | \(t_0\le t\le t_1\) | \(1024m_0\) | \(K_{\max}\) | \(b\) | \(B_1\) | \(r\) |
|---|---|---:|---:|---:|---:|---:|
| Upper | \([1/2048,1/768]\) | 500 | .00572 | .000058 | .000163 | 50 |
| Middle | \([1/8192,1/2048]\) | 506 | .00290 | .0000149 | .0000611 | 98 |
| Lower | \([1/65536,1/8192]\) | 509 | .00146 | .00000188 | .0000153 | 256 |

The last two angular bounds follow because \(t_D\) is decreasing,
\(2t_D(m_0)>t_1\) and \(t\ge2t_D(m)\). For each row use
\[
 K\le K(m_0)<K_{\max},\quad
 b<A(m_0)t_0\le B\le t_1/8<B_1,\quad
 (D/g)^2\le2A/t<1/(4t_0)\le r^2 .
\]
The last bound uses (1). By [the volume theorem](VOLUME_CUT.md)
and [the exterior theorem](DEEP_FLOW.md) we have \(D<4\) and
can restrict to \(-5/16\le c\le1/4\) because \(2^{-16}>81/2^{32}>2^{-48}\).
Then \(g=\widehat g\,t^c\le t^{1/48}/2<1/2\) from
\(\widehat g^3\le B\le t/8\). Thus \(P>4b\) and \(g^2>b/.223\).
In particular \(g>1/64\) on Upper.

The [driver](far_x.py) checks the margins with rational arithmetic,
allowing \(2^{-50}\) absolute error for the new nondyadic cutoffs.
The exponential comparison uses the [Taylor upper bound](large_x.py)
at \(11/4\), raised to the fourth power.

## 2. Grid and tests

The initial closed boxes are
\[
 (P,g,D)\in[n,n+1]/32\times[i,i+1]/64\times[j,j+1]/8
\]
where \(0\le n<8,\ 0\le i,j<32\). Start at \(i=1\) on Upper.
In each row keep all boxes satisfying the separate corner screens
\[
       b\le g^2P\le B_1,\quad 2gPD\le K_{\max},
       \quad D\le rg,\quad PD^2\le1/32 .
\]
The last screen is \(nj^2\le64\). The driver checks these integer
comparisons independently with rational endpoint arithmetic.
Apply the [closed 16-child subdivision](THIRTEEN_X.md#2-closed-covering-grid)
to every listed parent. At level \(k\) multiply the three initial
denominators by \(4^k,2^k,2^k\), respectively. The checked index map
\((n,i,j)\mapsto(4n+a,2i+d,2j+e)\), \(0\le a\le3,\ d,e\in\{0,1\}\),
covers every replaced parent including its boundary.

| Level | Boxes | Terminal tiles | Replaced by children |
|---|---:|---:|---:|
| Upper0 | 1,031 | 861 | 170 |
| Upper1 | 2,720 | 2,712 | 8 |
| Upper2 | 128 | 128 | 0 |
| Middle0 | 1,074 | 989 | 85 |
| Middle1 | 1,360 | 1,352 | 8 |
| Middle2 | 128 | 128 | 0 |
| Lower0 | 1,076 | 939 | 137 |
| Lower1 | 2,192 | 2,067 | 125 |
| Lower2 | 2,000 | 1,995 | 5 |
| Lower3 | 80 | 80 | 0 |

Use the [Low solver](THIRTEEN_X.md#3-interval-tests) with angular
bracket \([m_0,1/2]\), the bounds in §1 and the following cuts.
Use \(P\le.223\), \(V\ge14z\) and the stronger interval test
\(PD^2\le2A^2\) throughout. The \(t\) endpoints are the exact
dyadic bounds in §1 except for the weaker upper cutoff
\(t\le.001303\) on Upper.

| Grid | Lower cutoff on \(P\) | Required lower endpoints before the logarithm | Axis order and cut |
|---|---:|---|---|
| Upper | .00023 | \(t>.0003,\ P>.00015,\ g>0\) | \(18,\ 1/8\) |
| Middle | .000058 | \(t>.00008,\ P>.00003,\ g>0\) | \(24,\ 3/8\) |
| Lower | .000007 | \(t>.000005,\ P>.000005,\ g>0\) | \(24,\ 3/8\) |

If a required lower endpoint is unavailable, subdivide.
On Middle and Lower, before the shear, give priority to \(g\)
when its interval reaches zero. Otherwise prioritize \(P\)
if it reaches zero or if \(t\) fails its lower-endpoint check
and \(r_Pg_*>2P_*r_g\), with centers indicated by stars.
This choice affects only the order of the bisections. All halves
are closed and the dyadic displacements are checked. The split
budgets on Upper are 2,200, 6,500 and 24,000 for levels 0–2.
On the other grids they are 1,800, 5,200, 18,000 and 120,000
for levels 0–3, as needed. Exhaustion fails a tile.

The regular series and its tail checks use the
[degree and rounding bounds](THIRTEEN_SMALL_X.md#3-starting-series-and-incoming-test).
The incoming jet signs, shear, tangent propagation, volume tests
and positive-end cone are unchanged from the Low solver.

One point about the initial allowance 10 in the
[conditional volume test](WIDER_X.md#3-refinement-and-conditional-log-volume-estimate)
is important at these smaller volumes. It is used only in the
cone test, after both direct logarithms in
\[
       u=3\log(G/m)+\log(L/L_0),\qquad L_0=2-2m
\]
succeed. Each requires \(|(y-1)/(y+1)|\le1/4\), which forces
\(3/5\le y\le5/3\). Thus \(|u|\le4\log(5/3)<8/3<10\)
at that cut. This bound is local and does not require \(V\le10\)
at the axis. If a logarithm fails, the cone does not certify
that cut.

## 3. Replay

Use Python 3 with assertions enabled and Clang C++20 under the
[previous arithmetic assumptions](VOLUME_CUT.md#4-verification-and-consequences).
The first command checks the parent digests and repeats the
interval calculations. The second checks margins, coverage
and [recorded tree counts](far_x_tiles.txt) without integration.

~~~sh
python3 -B far_x.py --jobs 8
python3 -B far_x.py --audit far_x_tiles.txt
~~~

| Level | Tiles | Nodes | Axis attempts | Trial steps | Transverse | Flow exclusions | Cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper0 | 861 | 784,415 | 165,036 | 2,163,653 | 116 | 92,802 | 299,720 | 26 |
| Upper1 | 2,712 | 1,642,464 | 1,055,970 | 20,531,438 | 29,599 | 463,698 | 329,291 | 25 |
| Upper2 | 128 | 118,040 | 50,411 | 1,922,889 | 5,637 | 29,032 | 24,415 | 21 |
| Middle0 | 989 | 183,965 | 114,421 | 1,167,221 | 398 | 60,082 | 31,997 | 28 |
| Middle1 | 1,352 | 724,842 | 536,402 | 10,858,345 | 22,833 | 233,133 | 107,131 | 28 |
| Middle2 | 128 | 92,258 | 48,565 | 1,322,909 | 4,148 | 25,316 | 16,729 | 24 |
| Lower0 | 939 | 185,425 | 109,246 | 1,375,687 | 957 | 58,662 | 33,563 | 28 |
| Lower1 | 2,067 | 1,185,839 | 975,450 | 17,785,580 | 11,207 | 420,627 | 162,119 | 28 |
| Lower2 | 1,995 | 2,933,245 | 1,274,707 | 19,688,979 | 58,178 | 491,676 | 917,766 | 30 |
| Lower3 | 80 | 199,474 | 188,418 | 213,354 | 0 | 88,841 | 10,936 | 27 |
| Total | 11,251 | 8,049,967 | 4,518,626 | 77,030,055 | 133,073 | 1,963,869 | 1,933,667 | 30 |

Each terminal tile is recorded once. Every leaf either failed
a necessary condition or passed the tangent test.
