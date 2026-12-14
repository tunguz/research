# Extension through \(11z\) for \(m\ge15/32\) at small \(X\)

Use [the preceding notation](TEN_BAND.md) for regular nonconstant
stable shots with ordered axes and unit inward slope. In particular
\[
 \begin{gathered}
 z=3m-1,\quad 1/3<m<1/2,\quad A=2m^3(1-m),\quad
 K=8m^3(1-m)^2(1-2m),\\
 P=P_i,\quad g=G(0),\quad D=K/(2gP),\quad
 B=g^2P,\quad t=B/A,\quad V=-\log t,\qquad X=\sqrt{2m(1-m)/P}.
 \end{gathered}
\]

**Computer-assisted theorem.** We have
\[
  \Phi_U+(h'_{\rm aff}(U)+c)\Phi_h\ne0
   \quad\text{when}\quad
  m\ge15/32,\quad 10z\le V\le11z,\quad X\le3/2 .
\]
The calculation is independent of accessibility and outside Lean.

## 1. Bounds

We have \(65/16\le V\le11/2\), so
\[
   .00401<t<.01799,\quad
   P\ge \frac89 m(1-m)>.221,\quad 0<K<.014539 .
\]
As \(t>81/2^{32}>2^{-48}\), [the direction cuts](VOLUME_CUT.md)
and [the earlier negative exclusion](DEEP_FLOW.md) allow the
restriction \(-5/16\le c\le1/4\), with the same affine tests as
in the preceding proof. We also have \(P<11/4\) by
[the jet bound](TRIJET.md).
Use \(1/16<\sqrt t\) and \(X\le3/2\) to obtain
\[
 g=mX\sqrt t\le\tfrac34\sqrt t<7/64,\qquad
 D=\frac{2m(1-m)(1-2m)X}{\sqrt t}<
      \tfrac12\cdot\tfrac1{16}\cdot\tfrac32\cdot16=6/8 .
\]

## 2. Jet grid and test

Take the closed bins
\[
 (P,g,D)\in [a,a+1]/8\times[i,i+1]/64\times[j,j+1]/8,
 \qquad 1\le a<22,\quad 0\le i<7,\quad 0\le j<6.
\]
Apply the [jet screening](TEN_BAND.md)
with angular panels \([l,r]=[n,n+1]/1024\), \(480\le n<512\).
Intersect the \(P\) interval with \(P\ge8l(1-l)/9\).
Use \(K(r)\le K\le K(l)\) and
\[
 .000441<A(l)/E_+(11(3r-1))\le B
   \le A(r)/E_-(10(3l-1))<.002159 .
\]
The same bounds \(E_\pm\) by the exponential series apply up to
\(11/2\), since at degree 32 and higher the ratio of successive
terms is at most \(x/33\le1/6\).
Keep a bin if at least one panel permits all three overlaps
for \(B=g^2P,\ K=2gPD,\ K^2=4PBD^2\). This leaves 104 bins.

Use the axis solver from that proof with the present bounds
on \(P,B,t,V,X\). The cut \(P\ge8l(1-l)/9\) uses the current
left endpoint of the angle bisection. The inherited initial
log volume deficit allowance 10 remains valid because
\(V\le11/2\). The axis series, tangent, shear, pressure
projections at a cut and positive-end cone test are unchanged.

## 3. Replay

Use Python 3 with assertions and Clang C++20 under the same
[binary64 assumptions](EIGHTH_FLOW.md#5-replay-and-consequences).
The [driver](eleven_small_x.py) checks the parent solver digest
when generating the C++ source. The first command executes
the integrations. The second checks exact bounds, the screen
and the [stored counts](eleven_small_x_tiles.txt) only.

~~~sh
python3 -B eleven_small_x.py --jobs 4
python3 -B eleven_small_x.py --audit eleven_small_x_tiles.txt
~~~

| Grid | Tiles | Nodes | Axis attempts | Trial steps | Tangent successes | Flow exclusions | Input cuts | Depth |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Axis | 104 | 1,875,906 | 1,586,066 | 47,550,045 | 102,122 | 552,599 | 283,284 | 35 |

Every tile passed. The last column gives the maximum depth.
Each terminal box passed a tangent test or violated a necessary
condition for stability. The counts describe the completed grids.
All generated sources matched the ones used for the interval runs.
