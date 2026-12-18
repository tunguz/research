# Uniqueness for positive initial curvature sign and warp at least one third

**Theorem.** Prescribe \(g=G(0)\ge1/3,\ S=-G_{xx}(0)>0\)
with \(Q_x(0)=1\). There is **at most one** regular half-line
tending to \(E_+\) over the entire range \(0<K<32/729\). More
precisely, for \(1/3\le g<1\) there is exactly one if
\[
             g<\alpha\left(1+\frac{S}{2g(1-g)}\right)
\]
and none otherwise, where \(\alpha\) is the
[zero-level threshold](slope_degree.md). For \(g\ge1/2\) there
are no such positive-sign solutions. On the region of existence
the slope and \(K\) vary locally analytically with the prescribed pair.

This is a computer-assisted proof outside Lean. Here positive sign
means \(G_{xx}(0)<0\). No slope or angular constant is prescribed.

## 1. The algebraic exclusions

Use positive raw data \((g,P,D)\) where
\[
 K=2gPD=8m^3(1-m)^2(1-2m),\qquad S=2(1-g)(P-g)-D.
\]
A stable solution has \(g<1\) by the maximum test. Write
\[
 A(m)=2m^3(1-m),\quad B=g^2P,\quad t=B/A(m),\qquad
 p_a(g,K)=\frac{g+\sqrt{g^2+K/[g(1-g)]}}2 .
\]
It satisfies \(P>p_a(g,K)>g\), by \(S>0\), and \(B<A(m)\)
by the [strict volume bound](../../../FULL_PROJECTION.md#1-exhaustion-of-the-limiting-section).
For \(g\ge1/3\) the radicand in \(p_a\) is strictly increasing in
\(g\). On \([1/3,1/2]\) its derivative is bounded below by
\(2/3-(32/729)(1/3)/(2/9)^2>0\), and above \(1/2\) both terms
increase. Since \(p_a(m,K)=2m(1-m)\), we obtain
\[
                         1/3\le g<m<1/2.                       \tag{1}
\]
Also \(p_a\) increases with \(K\).

Suppose the desired strict sign \(X\Phi>0\) fails. First consider
\(m\ge11/32\). Use row \(i=88,\ldots,127\) of the
[regular interval proof](halfline_interval.md#3-regular-axis-interval-coverage),
where \(m\in[m_-,m_+]=[i,i+1]/256\) and \(j_i/32\) is the lower
certified \(t\). Then
\[
             g^2p_a(g,K)<B<C_i=A(m_+)j_i/32\le7/128.
\]
For \(88\le i\le116\), substituting \(p=9C_i\) gives
\((8/9)p(p-1/3)\le K(m_+)\). Hence
\(C_i\le p_a(1/3,K(m_+))/9\), a contradiction.

For \(117\le i\le127\), the axis equation and volume monotonicity
require
\[
         f(B)=6g-4+B/g^3+Kg^3/B^2\ge0 .
\]
In fact \(f(B)\) is the initial \(x\)-derivative of log volume.
At \(B=g^2p_a\), multiplying \(f\) by \(p_a\) gives
\[
              2gp_a+p_a^2/g-4g(1-g)<0 .
\]
This expression increases with \(p_a\) and vanishes at
\(p_a=2g(1-g)\). The strict inequality follows from (1) and
\(K(m)<K(g)\), where \(K(g)\) uses the same polynomial as \(K(m)\).
At \(B=C_i\) we have the upper bound
\[
            f(C_i)\le6g-4+C_i/g^3+K(m_-)g^3/C_i^2 .
\]
This is convex in \(g\) and negative at both \(1/3\) and \(19/50\)
by rational substitution in each row. These endpoints suffice since
\(g^3<B<7/128<(19/50)^3\). Convexity of \(f\) in \(B\) now
contradicts its necessary nonnegative sign.

## 2. Six shrinking boxes near the upper angular limit

For \(m\le11/32\) put \(u=m-1/3\). For \(0<u\le1/64\) set
\(p_0=4/9-2u/9\). Direct polynomial bounds give
\[
 K(m)>(8/9)p_0(p_0-1/3),\qquad
 p_0>9A(m)(1-8u),\qquad (1+4u)^2p_0>2m(1-m).
\]
The [checker](slope_upper.py) expands each difference in \(u\)
and bounds all negative higher coefficients at \(1/64\) after
dividing out the lowest power. Thus \(P>p_a(1/3,K)>p_0\).
For the input \(x_0=\sqrt{2m(1-m)/P}\) of the regular solver,
\(g=m x_0\sqrt t\). Therefore
\[
     1-8u<t<1,\qquad 1-3u\le (3m)^{-1}\le x_0<1+4u.
\]
When \(u\le2^{-12}\), the [whole upper strip](halfline_comparison.md#5-the-whole-upper-strip)
applies because \(3u<(11/64)^4\). Otherwise some
\(a=2^{-n},\ 7\le n\le12\), has \(a\le u\le2a\).
Use the full box
\[
 m\in1/3+[a,2a],\quad t\in[1-16a,1],\quad x_0\in[1-8a,1+8a].
\]
The binary64 enclosure of \(m\) adds \(2^{-50}\) to the radius
to cover rounding of its center. Subdivision checks exact equality
of the two half-width displacements in every coordinate.

The [new driver](slope_upper.py) uses the unchanged
[positive angular solver](halfline_interval.py) and its
[cone tests](halfline_interval.md) with three additional strict
exclusions. An entire interval is discarded if \(3g<1,\ g>m\)
or \(4g(1-g)P(P-g)-K<0\), the latter expression being \(2gPS\).
The inherited tests transport the oriented derivative at fixed
initial warp and curvature. These are the new replay counts.

| \(n\) | Cells | Positive cones | Flow exclusions | Axis exclusions | Steps |
|---:|---:|---:|---:|---:|---:|
| 7 | 2647 | 362 | 550 | 412 | 151950 |
| 8 | 2073 | 293 | 436 | 308 | 173141 |
| 9 | 1679 | 233 | 350 | 257 | 204932 |
| 10 | 1421 | 209 | 275 | 227 | 254564 |
| 11 | 1235 | 177 | 251 | 190 | 303285 |
| 12 | 1107 | 168 | 225 | 161 | 329925 |

All six boxes passed with maximum depth 18 across 10,162 cells
and 1,417,797 attempted steps. A separate full replay of the 711
inherited tiles passed with zero failures and 115,612,839 attempted
steps. Its count file matched [the saved output](halfline_interval.txt)
byte for byte. This proves the strict
sign in the remaining angular region. Every stable slope on a
fixed line in the theorem therefore crosses the
[global residual](halfline_order.md#1-a-global-signed-residual-and-its-terminal-sign)
strictly upwards. The [signed count](slope_degree.md) gives the
stated alternative.

From the problem root with Python 3.9+, SymPy and Clang C++20,
the first command replays the new proof, including checks of the
saved counts for the older grid. The second independently regenerates
all 711 inherited tiles.

~~~sh
python3 -B research/detached/general/slope_upper.py --jobs 3
python3 -B research/detached/general/halfline_interval.py --jobs 6
~~~

## 3. Extending the result across the sign change

Set \(b=g+S/[2(1-g)]\). Each row below gives **at most one**
stable solution over **all positive angular levels** whenever
\(g\ge g_0\) and \(b/g\ge r\), including both equalities.
In the nonconstant case the count is again one if \(g<\alpha(b/g)\)
and zero otherwise. Handle \(S=0\) by the constant solution rule.
For instance \(g\ge2/5,\ S\ge-g(1-g)\) suffices.

| \(g_0\) | \(r\) | Rational boxes including subdivisions |
|---:|---:|---:|
| \(7/20\) | \(15/16\) | 119 |
| \(3/8\) | \(3/4\) | 111 |
| \(2/5\) | \(1/2\) | 145 |
| \(7/16\) | \(3/8\) | 141 |
| \(1/2\) | \(3/10\) | 113 |
| \(3/5\) | \(1/4\) | 41 |
| \(21/32\) | \(3/16\) | 41 |
| \(3/4\) | \(1/8\) | 41 |

The argument uses the old volume tiles and the axis potential alone.
Take the same rows \(i=88,\ldots,127\) as in §1 and append
\(i=87\) for the **entire** \(1/3\le m\le11/32\), with
\(C_{87}=A(11/32)\) from the strict volume bound. On each such row
a counterexample to strict positivity would have \(B<C_i\).
On a closed subinterval \(l\le g\le h\) this gives
\[
 d\le P < p=C_i/l^2,\qquad
 d=\frac{rl+\left\lfloor 2^{32}\sqrt{(rl)^2+K(m_+)/[h(1-l)]}
                     \right\rfloor 2^{-32}}2 .
\]
Indeed \(P=(b+\sqrt{b^2+K/[g(1-g)]})/2\), and \(g(1-g)\le h(1-l)\).
If \(d\ge p\) or \(rl\ge p\), the interval is impossible. Otherwise
\[
 0\le6g-4+P/g+K/(gP^2)
 \le6h-4+P/l+K(m_-)/(lP^2).
\]
The right side is convex in \(P\). Negative values at both \(d,p\)
exclude the interval. Starting with \([g_0,1]\) the driver bisects
\(g\) until these tests pass, using exact fractions and integer
square root throughout. The first command in §2 includes these tests.

If one counts only solutions with \(0<K\le675/16384\), i.e.
\(m\ge3/8\), three further pairs \((g_0,r)\) give **at most one
in this angular subinterval** by the same proof on rows 96–127.
They are \((7/24,1),(5/16,4/5),(1/3,17/32)\), using 278, 224 and
286 rational boxes. The interval restriction preserves the
one-dimensional argument because \(K\) increases with \(P\).
The signed count over the full angular range does not give the
count restricted to this smaller interval.
