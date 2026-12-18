# Negative inward mode, high \(q\) at order two

Use ordered axes, \(\Lambda=-1,\ c=1\), \(0<K\le1/256\),
and the [central flux orientation](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum).
Suppose the selected end has negative inward \(W=G_{xxx}/G\).
With \(Q_x(0)=1,\ g=G(0),\ p=P(0),\ D=K/(2gp)\) write
\(w=p+D,\ q=D/w\).

**Result.** In this orientation every non-affine order-two profile
with \(q\ge7/8\) is a regular point of the angular projection.
The result allows every endpoint slope ratio.

The [original sweep](axis.md) leaves 48 closed squares in this
range. They fill the rectangle
\[
            0\le128g\le3,\qquad112\le128q\le128.
\]
For each of them the [direct verifier](axis.cpp) completes the
adaptive integration. It uses exactly the original
[jet, flux, phase and return criteria](axis.md#common-exclusions-and-the-direct-derivative)
with step numerator .34. In particular the only derivative test
is the strict one on a section \(b\ge4\) at fixed \(K\). No
hypothesis on the location of the second node is needed.
Closed boxes containing \(g=0\) or \(q=1\) are included to bound
nearby positive levels. The conclusion requires \(K>0\).

| Initial boxes | Terminal boxes | Strict derivative tests | Sampled states | Maximum depth |
|---:|---:|---:|---:|---:|
| 2,688 | 3,914,846 | 210,215 | 289,440,889 | 21 |

These totals count interval decisions. An accepted derivative box
may contain no profile. In conjunction with the earlier cover,
the only squares left by these two certificates for the selected
negative end are in \(128g<2,\ 83<128q<95\).

The [records](neg_high.txt) list one square per line with the
same fields as the direct rows in the original sweep. The
[driver](neg_high.py) checks their exact placement in the earlier
residual, the tiling and counts. The default mode repeats the
integrations with the strict floating-point flags used in the
original proof. From the PC-3461 directory run

~~~sh
python3 -B research/detached/order_two/neg_high.py --jobs 8
~~~

Use <code>--records-only</code> to skip the integrations.
The interval proof is outside Lean.

## Optional flux exclusion at a rising warp

The following test is available at any order for the selected flux
orientation. At an interior point take \(dx/ds=\sqrt Q\),
\(a=(\log G)_s,\ z=(\log GP)_s,\ r=Q_x/\sqrt Q,\ C=6G-4\).
The [energy identity](../../../MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
implies
\[
 0<J+L=r(a+z)-a^2+az-z^2-C,\qquad J=K/(GP^2),\quad L=P/G.
\]
The following three simultaneous inequalities exclude a match.
\[
   0<a<r,\qquad 2ra-a^2<C,\qquad
   r^2/4+3ra/2-3a^2/4-C<2G^3 .
\]
Indeed the quadratic in \(z\) has vertex \((r+a)/2\) strictly
between \(0\) and \(r\). At both endpoints its value is negative,
so \(0<z<r\). The last inequality bounds its maximum by \(2G^3\).
Consequently \(J<2G^3\), \(r-z>0\) and \(a+z>0\), contradicting
the [flux selection rule](../positive_orders/axis_warp.md#selecting-the-end-by-a-flux-at-the-central-maximum).
The test avoids division by \(P\) when \(p\) is close to zero.

The optional <code>--energy</code> run applies [this test](neg_high.hpp)
before evaluating \(GP\) in the original direct code. On the
[three squares touching \(q=1\)](neg_high_energy.txt) the number
of sampled states drops from 123,041,020 to 109,574,419. Both
computations give the same conclusion. Only the direct computation
enters the table above.
