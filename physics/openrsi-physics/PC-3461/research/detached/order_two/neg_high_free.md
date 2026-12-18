# Order two at the negative inward end with \(g\ge5/8\)

Use \(\Lambda=-1,\ c=1\), ordered axes and
\(1/256\le K\le1/128\), with the slope ratio free. A non-affine
order-two solution has exactly one end with negative inward
\(W=G_{xxx}/G\). Orient from that end and normalize its inward
\(Q\)-slope to one. Use
\[
   g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad w=p+D,\quad q=D/w.
\]

**Computer-assisted result.** If \(g\ge5/8\) the fixed-\(K\)
differential of the divided shot is nonzero. The orientation is
determined solely by \(W\). No selection by the central flux is needed.

The [direct test](axis.md#common-exclusions-and-the-direct-derivative)
applies to this orientation with the following changes.

* Cover all \(80\le128g\le128,\ 0\le128q\le128\). The general
  jet, positivity and energy bounds give \(0<g<1,\ p,D>0\),
  \(w<48,\ 8g^2p\le1,\ g/2+3p/16+D/48\le1\).
  The initial curvature \(\lambda=D-2(1-g)(p-g)\) is positive.
* Omit the restriction \(q>(1-q)g^3\), the two exclusions for
  a high rising warp and the interior central-flux test.
  Keep the exclusions \(G\notin(0,1)\) and \(GP\le0\).
* Use the [same initialization and arithmetic](../positive_orders/README.md#3-interval-cover-and-arithmetic).
  In this range the initial degree-12 guard fails since \(g\ge5/8\).
  The degree-22 initializer allows \(g\) up to one. The step numerator
  is .42 and the third splitting weight is 12.

In particular, the sign sequence of the divided mode and the
[unrestricted cap derivative estimate](../positive_orders/next_cap.md)
do not require a choice of central flux. The sign sequence follows
from the two interior zeros and the initial mode sign. The derivative
estimate uses negative inward curvature at the far end, guaranteed
by positive inward \(W\) there. A passing derivative test rules out
a regular right variation in a fixed-\(K\) direction. Every terminal
box excludes a match or passes this test.

## Verification

The [driver](neg_high_free.py) generates its direct solver by
removing exactly two blocks from [axis.cpp](axis.cpp) and checks
that each block occurs once. One contains the initial flux comparison.
The other contains the two high-warp tests and the interior flux test.
The same solver can be used for smaller \(g\) with its initial series
and step size chosen by the original code.

The [records](neg_high_free.txt) use the direct columns of
[the original sweep](axis.md#replay). Each of the 6,144 closed
squares has the original 56 intervals in the tilted coordinate.
Their total of 344,064 initial boxes includes both angular endpoints.

The 464 panels produced 5,143,729 terminal boxes, including
664,467 strict derivative tests, with 474,806,814 sampled states
and maximum bisection depth 19. These are counts of interval
tests. They give no count of the profiles in any box.

From the PC-3461 directory run

~~~sh
python3 -B research/detached/order_two/neg_high_free.py --jobs 8
~~~

The option <code>--records-only</code> checks the source transformation,
constants, integer totals and full rectangular coverage without repeating
the interval integrations. This proof is outside Lean.
