# Complete angular diagram at order one

Use \(\Lambda=-1,\ c=1\), ordered axes and positive angular constant
\(K\). Write
\[
 K_1=8m^3(1-m)^2(1-2m),\qquad m=7/26,\qquad L=1/1024 .
\]
Complete order one by including just its affine resonances.
The auxiliary level \(L\) separates two parts of the proof.

**Computer-assisted result.** For every \(0<K<K_1\) the entire
completed order-one fiber is one circle with two affine marks.
Removing them gives one open interval of each sign. Every non-affine
profile on these levels can approach Kerr at its own fixed \(K\).
The angular projection is a submersion there. The [negative-sign
proof](negative.md) uses flux selection and a quadratic estimate.
The [positive-sign proof](sections.md) treats the last small levels
by comparing variations from opposite ends. Together with the
[order-one peak theorem](../../../ONE_GLOBAL.md), these results
exclude detached components at this order for **every** positive \(K\).

| Level | Non-affine order-one fiber |
|---|---|
| \(0<K<K_1\) | One open arc of each sign |
| \(K=K_1\) | One negative open arc |
| \(K_1<K<M_1\) | One negative circle |
| \(K=M_1\) | One negative profile |
| \(K>M_1\) | Empty |

Here \(M_1=0.03849163513575257036\ldots\). The previous explicit
[lower endpoint](../../../ONE_WIDE.md) was
\(L'_1=5021146473/130516915360\). The result below extends **only
the angular counts**. The prescribed-slope table still uses the
older cutoff. The new argument is outside Lean. A separate [midpoint
proof](symmetric.md) settles the counts for reflection-fixed
profiles down to every positive level at \(n=1,3,5,7,9\).

The first four sweeps treat both signs down to \(1/256\).
Below \(1/256\) continue the negative arc by [the flux and cone
proof](negative.md). For the positive arc use §5 to reach \(L\)
and the [two-ended calculation](sections.md) for \(0<K\le L\).
The two arcs have the same two affine endpoints at every level
below \(K_1=371469/9653618\).

## 1. Choosing the end by the interior mode zero

Use the unit inward slope and the [divided shooting function](../../../UNIFORM_SHOT.md).
The first axis has
\[
 g=G(0),\quad p=P(0),\quad D=K/(2gp),\quad q=D/(p+D),\quad w=p+D,
 \quad \lambda=G_{xx}(0)=D-2(1-g)(p-g).
\]
The order-one equation is \(F=I-2=0\).
It suffices to check \(dF|_{\ker dK}\ne0\) at one end of each
non-affine match with \(1/256\le K\le L'_1\), by the
[one-end argument](../README.md#only-one-end-needs-to-pass-the-test).
Reversal preserves the sign at order one. Consequently an
order-zero reduction to just \(\lambda<0\) would lose an entire
sign.

Let \(x_*\) be the unique interior zero of \(W=G_{xxx}/G\).
The two inward curvatures have the same sign since \(W\) changes
sign once and the inward direction reverses. The two inward
measurements of \(G_x(x_*)\) have opposite signs unless both are
zero. Rescaling to unit slope preserves each sign. We choose the
end where
\[
                         \lambda G_x(x_*)\ge0 .                  \tag{1}
\]
Both choices are allowed in case of equality.

In time \(dx/ds=\sqrt Q\), define
\[
 A=\sqrt Q G_x,\quad r=Q_x/\sqrt Q,\quad
 u=QG_{xx}/\lambda,\quad v=-Q^{3/2}W/\lambda .
\]
Then \(v>0\) before the node and \(v<0\) afterwards. Since
\(v_s=10u-3rv/2\), at the node \(u<0\). In fact \(u\) changes
sign exactly twice, in the order \(+,-,+\). This also follows
directly because \(G_{xx}/\lambda\) starts at one, decreases
strictly before the node, increases strictly afterwards and ends
positive. If \(u<0,\ v\ge0\), then
\[
 \frac{d}{dx}(\lambda G_x)=\lambda^2 u/Q<0
\]
until the node. Thus at such a sample **\(\lambda A<0\) excludes
the chosen presentation**. This test is valid at either sign.
It does not require locating the zero to any specified precision.

This rule also applies to higher odd orders at their middle node.
For \(n=2j+1\), \(v\) has sign \((-1)^j\) just before that node and
\(u\) has sign \((-1)^{j+1}\) there. Choose the end where
\((-1)^j\lambda G_x\ge0\) at the node. On the preceding part of the
same interval of strict sign of \(u\), that product is decreasing.
Applying this extension would require a certified count of the
earlier nodes. Only order one is computed here.

## 2. The test at a return

Let \(a,c\) be constants chosen separately on each initial square.
The variation
\[
 \dot g=a g(1-g),\quad \dot q=c q(1-q),\quad
 \dot w=-w\{a(1-g)+c(1-2q)\}/2
\]
annihilates \(K=2gq(1-q)w^2\). The actual constants are the binary
values computed from the square center by the expressions
\((g_c-.2728)/4,(q_c-.3241)/4\). Their choice is motivated by
the numerical peak location. Only membership of the variation in
\(\ker dK\) is required.

For a regular right cap set \(b=-r,\ h=bv/u\).
The [regular right-end proof](../zero_interval.md#a-right-end-test-well-before-the-standard-return-section)
depends only on the sign of the final \(u\) for interpreting the
ratio. Its differential inequality depends on absolute sizes.
Here \(u>0,\ v<0\) when \(b\ge3\). The same barriers give
\(-6\le h\le-2\), tightened to \(-4\le h\le-3\) when \(b\ge4\).
In particular they prevent any additional zero on this segment.
At a cut with \(b\ge4,\ |bA|<2,\ |b^2\lambda u|<3\), every
regular right variation has
\[
 |\dot h|\le12Z,\qquad Z=\max\big(
 |\dot G|,\ |b\dot A|/8,\ |b^2(\dot\lambda u+\lambda\dot u)|/20\big).
\]
Here all dotted quantities are taken at fixed \(b\). The verifier
adds \(-\dot r/r_s\) times the field to the fixed-time variation.
It tests the strict inequality
\[
                   |b\dot v-h\dot u|>12\,|u|Z .                  \tag{2}
\]
At a regular match the left side is \(|u\dot h|\). If \(\dot F=0\),
the right inverse jet and its derivative agree at \(b=32\) by the
definition of the lifted angle and its nonzero mode pair. Uniqueness
in the variational equations then gives a regular tangent at the
tested cut, contradicting (2).

The [verifier](one.cpp) rejects initial boxes only by the angular
bounds, \(0<w<48\), and the necessary
[energy](../../../FIXED_AXIS.md#2-locating-the-high-orders) and
[jet](../../../UNIFORM_SHOT.md#1-bounds-on-the-two-input-jets) bounds
\(8g^2p\le1,\ g/2+3p/16+D/48\le1\). In the interior it also uses
\(0<G<1\), the [reconstruction](../../../MATCHING.md)
\[
 GP=G(2G(1-G)+rA+\lambda u)-A^2>0,
\]
the nodal rules of §1, and the cap signs and ratios above.
Only definite interval signs are used. Missing a sign crossing
between steps can weaken a rejection. The flags store only
necessary consequences of signs already observed. Every surviving
leaf must pass (2). All other cases, including any failure to
obtain finite bounds, trigger bisection.

## 3. Interval cover and arithmetic

Start with the \(128^2\) closed squares in \(0\le g,q\le1\).
On each square use a third coordinate
\[
 w=z+\alpha(g-g_c)+\beta(q-q_c).
\]
The routine estimate() uses [ordinary trial shots](../../census.cpp)
to suggest slopes for this change of coordinates. The proof is
valid for any binary constants \(|\alpha|,|\beta|\le128\). The
displacement is at most one because the two radii are \(1/256\).
Thus \(-1\le z\le49\) covers every admissible \(w\). Use the
56 intervals formed by \([-1,0]\), 48 intervals of width \(1/32\),
five of width \(1/2\), then \([4,16]\) and \([16,49]\).
Bisection retains both endpoints. Initial dyadic widths and the
depth limit of 43 keep all untransformed centers and endpoints
exact in binary64. In particular the finest unit-square mesh has
denominator at most \(2^{51}\) and the \(z\) mesh at most \(2^{49}\).
The transformation itself uses outward intervals. The three input
columns of \(w\) are \((\alpha,\beta,1)\).

The computation uses the [divided series](../../../SHOT_EXAMPLES.md#initial-series)
and the [order-zero interval integrator](../zero_divided.md#dividing-through-the-affine-locus).
The normalized mode germ is computed even when the input box
straddles \(\lambda=0\). The [rounding and step argument](../zero_interval.md#cover-and-arithmetic)
is unchanged for the degree-14 polynomial flow and degree-12
initialization. For the degree-22 alternative allow \(g\) up to
one. In the complex variable \(t=Q/Q_x^2\) take radius
\(\rho=1/256\), with the same radius in the straight complex
direction on \((g,a_0,\lambda)\), where \(a_0=p-2g(1-g)\).
The guards give initial bounds \(1.02,7,52\) there. Use weights
\((5/4,8,2,10)\) on the four normalized variables, so
\(|6G-2|\le9.5\), with \(B=(1-19\rho)^{-1}\). The respective
numerator and Lipschitz bounds are
\[
 M=(8,180,50.5,20+285\rho),\qquad
 N=(8,240,93,20+510\rho).
\]
With \(e=(\rho,\rho,\rho,1/3)\), the quantities
\((1.02,7,1,0)_i+e_i B M_i\) and
\(e_i(BN_i+15\rho B^2 M_i)\) are strictly below the weights.
This gives a holomorphic contraction. At \(t=1/1024\) the series
tails are below \(2^{-32}\), including a factor 52 even for the
divided mode. The tangent tails have a further factor of 256.

The step numerator is .42. To check every terminal test occurs
before \(b=32\), put \(y=\max(0,-r_c)\) at the preceding step,
where \(r_c\) is the interval center. A step starts only if the
upper bound on \(r\) exceeds \(-4\) and the radii of \(r,G\) are
at most \(3,.4\). Thus \(0\le y<7.01\) and \(r\ge-y-3\). For
any match \(G_c\ge-.4\), hence the step takes at most
\(.421/(.839+.599y)\), allowing for rounding. Since
\(r_s\ge-2-r^2/2\), reaching \(-32\) requires at least
\[
 \int_{y+3}^{32}\frac{2\,dz}{4+z^2}
 \ge X-X^3/3-1/16 > \frac{.421}{.839+.599y},\qquad X=2/(y+3).
\]
The first inequality is the alternating arctangent bound.
The second is checked on 7,010 intervals of width .001, bounding
both decreasing functions by their endpoint values.

## 4. From the local test to the fiber

By (2), at every non-affine match in our band the derivative of
\(F\) is nonzero in a direction annihilating \(K\) in at least
one presentation. Thus the implicit solution surface is smooth there
and angular projection is a submersion. The [analytic reverse
jet](../../../UNIFORM_SHOT.md#3-the-shooting-function) identifies
the germs at the two presentations while keeping \(K\) fixed. This
transfers submersion even if the other presentation did not pass a
test. At either affine mark, the [local bifurcation chart and tilt
calculation](../../../COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
give coordinates \(K,\lambda\) on the completed surface.

The preimage of a closed positive subinterval is
[compact](../../../COMPACTNESS.md). Lift the unit vector in the
\(K\) coordinate to the surface, tangent to the affine marks there,
using a partition of unity. The flow transports the marked fiber
from the overlap with the [upper disk](../../../ONE_WIDE.md) to
every lower level in the original band. For every \(1/256\le K<K_1\)
the two open arcs therefore exhaust the solutions. This proves the
table in this band and combines with the previous results above \(K_1\).

In particular each arc has exactly one reflection-fixed member.
Indeed the involution preserves each sign and swaps the two affine
ends. The induced map of the closed interval is strictly decreasing,
so it has a unique fixed point. Thus there are exactly two even
profiles among the non-affine solutions at each of these levels,
one of each sign. The quotient by axis reversal is a half-open
interval for each sign. This argument leaves open whether additional
asymmetric profiles have equal inward slopes.

## 5. Extending only the positive arc

For \(L\le K\le1/256\), choose the end by (1) as before.
At either end of a positive profile \(\lambda<0\).
In the [input variables](../zero_divided.md#orientation-and-compact-slices)
this forces \(p>g,\ D<2p\). Since \(g^2p\le1/8\), we obtain
\(g<1/2,\ q<2/3\). The \(64\times86\) initial squares with
\(0\le128g\le64,\ 0\le128q\le86\) therefore suffice. The
[extra sweep](verify_positive.py) uses the same tilted cover
and derivative test, with an additional rejection when the
lower bound on \(\lambda\) is nonnegative. The step numerator
is .34 if the initial center \(g_0<1/16\) and .42 otherwise,
so the earlier step bound continues to apply.

As in §4, adjoin both affine marks now to the positive side alone.
The completed side is compact on this band and smooth with
boundary since the marks have local coordinates \(K,\lambda\)
with \(\lambda\le0\). Transport the closed interval with both
marked endpoints at \(1/256\) to each lower level. Together
with the [negative arc](negative.md) this proves the same
circle and two-arc description down to \(L\).

## 6. Reproduction and scope

The recorded intervals use the following inclusive endpoints.

| \(K\) interval | Initial boxes | Terminal boxes | Strict tangent tests | Largest depth |
|---|---:|---:|---:|---:|
| [\(3/128\) to .038472](upper.txt) | 917,504 | 3,484,210 | 330,735 | 27 |
| [\(1/64\) to \(3/128\)](middle.txt) | 917,504 | 3,365,187 | 240,572 | 19 |
| [\(1/128\) to \(1/64\)](lower.txt) | 917,504 | 5,326,601 | 550,008 | 24 |
| [\(1/256\) to \(1/128\)](eighth.txt) | 917,504 | 6,781,476 | 1,060,035 | 28 |
| [\(1/1024\) to \(1/256\), positive](positive.txt) | 308,224 | 7,575,418 | 1,083,236 | 28 |

Every record prints the endpoints for \(128g,128q\), initial box
count, number of splits, five terminal counts (input bound, escape,
node or orientation, cap, tangent), maximum depth and number of
sampled states. The upper .038472 is parsed in binary64 and
strictly exceeds \(L'_1\). The first four bands cover 16,384 squares
each. The positive extension covers 5,504 squares. The cover
proves that every candidate match has a
presentation passing the derivative test. A box passing that test
need not contain a root.

At the problem root use Python 3, SymPy and clang++ with assertions
enabled. The [two-sign driver](verify_one.py) and its [positive](verify_positive.py)
and [negative](verify_negative.py) supplements check rational bounds
and coverage, compile with strict arithmetic and compare all subdivisions.
The [negative record](negative.txt) covers the remaining negative-sign
levels below \(1/256\) in a single sweep detailed in [its proof](negative.md).

~~~sh
python3 -B research/detached/positive_orders/verify_one.py --jobs 8
python3 -B research/detached/positive_orders/verify_positive.py --jobs 8
python3 -B research/detached/positive_orders/verify_negative.py --jobs 8
~~~

For a quick check of constants and saved subdivisions alone, use

~~~sh
python3 -B research/detached/positive_orders/verify_one.py --records-only
python3 -B research/detached/positive_orders/verify_positive.py --records-only
python3 -B research/detached/positive_orders/verify_negative.py --records-only
~~~

This quick check does not run the integrations. The recorded counts
can be sensitive to compiler and platform because the numerical
preconditioner chooses a tilting direction for each square.
Any discrepancy is flagged for inspection. The proof relies on the
analytic and interval lemmas cited above and has no Lean replay.
For the last positive levels run both commands below. Each also
supports the records-only option. The [two-ended proof](sections.md)
gives the coverage and explains why no lower numerical cutoff is
needed. The [earlier small-level theorem](../../../CONNECTED_SHOTS.md)
gives an independent check near zero of unspecified width.

~~~sh
python3 -B research/detached/positive_orders/next_verify.py --jobs 8
python3 -B research/detached/positive_orders/verify_sections.py --jobs 8
~~~
