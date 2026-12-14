# Uniform bounds on the middle C–C rectangle

Consider any non-affine C–C match at \(K=0\) with endpoint values
\(1/4\le\lambda_L,\lambda_R\le4\) of \(L=P/G\). **At every
nodal order**, throughout the entire profile,
\[
                     1/8\le L\le4,\qquad G\le15/16 .
\]
In the interior one also has the strict inequality
\(L+2H^2/3<4\), where \(H\) is the proper-time velocity
of \(\log L\). This upper bound has a separate analytic proof
whenever both endpoint values are at most 4, even if one or both
are below \(1/4\).

The theorem excludes approaches to the exterior equilibrium
\(L=0\) in this rectangle. It imposes no bound on proper time or
the number of oscillations. Together with the two
[outer](CONNECTED_SHOTS.md) [charts](CC_SECOND_EDGE.md), it
covers every possible nontransverse C–C solution and every compact
C–C component. It does not settle transversality in the rectangle.

The lower bound combines two forward-invariant estimates with a finite
interval calculation outside Lean. For each interior point, the
argument chooses whichever of the two endpoints has a nonnegative
incoming logarithmic velocity at that point.

## 1. Equations and orientation

Use proper time \(dt=\sqrt{2/Q}\,dx\), \(q=\sqrt Q\) and write
\[
   R=Q_x/(2\sqrt{2Q}),\quad H=(\log L)_t,\quad
   p=(\log(G^3L))_t,\quad Z=(p^2+pH+H^2)/3 .
\]
Here \(p\) is a velocity. Denote the first left axis jet by \(p_0\)
to distinguish it. From the [proper-time equations](CC_ORDER_TWO.md#3-a-finite-bound-near-the-affine-double-end)
we have
\[
 \begin{aligned}
 q_t&=Rq,& p_t&=Rp-Z,& H_t&=1-L-RH,\\
 R_t&=1/4-R^2+Rp-(L-1)/4-Z/2=(3G-1)/2-R^2,\\
 6G&=4-L+4Rp-2Z,& X&=2R-p-H/2 .
 \end{aligned}
\]
Use \(0<G<1\) and the [earlier necessary conditions](SIMPLE_RAYS.md#3-earlier-exclusions)
\[
    8G^3 L\le1 \quad(p>0),\qquad
    (4R+X)R\le9/2 \quad(R<-1).
\]
Since \((p/q)_t=-Z/q\le0\), a choice of orientation with
\(p\ge0\) at a given point also gives \(p\ge0\) up to that
point. Such a choice always exists since reflection negates \(p\).
It suffices to cover the part with \(p\ge0\) from either endpoint.

### An analytic bound on the upper excursions

Define
\[
    D=2R-H/3,\qquad
    F=L^{1/3}(4-L-2H^2/3) .
\]
These quantities satisfy
\[
    F=L^{1/3}(6G+2p^2/3-2pD),\qquad
    F_t=(2/3)L^{1/3}H^2 D .
\]
The first is the energy equation and the second follows by
differentiation. At any interior point where \(F\le0\), one must
have \(pD>0\). Thus in a neighborhood of that point \(F\) is
strictly increasing if \(p>0\) there, and strictly decreasing
otherwise. Strict monotonicity follows because \(H\) cannot vanish
identically on any interval. Indeed the equations would force
\(L=1\), contradicting [non-affinity](SIMPLE_ENDS.md).

There can be no interior minimum where \(F\le0\), including a
zero minimum. At each axis \(H\to0\), so if \(\lambda_i\le4\)
at both axes, then \(F>0\) everywhere inside. This proves the
claimed strict bound.

More generally at **any** pair of positive C jets, the set
\(F\le0\) in the closed profile has at most two components,
each touching an endpoint. Neither can cross a zero of \(p\).
Such a zero exists since \(G^3L\) vanishes at both axes.
For example any excursion with \(L\ge4\) is confined to
one of those endpoint regions. In all cases
\[
             L\le\max(4,\lambda_L,\lambda_R),
\]
because \(v^{1/3}(4-v)\) decreases strictly on \([4,\infty)\)
and the minimum of \(F\), when nonpositive, occurs at an axis.

## 2. Two tests covering arbitrarily long segments

Define the angular energy
\[
        \mathcal E=H^2+2(L-1-\log L),\qquad
        \mathcal E_t=-2R H^2 .
\]
The following tests each imply \(3/4<L<13/10\) for the rest of
the segment with \(p\ge0\), starting at the test point itself.

1. \(R\ge1/4,\ p<1/2,\ |H|,|L-1|\le0.151\).
2. \(p\le0.0059,\ |H|,|L-1|\le1/16\).

Indeed for \(a=L-1\) one has
\[
    a^2/\max(1,L)\le2(a-\log(1+a))
                 \le a^2/\min(1,L)
\]
by integration. Energy below \(1/16\) implies the asserted
interval for \(L\) and \(|H|<1/4\). Test 1 starts with
\(\mathcal E<1/16\), and test 2 with \(\mathcal E+8p<1/16\).

When \(R\ge1/4\), the region \(\mathcal E<1/16, p<1/2\) is
preserved and \(R\) remains at least \(1/4\). To see this, the
energy is nonincreasing. In \(0\le R\le1/4\), \(0\le p\le1/2\)
at the stated energy the equation gives \(R_t>1/32\), excluding
a downward crossing. At \(p=1/2\) the product bound would give
\[
  1/2\le4Rp\le L-1+3(L^{-1/3}-1)+2Z<1/2 .
\]
For the strict inequality the function of \(L\) preceding \(2Z\)
is convex, bounded above by \(0.08\) at both interval endpoints,
and \(2Z\le 7/24\). This proves test 1.

For test 2, while \(R\le0\) and the energy is below \(1/16\),
the inequality at \(R<-1\) precludes this latter region since
\[
        (4R+X)R=6R^2-pR-RH/2\ge6R^2-|R|/8>9/2
                         \quad(R<-1).
\]
Thus \(-1\le R\le0\), so \(p\) is nonincreasing and
\[
   (\mathcal E+8p)_t=-2RH^2+8Rp-8Z\le0
\]
by \(Z\ge H^2/4\). In particular the energy cannot reach
\(1/16\) in this region. If \(R\) starts or arrives in
\([0,1/4]\), then \(R_t>1/32\) as long as \(p\le1/2\).
The crossing takes at most eight time units unless the segment
ends earlier. Throughout this crossing the energy is nonincreasing
and \(p\le0.0059\exp(2)<1/2\), since \(p_t\le p/4\).
Hence the region of test 1 takes over. This proves both tests.
The [rational checks](cc_middle_bounds.py) verify all numerical
margins here.

## 3. Bounds between the finite samples

Use unit inward slope and write \(y\) for inward volume distance.
Up to \(y=1/2\) we have \(Q\ge y(1-y)\) and \(Q_y\le1+4y\)
since \(Q_{yy}=6G-2\). Write \(d=Q(\log L)_y/2\). Then
\(d_y=1-L\) and \(d(0)=0\). Put \(\lambda=L(0)\).
As in [the central minimum calculation](CC_ORDER_THREE_POSITIVE.md#2-the-first-orientation-and-a-lower-bound-at-the-central-minimum),
\(d\le y\), hence \(L\le\lambda/(1-y)^2\). Substitution into
\(d_y\) gives \(d\ge y-\lambda y/(1-y)\).

When \(1/4\le\lambda\le1\) the cut is at \(1/32\le y\le1/4\),
giving \(1/8<L<8\) up to the cut by the same central minimum
calculation. When \(1\le\lambda\le4\), the last lower bound
on \(d\) is nonpositive, so integration gives
\[
    L(y)\ge\lambda(1-y)^{-2}\exp(-2\lambda y/(1-y)).
\]
For \(y\le1/4\), this is at least
\(\lambda\exp(-2\lambda/3)>1/8\) by checking \(\lambda=1,4\)
using log concavity. The upper bound is \(4(4/3)^2<8\).
There is one other possible cut at \(y=1/2\) for
\(1\le\lambda\le3/2\). The lower bound decreases in \(y\)
in this case, giving at least \(4\exp(-3)>1/8\), and the
upper bound is 6. At any starting cut \(R\le4\), hence also
afterward by \(R_t\le1-R^2\).

The interval verification requires at every advancing sample
\[
                 0.1399<L\le9/2,\qquad H\le2
\]
and advances at most \(1/4\) in proper time. Consider any
interior minimum of \(L\), oriented with \(p\ge0\) there.
If it lies between two samples, integrate the equation for \(H\)
backward from that minimum as in the central minimum calculation.
Were the minimum below \(1/8\), the preceding sampled value would
be below \(\exp(3/32)/8\le4/29<0.1399\). The cases before the
initial cut and after an analytic test were covered above.
A stop on \(p<0\) cannot occur up to this minimum. This proves
the global lower bound, also using the endpoint values.

For an independent weaker upper bound used in the order-four
computation, consider any point with \(p\ge0\) in a
step. At \(R\le0\) the equation for \(6G\) gives \(L\le4\).
Otherwise take the part from the last zero of \(R\) in the
step, or the whole part from the initial sample if there was
no such zero. At a zero of \(R\) one has \(L\le4, H\le5/2\).
Indeed if \(H\ge0\) then \(2H^2/3\le2Z<4\). From that
point onward \(R\ge0\), so the positive part of \(H\) has
upper derivative at most 1. If \((L_0,H_0)\) denotes the
applicable upper bounds \((4,5/2)\) or \((9/2,2)\), integration
therefore gives
\[
         L\le L_0\exp(H_0/4+1/32)<8.
\]
This proves the weaker bound of 8. At a maximum of \(G\), the equation
\((Q(\log G)_x)_x=2G-2+L\) now gives \(G\le15/16\).

## 4. Coverage and replay

The [driver](cc_middle_bounds.cpp) covers the same two rectangles
as [the order-two](CC_ORDER_TWO.md#4-exhausting-the-rectangle) and
[negative order-three](CC_ORDER_THREE.md#3-exhaustion) verifiers.
Pair 4 has \(p_0=r,D=r\theta\), \(0\le r\le8\),
\(1/2\le\theta\le2\). Pair 5 has \(D=r,p_0=r\theta\),
\(0\le r\le64\), \(1/8\le\theta\le1/2\). In both,
\(\lambda=D/(2p_0)\) and \(3p_0/16+D/48\le1\) justifies the
jet bound. The only change to the initial cut is to shorten
a possible half-unit cut in pair 5 to \(1/8\) when the lower
bound on \(\theta\) is less than 0.35. The degree 27 series
and all majorants are checked on that cut. A half-unit cut thus
requires \(\lambda\le3/2\). The verifier uses only the reference
state and the [earlier exclusions](SIMPLE_RAYS.md#3-earlier-exclusions),
including the terminal test named `quickP`. There is no nodal
test. A failure to establish sample bounds or any inconclusive
attempt requires subdivision and success of both children.

~~~sh
python3 -B cc_middle_bounds.py
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread cc_middle_bounds.cpp -o /tmp/cc-middle
/tmp/cc-middle
~~~

The first command uses SymPy. Use assertions, IEEE binary64 with nearest rounding, correctly
rounded square root and gradual underflow, without reassociation,
excess precision or contraction. The arithmetic bounds are those
of [the finite-cap proof](SIMPLE_RAYS.md#7-arithmetic-and-replay).
The 192 initial intervals of each pair are exact dyadic intervals
checked at both endpoints. The four workers have independent
boxes. Decimal comparison margins for the new inequalities are
checked by the Python script.

On 12 December 2026 the exact checks and the
[strict replay](cc_middle_replay.txt) passed on arm64 with
Apple Clang 21.0.0.

| Pair | Sectors | Boxes visited | Propagated | Energy stops | Trial steps |
|---|---:|---:|---:|---:|---:|
| 4 | 192 | 41,128 | 20,084 | 17,438 | 23,504,788 |
| 5 | 192 | 225,258 | 111,381 | 25,764 | 66,185,328 |

The checked sources have the following SHA-256 digests.

~~~text
47102d548fc7bc5c94b56686f4fecafd68127a5e63fc9c0ed6cbbb43b084bab1  cc_middle_bounds.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~
