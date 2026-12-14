# A weighted phase test for the C–C problem at order four

Consider the C–C limiting problem at zero angular constant.
Write \(\lambda_i\) for the value of \(L=P/G\) at endpoint
\(i=L,R\). At order four the two inward signs are opposite,
with \(\lambda_+<1<\lambda_-\) in the notation labeling
values by inward sign. Define
\[
       f=\min(\lambda_+,1/\lambda_-).
\]
An endpoint is called minimizing if it gives this value.
The two endpoints can tie.

**Theorem.** At every C–C match of order four, a minimizing
endpoint gives a regular shooting coordinate. This holds at both
ends in a tie. The ordered locus for either choice of left sign
is one smooth line of transverse matches. On it \(f\) tends to
zero at both ends and attains its maximum \(f_*\) at exactly one
match. That match satisfies \(\lambda_+\lambda_-=1\). Each
\(0<f<f_*\) occurs exactly twice on the line.

At every sufficiently small **positive** \(K\), the order-four
locus including its two resonances is one circle. There is one
open interval per sign after the resonances are removed, and
reflection exchanges signs. Projection to \(K\) on the additional
sheet is regular in this strip. A detached order-four component
would have to be compact in the positive non-affine locus.

The proof uses interval arithmetic outside Lean. It gives an
existential angular cutoff and does not rule out compact components
in the positive interior.

## 1. The choice of endpoint

Choose a minimizing endpoint as the left endpoint. For
\(f\le1/4\), use [the first interval](CONNECTED_SHOTS.md)
when the chosen sign is positive, or
[the second interval](CC_SECOND_EDGE.md) when negative. Both
give regularity in \((\lambda_L,K)\) on the matched surface
through zero. In the remainder both endpoint values are in
\([1/4,4]\), and the [uniform bound](CC_MIDDLE_BOUNDS.md)
gives the following bounds used by the code, with slack in
the upper bound on \(L\).
\[
                  1/8\le L\le8,\qquad G\le15/16 .
\]
Consider the two orientations separately. Use unit inward slope,
initial jets \(p_0,D\) as in [the C–C construction](DETACHED_CONNECTIVITY.md#1-the-c-c-zero-set),
and the following two rectangles. The pair numbers match
[the axis series](verify_tail_faces.cpp).

| Pair | Left sign | \(p_0,D\) | Jet range | \(f\) | Right condition |
|---|---|---|---|---|---|
| 4 | positive | \(r,r\theta\) | \(0\le r\le8,\ 1/2\le\theta\le2\) | \(\theta/2\) | \(1<\lambda_R\le1/f\) |
| 5 | negative | \(r\theta,r\) | \(0\le r\le64,\ 1/8\le\theta\le1/2\) | \(2\theta\) | \(f\le\lambda_R<1\) |

These ranges follow from \(3p_0/16+D/48\le1\) and
\(\lambda_L=D/(2p_0)\). Conclusions apply to \(r>0,f<1\).
The derivative to test is the radial one \(\partial_r\) at
fixed \(\theta\). This is a positive multiple of
\(\partial_{p_0}\) at fixed \(\lambda_L\) in each row.

Use the [proper-time variables](CC_ORDER_TWO.md#3-a-finite-bound-near-the-affine-double-end)
\[
 \begin{aligned}
   dt&=\sqrt{2/Q}\,dx,\qquad R=Q_x/(2\sqrt{2Q}),\qquad
   p=(\log(G^3L))_t,\qquad H=(\log L)_t,\\
   X&=2R-p-H/2,\qquad A=p+H/2,\qquad Z=L-1+2RH+H^2/2 .
 \end{aligned}
\]
The signs of \(H,A,Z\) are the signs of
\(d=Q(\log L)_x/2\), \((G\sqrt L)_x\), \((L^{-1/2})_{xx}\),
respectively. By [interlacing](SIMPLE_ENDS.md) the initial sign
of \(H\) is the left sign and it changes four times.
Count strict alternating samples of \(H\), starting with the
sign opposite to the initial one. Five are impossible. After
four samples the profile has passed its last interior zero of
\(H\).

* In pair 4 the final segment has \(H>0,Z<0,A<0\) and
  \(L\) increases to \(\lambda_R\le1/f\). Indeed \(G\sqrt L\)
  is convex there and has a negative derivative at the right axis.
* In pair 5 the final segment has \(H<0,Z>0,A<0\) and
  \(L\) decreases to \(\lambda_R\ge f\). The sign of \(A\)
  follows by the [outer convexity argument](CC_ORDER_THREE_POSITIVE.md#1-outer-extrema)
  at the right axis. It only requires the outer interval and
  \(\lambda_R\ge1/4\).

At \(R<-1\) the [terminal gap estimate](CC_ORDER_TWO.md#2-ordered-sign-changes)
gives, with \(B=-R-\sqrt{R^2-1}\),
\[
                   -7B/8\le H\le7B.
\]
After four sign changes in pair 4, the upper bound improves to
\(H\le(1/f-1)B\). Independently of the count, let \(y=1-B^2\).
Since \(u=-R\) has \(u_t\ge u^2-1\), the
[terminal integral](CC_ORDER_THREE_POSITIVE.md#3-the-second-orientation-and-transversality)
gives \(\int_t^{t_R} B\,dt\le-\log y\). Consequently
\[
    f L y\le1 \quad\text{in pair 4},\qquad
    L\ge f y^7 \quad\text{in pair 5}.
\]
For the first inequality, integrating \(H\ge-B\) gives
\(\lambda_R\ge Ly\). For the second, \(H\le7B\) gives
\(\lambda_R\le L/y^7\). In the code, `minimum` is a lower
bound for \(f\) over the starting box. Substituting it in all
these necessary conditions weakens them, as required.

## 2. Accumulating oscillation at variable rates

As in [the order-three time estimate](CC_ORDER_THREE.md#2-a-sharper-time-bound-near-the-double-end),
\[
   h_{tt}+\Omega^2h=0,\qquad h=Q^{1/4}H,\qquad
   \Omega^2=L+(3G-1)/4-3R^2/4.
\]
The oscillator is nontrivial since \(\lambda_L\ne1\). Put
\(\omega=22/25\). A continuous lift of the angle of
\((h_t,\omega h)\) has derivative at least
\(\min(\omega,\Omega^2/\omega)\). Three tests give lower
bounds for this derivative on an entire quarter step. Each
requires at the start
\[
                       |a|,|H|\le1/128,\qquad a=L-1 .
\]

| Starting conditions | Lower bound for the rate | Integer increment |
|---|---:|---:|
| \(\lvert R\rvert\le27/50,\ \lvert p\rvert\le1/16\) | 0.88 | 88 |
| \(-1/2\le R\le-1/8,\ 0<p<3/8\) | 0.75 | 75 |
| \(-2/5\le R\le1/4\) | 0.45 | 45 |

The first row is exactly the order-three estimate. For the
second row, throughout the step use
\[
              -5/8\le R\le0,\quad -1/10\le p\le3/8,
              \qquad |a|,|H|\le1/64 .
\]
With \(T=(p^2+pH+H^2)/3\), bound the equations
\[
   R_t=1/4-R^2+Rp-a/4-T/2,\quad p_t=Rp-T,\quad
   a_t=(1+a)H,\quad H_t=-a-RH
\]
on this box. Multiplying the bounds by \(1/4\) keeps each
variable strictly inside the proposed bounds, except that the
upper face \(p=3/8\) is handled directly by \(p_t<0\) there.
The energy formula \(6G=3-a+4Rp-2T\) gives the stated frequency
bound. For the third row use \(-1/2-R^2\le R_t\le1\) to
keep \(|R|\le13/20\), then \(|a|,|H|\le1/64\) as before.
Use \(G>0\) for the frequency bound. The
[rational checks](cc_order_four.py) verify the box increments
and all three rate inequalities. On a matching trajectory a
simple endpoint cannot intervene since \((\log\sqrt Q)_t=R\)
stays bounded over the step.

For consecutive qualifying quarter steps, sum the last column
and restart from zero on any other step. A sum of at least
6300 would force angular increase at least \(6300/400>5\pi\).
There would be five interior zeros, a contradiction. The
last quarter step counts as soon as its initial conditions
are verified.

## 3. Matching and topology

The [interval driver](cc_order_four.cpp) uses the same
series as the [positive order-three proof](CC_ORDER_THREE_POSITIVE.md#4-coverage-and-common-tests)
for pair 4 and [the second interval](CC_SECOND_EDGE.md) for
pair 5. The upper angular bound of pair 5 is now \(1/2\).
All angular midpoints exceed 0.12, so the proper-time variable
is \(L-1\) in both charts. Both use the actual interval
majorants on each initial box. The driver propagates the reference
state and its radial tangent. It applies the tests of §§1–2,
the jet bound and [the earlier exclusions](SIMPLE_RAYS.md#3-earlier-exclusions).
When \(X>3\) it transfers the state and tangent to the unchanged
[terminal tests](SIMPLE_RAYS.md), including any transfers to the six
gates certified by [the first interval replay](connected_shots_replay.txt).
A flow split retains the same sign and phase history in each
child. An inconclusive attempt requires subdivision of the initial
box with both children passing.

Thus on a matching shot the radial tangent cannot satisfy
the terminal linearized condition. By
[the C–C local construction](DETACHED_CONNECTIVITY.md#1-the-c-c-zero-set),
\((\lambda_L,K)\) are regular coordinates through the match at
zero in the chosen orientation. Both orientations are covered
in a tie.

The [boundary topology theorem](DETACHED_CONNECTIVITY.md) now
gives one smooth line and at most finitely many compact circles.
The function \(f\) has no local minimum. Indeed each minimizing
coordinate would have a local minimum there and has nonzero
derivative. This excludes every circle. The two ends of the
line give \(f\to0\) by the two end descriptions, with
\(\lambda_+\to0\) at one end and \(1/\lambda_-\to0\) at the other. Thus \(f\)
has a unique maximum. Two maximizers would force a local
minimum between them. The maximum requires a tie since otherwise
\(f\) is locally a regular coordinate. Absence of local minima
and the endpoint limits also force strict monotonicity on each
side of the maximum. This proves the multiplicity statement for
\(f\).

The [compact-segment continuation](CC_ORDER_THREE_POSITIVE.md#5-from-local-coordinates-to-a-single-line)
along this line gives attachment at fixed nearby positive levels
by continuing into either end chart. Apply
[the order-two exhaustion](CC_ORDER_TWO.md#5-connectivity-and-the-fixed-level-count)
at order four. The exceptional \(L=0\) sectors are absent, and
the large-ratio, A–C and B–C arguments apply at this order as
well. This gives the claimed small-level circle, reflection and
compactness consequences.

## 4. Replay and arithmetic assumptions

Run the commands below from this directory. The final command
requires SymPy and audits the replay log beside the script. To
audit a fresh run, save its standard output to
`cc_order_four_replay.txt` first.

~~~sh
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread cc_order_four.cpp -o /tmp/cc-four
/tmp/cc-four
python3 -B cc_order_four.py
~~~

Use assertions, IEEE binary64 with nearest rounding, correctly
rounded square root and gradual underflow, without reassociation,
excess precision or contraction. The
[finite-cap arithmetic proof](SIMPLE_RAYS.md#7-arithmetic-and-replay)
covers both passes. Exact angular intervals are
\([i/128,(i+1)/128]\) for pair 4 and \([i/512,(i+1)/512]\)
for pair 5, with \(64\le i<256\). The code checks the endpoints
and exact bisections. The six workers have independent boxes.
The Sturm thresholds 0.53999 and 0.3999 are strictly inside
\(27/50\) and \(2/5\), respectively. The other non-dyadic
comparisons use the margins of the shared implementation.

Each row of [the replay output](cc_order_four_replay.txt)
contains the result, pair, angular sector, number of boxes
visited, number propagated, Sturm exclusions and trial steps.
The order of the rows depends on worker scheduling. Both the
verifier and the audit require every sector of both pairs to
pass. The audit checks the exact inequalities of §2, the terminal
primitive used in §1, source hashes and recorded totals for
both this pass and the middle rectangle. The audit reads the
saved logs. To reproduce the interval integrations themselves,
run the C++ programs. This result uses the
separate replays in [the middle bounds](CC_MIDDLE_BOUNDS.md),
[the first interval](CONNECTED_SHOTS.md) and
[the second interval](CC_SECOND_EDGE.md).

On 12 December 2026 the strict replay exited 0 on arm64 with
Apple Clang 21.0.0. The symbolic checks and replay audit passed.

| Pair | Sectors | Boxes visited | Propagated | Sturm exclusions | Trial steps |
|---|---:|---:|---:|---:|---:|
| 4 | 192 | 1,655,282 | 827,161 | 30 | 312,688,417 |
| 5 | 192 | 1,105,650 | 551,577 | 21 | 224,757,760 |

The checked interval sources have the following SHA-256 digests.

~~~text
eb6c39ef0f4cd3cf79dc9d9e65191df9f73219078ff29eb6518b910baadc0275  cc_order_four.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~
