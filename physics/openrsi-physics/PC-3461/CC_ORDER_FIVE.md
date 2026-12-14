# Order five by shearing the initial jets

At zero angular constant, take a non-affine two-ended C–C
profile of order five. Order counts the interior zeros of
\(W=G_{xxx}/G\). The two endpoints have the same inward sign.
Write \(\lambda_L,\lambda_R\) for their values of \(L=P/G\), and
define
\[
 f=\begin{cases}
       \min(\lambda_L,\lambda_R),&\text{positive sign},\\
       \min(1/\lambda_L,1/\lambda_R),&\text{negative sign}.
    \end{cases}
\]

**Theorem.** At every such C–C match, an endpoint attaining
\(f\) gives a regular shooting coordinate. In a tie this holds
at either endpoint. The solutions with ordered axes form one
smooth line per sign. The function \(f\) attains a unique
maximum on each line, at the unique reflection-symmetric match.
It takes each strictly intermediate value between zero and this
maximum exactly twice.

At every sufficiently small **positive** angular constant
\(K\), the order-five space with its two resonances is one
circle. Removing the resonances gives one open interval per
sign, each with exactly one reflection-fixed profile. Projection
to \(K\) on the additional sheet is regular throughout this
strip. Every detached order-five component would be compact in
the positive non-affine locus.

This proof uses interval arithmetic outside Lean. It leaves the
size of the strip existential and does not exclude compact
components away from zero.

## 1. The last zero and the terminal tests

Orient the profile from an endpoint giving \(f\). The
[first interval](CONNECTED_SHOTS.md) for positive sign and
[second interval](CC_SECOND_EDGE.md) for negative sign give
regularity of the chosen coordinate for \(f\le1/4\). For
\(f\ge1/4\), [interlacing](SIMPLE_ENDS.md) and the
[all-order comparison](CC_MIDDLE_BOUNDS.md) give
\[
             1/4\le\lambda_L,\lambda_R\le4,\qquad
             1/8\le L\le4,\qquad G\le15/16.
\]
Use the same variables as in [the order-four argument](CC_ORDER_FOUR.md).
With proper time \(dt=\sqrt{2/Q}\,dx\), they are
\[
 \begin{aligned}
   R&=Q_x/(2\sqrt{2Q}),& p&=(\log(G^3L))_t,& H&=(\log L)_t,\\
   A&=p+H/2,& Z&=L-1+2RH+H^2/2,& X&=2R-p-H/2.
 \end{aligned}
\]
The signs of \(A,Z\) are those of \((G\sqrt L)_x\)
and \((L^{-1/2})_{xx}\), respectively. The five interior
zeros of \(H\) are simple, and \(H\) starts with the left
sign. Count strict alternating samples starting with the opposite
sign. Six samples are impossible. After five, the trajectory
has passed the last zero.

| Left sign | Pair | Right endpoint | Conditions after five samples |
|---|---|---|---|
| Positive | 4 | \(f\le\lambda_R<1\) | \(A<0, Z>0, L\ge f\) |
| Negative | 5 | \(1<\lambda_R\le1/f\) | \(A<0, Z<0, L f\le1\) |

The signs of \(Z\) follow from interlacing. In pair 4 the
[outer-interval argument](CC_ORDER_THREE_POSITIVE.md#1-outer-extrema)
at the right axis gives \(A<0\) up to and including the first
zero of \(H\) seen from that end. It only uses the last interval
and \(\lambda_R\ge1/4\). In pair 5 the analogous assertion
follows immediately since \(G\sqrt L\) is convex there and
has negative derivative at the right axis. Finally \(L\)
decreases to \(\lambda_R\) in pair 4 and increases to it in
pair 5.

In particular at the fifth zero in **both** pairs one has
\(p=A<0\). Since
\[
       (p/\sqrt Q)_t=-(p^2+pH+H^2)/(3\sqrt Q)\le0 ,
\]
a cut with \(p>0\) must still precede that zero. This makes
it possible to use an oscillation test up to the fifth zero
even at arbitrarily small angular amplitude.

For \(R<-1\), let \(B=-R-\sqrt{R^2-1}\), \(y=1-B^2\).
The [terminal gap bound](CC_ORDER_TWO.md#2-ordered-sign-changes)
gives \(-7B/8\le H\le3B\) in both pairs. After five samples
in pair 5 the upper bound improves to \((1/f-1)B\).
Since the remaining integral of \(B\) in proper time is at most
\(-\log y\) by the [terminal primitive](CC_ORDER_THREE_POSITIVE.md#3-the-second-orientation-and-transversality),
one obtains two further conditions without any count of samples,
\[
           L\ge f y^3\quad\text{in pair 4},\qquad
           L f y\le1\quad\text{in pair 5}.
\]
The first follows from \(H\le3B\), the second from \(H\ge-B\).
The driver uses a lower bound on \(f\) over the entire starting
box in each of these necessary conditions.

## 2. Oscillation before the last zero

Use the [three phase increments of order four](CC_ORDER_FOUR.md#2-accumulating-oscillation-at-variable-rates).
In detail \(h=Q^{1/4}H\) is a nontrivial oscillator since
\(\lambda_L\ne1\), and the angle of \((h_t,(22/25)h)\)
increases on each qualifying quarter step by at least the integer
increment divided by 400. The increments are 88, 75 or 45,
depending on the bounds at the start of the step. Sum them on
consecutive qualifying steps, resetting the sum to zero on any
other step.

* A sum of at least 7550 forces an increase greater than
  \(6\pi\), which would give six interior zeros. The current
  step may be included because the initial conditions alone
  certify the entire next quarter step.
* At a cut with \(p>0\), a sum of at least 6390 already gives
  a contradiction. Discard the increment for the step **starting**
  at this cut. The completed steps have sum at least
  \(6390-88=6302>400\cdot5\pi\), giving at least five zeros
  before this cut, contrary to §1.

No sign is inferred from any sample containing zero. In
particular the second test needs a strictly positive lower bound
on \(p\).

## 3. A shear preserving the radial derivative

With unit inward slope write \(p_0,D\) for the two jets
\(G_x(0),G_{xx}(0)+2G_x(0)\) in inward volume distance.
Here \(p_0\) is distinct from the velocity \(p\). The
[order-four jet rectangles](CC_ORDER_FOUR.md#1-the-choice-of-endpoint)
apply unchanged, with the new right-end conditions of §1.

| Pair | \((p_0,D)\) | \(r\) | \(\theta\) | \(f\) |
|---|---|---|---|---|
| 4 | \((r,r\theta)\) | \([0,8]\) | \([1/2,2]\) | \(\theta/2\) |
| 5 | \((r\theta,r)\) | \([0,64]\) | \([1/8,1/2]\) | \(2\theta\) |

The ranges follow from \(3p_0/16+D/48\le1\) and
\(\lambda_L=D/(2p_0)\). Only \(r>0,f<1\) are needed.
For each angular interval with center \(\theta_0\) and
half-width at most \(1/256\), choose any fixed
\(\sigma\in[-8,8]\). Cover the center of the radial range by
\[
   r=u+\sigma(\theta-\theta_0),\qquad
                       1/8\le u\le9/8 .
\]
The shift has absolute value at most \(1/32\). Thus all these
jets have \(3/32\le r\le37/32\), and for every angle the
sheared interval covers \([5/32,35/32]\). In an ordinary
cover of the full rectangle it therefore suffices to skip
boxes lying strictly between 0.16 and 1.075 in \(r\). This
gives overlapping coverage at both edges.

The [driver](cc_order_five.cpp) selects \(\sigma\) from a
numerical estimate of the variation in \(r\) along a long
shot. This reduces the growth of the angular interval near
the unstable direction. The estimate uses Runge–Kutta integration
and bisection solely to choose a direction. Its only relevant
property is the asserted magnitude bound on the chosen slope.
Coverage and the proof apply even if this estimate is inaccurate.

In the sheared coordinates the axis map is evaluated with the
same [verified series](verify_tail_faces.cpp) and the same
interval majorants on the actual jet ranges. For a subbox in
\((u,\theta)\), the center is evaluated with interval rounding
of the shift. The first derivatives of \((r,\theta)\)
with respect to \((u,\theta)\) are the columns
\((1,0)\) and \((\sigma,1)\), with zero mixed derivative.
The inputs to the series use exactly these columns. The
weighted coefficient norm and tail checks accept these inputs
directly, since the derivative algebra and its product bounds
are unchanged. The mean-value enclosure then uses the two
derivative columns on the box, multiplied by the corresponding
half-widths, plus the interval error at the center. This is
the same construction as in the
[finite-cap verifier](SIMPLE_RAYS.md#7-arithmetic-and-replay).
In particular the propagated first derivative is precisely
\(\partial_u=\partial_r\) at fixed \(\theta\). This is a
positive multiple of \(\partial_{p_0}\) at fixed
\(\lambda_L\) in either pair. Neither the choice of shear nor
a varying crossing time needs to be differentiated.

## 4. Counting the matches and continuing to positive levels

The driver tests every starting box using the jet bound, the
middle-rectangle inequalities, [earlier exclusions](SIMPLE_RAYS.md#3-earlier-exclusions)
and §§1–2. At \(X>3\) it transfers the state and the radial
tangent to the unchanged terminal tests including any transfers
to the six gates of [the first interval replay](connected_shots_replay.txt).
A flow split retains both the sign and the phase history in
each child. An inconclusive attempt requires both initial
subboxes to pass. Thus every actual matching shot has a
nonzero radial derivative of the matching residual. By
[the local C–C construction](DETACHED_CONNECTIVITY.md#1-the-cc-zero-set)
the minimizing coordinate and \(K\) give smooth coordinates
through the boundary at zero.

For each sign the [C–C topology theorem](DETACHED_CONNECTIVITY.md)
now gives one smooth line and at most finitely many compact
circles. A local minimum of \(f\) would force a local minimum
of each endpoint coordinate attaining \(f\), contradicting its
being regular. Thus there are no compact circles. At both ends
of the line \(f\to0\), by the type-1 end description for
positive sign and type-2 for negative sign. As in the
[order-four count](CC_ORDER_FOUR.md#3-matching-and-topology),
\(f\) has a unique maximum and is strictly monotone on each
side of it. Reflection interchanges the ends of this line and
preserves \(f\), so it fixes that maximum and no other point.

Connect any given C–C match along a compact segment of this
line to the outer chart with \(f<1/4\). The
[finite chart continuation](CC_ORDER_THREE_POSITIVE.md#5-from-local-coordinates-to-a-single-line)
lifts it to nearby positive levels at fixed \(K\), proving
attachment and regularity of projection there. The
[small-level exhaustion](CC_ORDER_THREE.md#4-consequences)
now applies to each sign at order five. Exceptional limits
with \(L=0\) are absent, and the large-ratio and other
two-end charts carry over unchanged. The result is a single
open interval per sign, with the two resonances as ends.
Each interval has its ends exchanged by reflection, so has
one fixed point. The same exhaustion and compactness argument
gives the claimed restriction on detached components.

## 5. Replay

~~~sh
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread cc_order_five.cpp -o /tmp/cc-five
/tmp/cc-five
python3 -B cc_order_five.py
~~~

The last command uses SymPy and audits the stored
[replay output](cc_order_five_replay.txt). Use assertions,
IEEE binary64 with nearest rounding, correctly rounded square
root and gradual underflow, without reassociation, excess
precision or contraction. The common arithmetic assumptions
are those of the [finite-cap proof](SIMPLE_RAYS.md#7-arithmetic-and-replay).
The starting angular intervals are \([i/d,(i+1)/d]\) for
\(64\le i<256\), with \(d=128\) in pair 4 and \(d=512\)
in pair 5. Initial endpoints and dyadic bisections are checked
exactly. The finite slope is treated as the exact binary64
number selected by the pilot. The coverage margins and phase
bounds are [checked with rational arithmetic](cc_order_five.py).
All six workers have independent boxes. Each row records the
verdict, pair, angular index, boxes visited, propagated boxes,
phase exclusions and trial steps. Scheduling can change row
order. The test requires all 384 rows to pass.

The order-five calculation uses the independent certificates in
[the first interval](CONNECTED_SHOTS.md), [the second interval](CC_SECOND_EDGE.md)
and [the uniform middle bounds](CC_MIDDLE_BOUNDS.md).
The checked sources have the following SHA-256 digests.

~~~text
c00b0316b7aacbfcaf534a4483df56d858afaaf2e8ee78d17e435605045841c0  cc_order_five.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~

On 12 December 2026 the strict replay exited 0 on arm64 with
Apple Clang 21.0.0. The symbolic checks and replay audit passed.

| Pair | Sectors | Boxes visited | Propagated | Phase exclusions | Trial steps |
|---|---:|---:|---:|---:|---:|
| 4 | 192 | 742,036 | 370,058 | 20 | 133,981,363 |
| 5 | 192 | 857,312 | 427,113 | 18 | 127,027,834 |
