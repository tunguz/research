# A corrected Prüfer angle for the C–C problem at order six

At zero angular constant consider an order-six C–C match with
ordered axes. Order counts the interior zeros of \(G_{xxx}/G\).
Write \(\lambda_\pm\) for the endpoint values of \(L=P/G\)
labeled by inward sign. By [interlacing](SIMPLE_ENDS.md) the two
signs are opposite, \(\lambda_+<1<\lambda_-\). Define
\[
                    f=\min(\lambda_+,1/\lambda_-).
\]

**Theorem.** For each left sign the C–C locus is a single smooth
line of transverse matches. Any endpoint realizing \(f\) gives
a regular coordinate at \(f\le7/8\). Throughout \(f\ge7/8\)
the coordinate \(1/\lambda_-\) is regular, whichever endpoint
is minimizing. This latter region, if nonempty, is a compact
interval or point, and \(1/\lambda_-\) is injective on it.
Every \(0<c\le7/8\) strictly below the maximum of \(f\)
occurs exactly twice.

For every sufficiently small **positive** angular level \(K\)
there is one order-six circle including the two resonances.
Removing the resonances leaves one open interval per sign.
Reflection exchanges the signs. Projection to \(K\) on the
additional sheet is regular in this strip. A detached order-six
component would have to be compact in the positive non-affine
locus.

This proof uses interval arithmetic outside Lean. It gives no
explicit size for the strip and leaves compact components at
positive levels unresolved.

[The extended all-order calculation](CC_ENERGY.md)
also proves the count at prescribed \(f\) through \(255/256\).
The [subsequent exclusion](CC_TWELVE_ZEROS.md) gives the full
count at prescribed \(f\) at order six.
The argument here uses the original \(7/8\) cutoff.

## 1. Reduction and terminal tests

For \(f\le7/8\) use the [all-order theorem](CC_MINIMUM.md).
Every compact component or nonregular point would be confined
to \(f>7/8\). It now suffices to find a **single** regular
coordinate in the entire remaining region. We can thus choose
the negative endpoint as the left endpoint, even when it does
not minimize. A compact component wholly in this region would
have a minimum of the chosen coordinate. The positive-left
case follows from reflection.

Assume now \(f\ge7/8\), so
\[
       1<\lambda_L\le8/7,\qquad 7/8\le\lambda_R<1 .
\]
The [middle bounds](CC_MIDDLE_BOUNDS.md) give \(1/8\le L\le4\)
and \(0<G\le15/16\). In unit inward slope take the left jets
\(p_0=G_x(0)\), \(D=G_{xx}(0)+2p_0\). From \(3p_0/16+D/48\le1\)
and \(\lambda_L=D/(2p_0)\) we get the covering rectangle
of pair 5,
\[
   (p_0,D)=(r\theta,r),\qquad 0\le r\le64,\qquad
   7/16\le\theta\le1/2,\qquad 1/\lambda_-=2\theta .
\]
Only \(r>0,\theta<1/2\) are needed.

In the proper time \(dt=\sqrt{2/Q}\,dx\) put
\[
 \begin{gathered}
 R=(\log\sqrt Q)_t,\quad p=(\log(G^3L))_t,\quad
 a=L-1,\quad H=(\log L)_t,\\
 A=p+H/2,\quad Z=a+2RH+H^2/2,\quad X=2R-A,\quad
 T=(p^2+pH+H^2)/3 .
 \end{gathered}
\]
The [proper-time equations](CC_MIDDLE_BOUNDS.md#1-equations-and-orientation)
are
\[
 R_t=(1-a)/4-R^2+Rp-T/2=(3G-1)/2-R^2,\quad
 p_t=Rp-T,\quad a_t=(1+a)H,\quad H_t=-a-RH .
\]

As in [order four](CC_ORDER_FOUR.md#1-the-choice-of-endpoint),
count alternating strict signs of \(H\), starting with a
positive sample since \(H\) starts negative. The six interior
zeros of \(H\) are simple. Seven alternating samples are
impossible. After six, the signs and bounds are
\[
               H<0,\qquad Z>0,\qquad A<0,\qquad L\ge7/8 .
\]
Indeed the sign of \(Z\) follows from interlacing, and \(L\)
decreases to \(\lambda_R\ge7/8\). The
[outer comparison](CC_ORDER_THREE_POSITIVE.md#1-outer-extrema)
at the right axis applies since \(\lambda_R\ge1/4\).
It gives \(A=3(\log(G\sqrt L))_t<0\) up to and including
the last zero as seen from the right. Thus \(p<0\)
at that zero. As \((p/\sqrt Q)_t=-T/\sqrt Q\le0\), **a sample
with \(p>0\) must precede the sixth zero**.

When \(R<-1\), set \(B=-R-\sqrt{R^2-1}\), \(y=1-B^2\).
The [terminal bounds](CC_MINIMUM.md#1-comparisons-independent-of-order)
give \(-7B/8\le H\le3B\) and \(L\ge(7/8)y^3\),
independent of the number of samples. In all these tests the
driver takes the constant lower bound \(7/8\) at the right
endpoint. In particular it never imposes
\(\lambda_R\ge1/\lambda_L\).

## 2. Correcting the angular increment

Let \(h=Q^{1/4}H\). Its
[oscillator equation](CC_ORDER_FOUR.md#2-accumulating-oscillation-at-variable-rates)
is
\[
     h_{tt}+(V+R_t/2)h=0,\qquad V=L-R^2/4.
\]
Since \(\lambda_L\ne1\) it is nontrivial. For \(\omega=24/25\)
take a continuous angle \(\phi=\arg(h_t+i\omega h)\).
The term \(R_t/2\) can have either sign and reduces the
elementary bound on \(\phi_t\) during part of a long passage.
With \(\Psi=\phi-R/(2\omega)\) it instead enters only the
coefficient of \(h_t^2\). In fact
\[
 \Psi_t=
 \frac{(\omega-R_t/(2\omega))h_t^2+(V/\omega)\omega^2h^2}
      {h_t^2+\omega^2h^2}
 \ \ge\ \min(\omega-R_t/(2\omega),V/\omega).
\]
Only an upper bound on \(R_t\) is needed, and returning to
\(\phi\) costs just an endpoint term for the whole passage.

Assume \(|a|,|H|\le1/256\) at the start of a step of length
at most \(1/4\). The table gives sufficient additional conditions,
a box for \(R\) throughout the step, and an integer \(j\)
such that \(\Psi_t\ge j/100\). All decimals designate rationals.
The binary64 thresholds in the code imply the stated starting
conditions.

| Starting \(R\) in \([A_0,B_0]\) | Starting \(p\) | Step \(R\) in \([C,D_0]\) | \(j\) |
|---|---|---|---:|
| \([-0.52,-0.493]\) | \([0,0.0251]\) | \([-0.54,-0.489]\) | 95 |
| \([-0.53,-0.47]\) | \([0,0.1001]\) | \([-0.58,-0.45]\) | 93 |
| \([-0.52,-0.42]\) | \([0,0.25]\) | \([-0.60,-0.39]\) | 90 |
| \([-0.50,-0.32]\) | \([0,0.625]\) | \([-0.70,-0.27]\) | 86 |
| \([-0.45,-0.10]\) | \(p\ge0\) | \([-0.75,-0.03]\) | 82 |
| \([-0.37,0.20]\) | any | \([-0.60,0.45]\) | 73 |

Here are the first-exit estimates. In all six boxes
\(|R|\le3/4\), so the equations for \(a,H\) keep both absolute
values below \(\delta=1/128\) throughout the step. In the first
five rows set \(\epsilon=1/500\). At \(p=-\epsilon\),
\[
     p_t\ge-\epsilon D_0-(\epsilon^2+\epsilon\delta+\delta^2)/3>0 .
\]
In each of the first four rows, \(p_t<0\) at the positive
upper face \(p=P\) specified in the second column. Therefore
\[
 \begin{aligned}
     R_t&\le (1+\delta)/4-D_0^2-C\epsilon,\\
     R_t&\ge (1-\delta)/4-C^2+CP-(P^2+P\delta+\delta^2)/6 .
 \end{aligned}
\]
Use the same upper bound in the fifth row and the lower
bound \(-1/2-C^2\) from \(G>0\) in the fifth and sixth.
In the last row the identity
\[
 R_t=(1-a)/4+R^2/2-RH/2-H^2/8-(p-3R+H/2)^2/6
\]
gives \(R_t\le(1+\delta)/4+0.6^2/2+0.6\delta/2\) with no
condition on \(p\). These derivative bounds over a quarter
step keep \(R\) strictly inside each proposed box. A simple
axis cannot intervene since \(R=(\log\sqrt Q)_t\) is bounded.
Substituting each upper bound and \(V\ge1-\delta-C^2/4\)
gives the last column. The [rational audit](cc_order_six.py)
checks all inequalities and the angle identity.

For consecutive qualifying steps add \(\lfloor4\Delta t\, j\rfloor\)
to a counter, restarting it at zero for an unqualified step.
Test the counter only after completing the counted steps. If
the counter reaches 7740 and the new sample satisfies \(p>0\)
and \(R\ge-0.621\), the initial \(R\le0.20\) gives
\[
             \Delta\phi\ge
             7740/400-0.821/(2\omega)>6\pi .
\]
There are then at least six zeros in the open segment by
continuity of \(\phi\), contrary to §1. This works even for
arbitrarily small nonzero angular amplitude.

## 3. Verification and topology

The [driver](cc_order_six.cpp) uses the same
[sheared jet construction](CC_ORDER_FIVE.md#3-a-shear-preserving-the-radial-derivative)
and certified [axis series](verify_tail_faces.cpp) as order
five. For each angular sector with center \(\theta_0\) the
pilot chooses a binary64 \(\sigma\) with \(|\sigma|\le8\).
Using \(r=u+\sigma(\theta-\theta_0)\), \(1/8\le u\le9/8\)
covers \(5/32\le r\le35/32\) for every angle. The ordinary
cover omits only boxes strictly between \(0.16\) and \(1.075\)
in the radial range covered by the shear, or boxes excluded
by the jet bound. The accuracy of the pilot is immaterial.
The propagated tangent is the derivative \(\partial_u=\partial_r\)
at fixed \(\theta\), a positive multiple of the derivative in
\(p_0\) at fixed \(\lambda_L\).

The sweep applies §§1–2, the middle bounds and the
[earlier exclusions](SIMPLE_RAYS.md#3-earlier-exclusions).
For \(X>3\) it transfers to the unchanged terminal tests,
including transfers to the six gates of the
[first interval replay](connected_shots_replay.txt). Both
children of a flow split retain the sign and phase history.
Each inconclusive box requires both initial subdivisions to
pass. Hence every actual matching shot has a nonzero radial
derivative of the matching residual. By
[the local construction](DETACHED_CONNECTIVITY.md#1-the-cc-zero-set)
the coordinate \(1/\lambda_-\) and \(K\) give smooth local
coordinates through zero on this part of the locus.

The [boundary topology theorem](DETACHED_CONNECTIVITY.md)
now gives one smooth line and at most finitely many circles
for each left sign. A circle meeting \(f\le7/8\) is excluded
by the all-order theorem. A circle in \(f>7/8\) would have
a minimum of \(1/\lambda_-\), impossible by the new test.
On the remaining line \(f\to0\) at both ends by the two end
charts. The all-order theorem excludes every local minimum
with \(f\le7/8\). Thus \(\{f\ge7/8\}\) is compact and
connected if nonempty, since a gap would give a local minimum
below \(7/8\). A regular coordinate on such an interval is
strictly monotone, giving the injectivity assertion. Similarly
any \(0<c\le7/8\) below the maximum of \(f\) is attained
on each side of a maximizer. Two occurrences on the same side
would force a local minimum at or below \(c\), giving the count.
This argument does not determine the number of occurrences of
\(f\) at higher values.

The [order-four continuation](CC_ORDER_FOUR.md#3-matching-and-topology)
applies verbatim with the new order. A compact segment of the
line to an outer chart lifts at sufficiently small positive
levels by overlapping product charts. This proves attachment
and projection regularity near any C–C match. The
[small-level exhaustion](CC_ORDER_THREE.md#4-consequences)
applies since there is no exceptional limit with \(L=0\)
and the large-ratio and other two-end charts are unchanged.
It gives a single open interval per sign between resonances.
The same compactness argument forces any detached component
to stay compact in the positive non-affine locus.

## 4. Replay

~~~sh
clang++ -std=c++20 -O3 -ffp-model=strict -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread cc_order_six.cpp -o /tmp/cc-six
/tmp/cc-six
python3 -B cc_order_six.py
~~~

The audit uses SymPy and reads the [replay](cc_order_six_replay.txt).
Use assertions and IEEE binary64 with nearest rounding, gradual
underflow and correctly rounded square root, without excess
precision, contraction or reassociation, as in the
[shared arithmetic proof](SIMPLE_RAYS.md#7-arithmetic-and-replay).
The exact dyadic angular intervals are \([i/d,(i+1)/d]\)
with \(224\le i<256\) and \(d=512\), except for \(i=236\),
which is replaced by four intervals with \(944\le i<948\) and
\(d=2048\). These give exactly \(7/8\le1/\lambda_-\le1\).
The driver uses only pair 5. The six workers are independent.
Run the executable without arguments for full coverage.
Supplying an argument reruns just the four refined sectors.
The replay records
verdict, pair, index, boxes visited, propagated boxes,
phase exclusions and trial steps. Scheduling may change
row order. All 35 rows must pass. The independent
[all-order calculation](CC_MINIMUM.md) covers the rest.

The interval sources have the following SHA-256 digests.

~~~text
6ff37c33206432027c17802a06b9ba27a60197f575a914b320299f16813b8536  cc_order_six.cpp
00037f1f2841b9d29fe9f493c7cbc5f2f3a03eb63440d4cdfe43664998f3e33d  verify_simple_rays.cpp
cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3  verify_tail_faces.cpp
~~~

The strict replay on 12 December 2026 used arm64 and Apple
Clang 21.0.0. On the original grid 31 sectors passed and
sector 236 exhausted the 60 million step budget. Its four
dyadic subdivisions then passed in a second run. The log
contains the 31 successful original rows and the four refined
rows. Only the scheduling and sector list changed between
the two runs. The audit checks the SHA-256 digest of the common
verification code before the scheduling function, as well as
the source digests above and the exact angular coverage.
A fresh build of the final source then ran all 35 sectors
without arguments in one pass. It exited successfully, and
sorting both logs with `LC_ALL=C sort` gave byte-for-byte
identical results.

| Pair | Sectors | Boxes visited | Propagated | Phase exclusions | Trial steps |
|---|---:|---:|---:|---:|---:|
| 5 | 35 | 831,848 | 415,637 | 21 | 326,223,649 |
