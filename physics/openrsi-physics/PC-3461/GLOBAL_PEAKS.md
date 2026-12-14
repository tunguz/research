# PC-3461 · Global odd maxima and exact counts near resonance

**Update of 14 December 2026.** The [order-one proof](ONE_GLOBAL.md)
completes the 98 odd maxima discussed below. The [current results
and replay instructions](FINITE_PROGRESS.md) give the full selection
rule, the upper intervals and the updated calculator. The following
assessment records the earlier state.

**12 December 2026.** This updates [the previous assessment](CRITICAL_RESULTS.md)
of the three outstanding questions for negative \(\Lambda\). The
normalization is \(\Lambda=-1,\ c=1\) on \([-1,1]\), with ordered
axes. The order \(n\) counts interior zeros of \(G'''/G\) and the
sign is its sign at the left axis. Adjoining the affine resonances
means including only the affine profiles that carry a regular mode
of that order.

**The largest advance is that the unknown global maxima have been
reduced to 98 odd orders.** The earlier large-order uniqueness
theorem gave no explicit cutoff. There is now a proof and a
convergent calculation at every odd order from 197. The remaining
orders are \(1,3,\ldots,195\). General signed connectivity and a
complete transition diagram remain open.

## 1. Where the global maxima are known

Write
\[
 l=n+3,\qquad b_n=\frac{10}{3l(l+1)-8},\qquad m_n=(1-b_n)/3,
 \qquad K_n=8m_n^3(1-m_n)^2(1-2m_n).
\]
Let \(M_n\) be the supremum of the angular constant \(K\) over all
non-affine profiles of order \(n\). The supremum includes any
components whose closures miss Kerr.

| Order | Global result | Endpoint on the non-affine locus |
|---|---|---|
| Every even order | \(M_n=K_n\) by the [all-even proof](FINITE_EVEN.md) | Excluded |
| Odd \(n\ge197\) | \(M_n\) given by the [convergent formula](PHASE_CHART.md#7-computing-the-maximum-to-arbitrary-accuracy) | One even-in-\(x\) profile of negative sign |
| Odd \(1\le n\le195\) | \(K_n<M_n<K_{n+1}\) | Attained, exact value and uniqueness unresolved |

At each odd order from 197 the non-affine range is exactly
\((0,M_n]\), and
\[
                 165<(n+3)^9\log(M_n/K_n)<225 .
\]
The [uniform estimate](PHASE_CHART.md#8-a-uniform-two-sided-bound-with-no-polynomial-recursion)
uses no high-degree polynomial calculation. For higher precision
the [rational recurrence](odd_maximum.py) encloses the log gain
to arbitrary accuracy. The degree-seven replay gives
\[
 \begin{aligned}
 M_{197}&=0.043895746467572535116700648825532584852
                 \ \pm 5.38\cdot10^{-40},\\
 M_{199}&=0.043895746511632897443180278707610551385
                 \ \pm 4.97\cdot10^{-40}.
 \end{aligned}
\]
The error bars include the analytic tail estimate and evaluation
error. The gain in the first example is smaller than a single
binary64 spacing at that magnitude.

### How global optimality is obtained

1. In two separate spectral comparisons, retain the resonant
   Legendre term explicitly. Differentiate the known local sheet
   to compute the difference of the two terms exactly. This
   [confinement argument](ODD_RIGIDITY.md) bounds every possible
   competitor, without a connectivity assumption.
2. Parametrize by phase length and two Legendre coefficients.
   A separate eigenvalue equation tracks the oscillation index.
   A [holomorphic fixed point](PHASE_CHART.md) gives an explicit
   parameter ball. The initially omitted equations follow by
   analytic continuation from the locally constructed sheet.
3. The angular function is strictly concave on a smaller disk
   containing every competitor. Reflection places the unique
   maximum on its symmetric axis. A Taylor recurrence then computes
   its value with rigorous truncation and optimization error bounds.
4. [A shifted mean estimate](ODD_BELOW.md) and
   [control of the phase variables](PHASE_BELOW.md)
   extend the coverage below the resonance at either parity.
   The resulting closed level curves also give
   [counts at fixed slope ratio](PHASE_COUNTS.md).

## 2. What this settles about transitions and components

For every order \(n\ge197\) define
\[
                 L_n=K_n\exp(-10^{-12}b_n^2).
\]
At this order the whole surface over \(K\ge L_n\), including
resonances, is one disk with a unique nondegenerate angular
maximum. Every non-affine point in it belongs to the component
of its sign attached to Kerr.

| Level at the chosen order | Non-affine profiles |
|---|---|
| \(L_n\le K<K_n\) | One open arc of each sign |
| \(K=K_n\) | One negative open arc for odd \(n\), empty for even \(n\) |
| \(K_n<K<M_n\) | One negative circle, possible only at odd orders |
| \(K=M_n>K_n\) | One negative profile |
| \(K>M_n\) | None |

The [full signed table](PHASE_COUNTS.md) also resolves every
prescribed positive ratio of endpoint slopes in this range, with
the ratio thresholds defined by the resonances and extrema on
the unique completed oval. Each level has its own thresholds.
A separate [even-order argument](ANGULAR_SWEEP.md) gives the
below-resonance counts at every even order from 12 in the
smaller interval of logarithmic width \(10^{-44}/(l^2(l+1))^2\).

These are narrow intervals at **specified orders**. At order 197
the logarithmic extension below the resonance is about
\(6.88\cdot10^{-21}\). Knowing the fiber at one order need not
determine the fibers at higher orders at the same \(K\). The
[simultaneous coverage estimate](PHASE_BELOW.md#3-simultaneous-coverage-at-one-angular-level)
specifies a block of consecutive orders where the counts apply.
The [wider high-order strip](STABLE_CORRIDOR.md) still has an
existential order cutoff.

### At the other end of the angular range

The [two-axis proof](CONNECTED_SHOTS.md) resolves the previously
missing positive part of order one for all sufficiently small
\(K>0\). The full order-one fiber is one circle when the two
resonances are included. Deleting them gives one open interval
of each sign. Any detached component at order one must therefore
be compact in the positive interior. The small-\(K\) cutoff is
existential.

The proof uses a convexity estimate to put at least one endpoint
in a range where a rigorous interval computation proves
transversality. For every \(n\ge1\), the limiting problem with
two simple zeros of both \(G\) and \(P\) has exactly one solution
of that order for each prescribed \(0<(P/G)_L\le1/4\).
Those boundary solutions lift to attached families. At order one
the two orientations exhaust the boundary. The limiting profiles
at \(K=0\) serve as boundary data only.

## 3. Using the angular calculator

For \(0<K<32/729\), find \(j\) with \(K_j\le K<K_{j+1}\), or take
\(j=-1\) below \(K_0\). All orders above \(j\) occur with both signs
and all orders below \(j\) are absent by the [order inequalities](FINITE_EVEN.md#1-what-follows-about-the-transition-diagram).
Order \(j\) itself is absent for even \(j\). For odd \(j\ge197\)
it occurs precisely when \(K\le M_j\). This determines the
feasible orders for every \(K\ge K_{196}\), with the odd thresholds
understood as computable real numbers.

[The calculator](angular_orders.py) accepts an exact decimal or
fraction. It uses rational comparisons with the uniform window
by default. The optional degree requests the more expensive
polynomial comparison near a high odd maximum.

~~~sh
python3 -B angular_orders.py 0.0438957464675725351167 --degree 5 --order 198
python3 -B angular_orders.py 0.0438957464675725351170 --degree 5
python3 -B odd_maximum.py 197 199 --degree 7
~~~

Order 197 gives one negative circle at the first input and is
absent at the second. Without refinement both queries fall inside
the uniform uncertainty interval. A finite computation can return
an undecided comparison if the input meets its enclosure. The
equality case is specified by the theorem. For the logarithms of
rational inputs the code bounds the alternating series for
\(\log(1+t)\), \(0\le t<1\), between consecutive even and odd
partial sums. It reports a narrow-band count only when the upper
bound suffices. For the lower odd orders it uses the
[explicit exclusions](EFFECTIVE_TAIL.md) and the two
[certified paths](ODD_PEAKS.md) where applicable. It does not
assume global optimality of a local peak.

## 4. What remains unresolved

* **Connectivity.** The argument excludes detached components
  in the ranges above. It supplies neither a general connectedness
  theorem nor a counterexample. Compact components in the interior
  and parts of the higher-order zero-level boundary remain possible.
* **Transitions.** Critical levels and branch counts in the remaining
  intermediate ranges are unknown. The ratio thresholds and the
  angular critical values are different quantities.
* **Maxima.** The 13 [local peaks through order 25](ODD_PEAKS.md)
  remain local certificates. A global proof at the 98 remaining
  odd orders must control competitors outside each local chart.

The specific obstacle to pushing the new proof downward is the
coverage estimate. The spectral error terms grow as the order
decreases. The captured neighborhood must also fit inside the
region of proved strict concavity. Computing more Taylor terms
at a local peak alone does not address either condition.

## 5. Verification and scope

These results use **written analysis and computer-assisted proofs
outside Lean**. The [Python replay](phase_replay.txt) contains
19 successful verifier runs and two degree-seven evaluations.
The [C++ replay](connected_shots_replay.txt) covers all 367
interval tasks. It uses the binary64 arithmetic assumptions and
strict compilation flags in [the certificate](CONNECTED_SHOTS.md#6-arithmetic-and-replay).
The scripts verify inequalities, algebra, finite interval coverage
and sample queries. The functional analysis, global coverage,
continuation and topology arguments require mathematical review.

The recorded Python environment used Python 3.9.6, SymPy 1.14.0
and python-flint 0.6.0. See [the dependencies](requirements-phase.txt).
The following reruns the Python checks from this directory.

~~~sh
set -e
for check in verify_diagram_strip.py verify_phase_lower.py verify_medium_phase.py \
    verify_effective_even.py verify_legendre_sums.py verify_basis_norms.py \
    verify_quartic.py verify_finite_even.py verify_even_orders.py \
    verify_affine_sign.py verify_angular_sweep.py verify_face_identities.py \
    verify_simple_rays.py verify_connected_shots.py verify_odd_rigidity.py \
    verify_odd_below.py verify_phase_chart.py verify_phase_below.py \
    verify_angular_orders.py
do
    python3 -B "$check"
done
python3 -B odd_maximum.py 197 199 --degree 7
~~~

Use the [separate strict C++ command](CONNECTED_SHOTS.md#6-arithmetic-and-replay)
for the interval calculation. No new Lean theorem or official
challenge verdict is claimed.
