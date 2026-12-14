# PC-3461 · Negative Λ, angular maxima and components

**12 December 2026.** This updates [the earlier branch report](BRANCH_RESULTS.md).
The angular constant \(K\) is normalized with \(\Lambda=-1,\ c=1\).
The axes are ordered. The order \(n\) counts the interior zeros of
\(G'''/G\). The sign is its sign at the first axis. Varying \(K\)
gives the order surface. Fixing \(K\) gives a fiber.

## Main result

**Every even order has its exact global supremum.** Write \(M_n\)
for the supremum of \(K\) over all non-affine profiles of order \(n\),
including any components still undiscovered. Set
\[
 b_n=\frac{10}{3(n+3)(n+4)-8},\quad m_n=(1-b_n)/3,\qquad
 K_n=8m_n^3(1-m_n)^2(1-2m_n).
\]
The [proof for all orders](FINITE_EVEN.md) gives, for every \(j\ge0\),
\[
 M_{2j}=K_{2j}<K_{2j+1}<M_{2j+1}<K_{2j+2}=M_{2j+2}.
\]
At every even order the non-affine range is exactly \((0,K_{2j})\).
Only homogeneous Kerr attains the endpoint when the resonances
are included. The odd suprema are attained by non-affine profiles.

The proof uses the oscillation equation to test all candidate profiles
at once. A contraction for the potential after a change of coordinate
and two inversions on the even Legendre modes exclude any competitor
above the threshold. The [uniform argument](EFFECTIVE_EVEN.md)
works for all even \(n\ge200\). Sharper [length estimates](MEDIUM_PHASE.md),
polynomial integrals and a fourth-moment bound cover **every even
order from 12 through 198**. The earlier certificates cover
[0](ORDER_ZERO.md), [2](ORDER_TWO.md), [4](ORDER_HIGHER.md)
and [6, 8, 10](ORDER_MAXIMA.md).

## Which orders occur at fixed K

The feasible non-affine orders form a consecutive infinite tail at
**every** \(0<K<32/729\). This is a statement about existence, with
no count of the components inside each order.

| Angular level | Feasible non-affine orders |
|---|---|
| \(0<K<K_0\) | All orders |
| \(K_j\le K<K_{j+1}\), \(j\) even | Exactly \(j+1,j+2,\ldots\) |
| \(K_j\le K<K_{j+1}\), \(j\) odd | Every order above \(j\), none below. Only \(j\) can be in doubt. |
| \(K\ge32/729\) | None |

Every order above the possible undecided one occurs with both signs.
At odd \(j\), order \(j\) itself occurs at and immediately above \(K_j\).
The [explicit upper bounds](EFFECTIVE_TAIL.md) exclude it throughout
\([U_j,K_{j+1})\) for every odd \(j\ge9\), with
\(U_j\) defined in that note. The threshold is an upper bound.
Its status as a transition is unknown.

## What was verified on individual branches

A [two-axis calculation](ODD_PEAKS.md) isolates 13 distinct angular
critical values \(C_n\), one at every odd order through 25.
At each point the curvature is negative along both independent
directions in the full surface. A whole connected circle of the
fiber shrinks to the point and disappears locally as \(K\) increases.
The two fixed points of reflection on that circle give distinct
symmetric profiles. No conclusion about other simultaneous events
elsewhere is required for this local statement.

At orders 1 and 3 a second calculation encloses a continuous path
from the homogeneous Kerr seed to the certified peak. The negative
component attached to Kerr therefore realizes every level up to
and including \(C_1\approx0.03849163513575257\) and
\(C_3\approx0.04276568038184674\), respectively. At every intermediate
level strictly between the corresponding \(K_n\) and \(C_n\) that
component contains a connected part of the fiber with a cycle
and at least two symmetric profiles. At the other eleven
peaks the attachment question is still open in this calculation.

The [expanded strip theorem](STABLE_CORRIDOR.md) reaches
\[
 K_c=\frac{562917682741631}{12824703626379264}
       \simeq0.043893231309,\qquad K_{25}<K_c<K_{26}.
\]
For **all sufficiently high orders** the entire surface over
\(K\ge K_c\), with resonances adjoined, is a disk with one angular
critical point. Each level below its maximum in the strip is one
circle. This excludes detached components there at these orders.
The strip is over twenty times as wide in \(K\) as the previous
one. The theorem does not provide an order cutoff. In particular
26 is a comparison index, and applying the disk theorem starting
at order 26 would be unjustified.

## What remains open

1. **Detached components.** The [biased maximum test](ADS_BIASED_WINGS.md)
   reduces two possible sources of closed high-order components to
   a compact system of four equations on a fixed angular band.
   Each obstruction would require solutions for every real value
   of a bias parameter. The [numerical evaluator](ads_biased_shoot.py)
   and symbolic identities have been checked, but there is no proof
   that even one bias has empty solution set. General signed
   connectivity remains undecided. No counterexample was found.
2. **Complete transition diagram.** Neither the list of all critical
   values nor the count of every connected branch in the intermediate
   region is known. The existence of a local peak does not determine
   the total number of branches at that level.
3. **Odd maxima.** The certified values give \(C_n\le M_n\).
   Equality still requires a global argument. In particular the
   connection to Kerr at orders 1 and 3 does not prove global
   optimality. The [existing asymptotic theorem](HIGH_ORDERS.md)
   gives eventual uniqueness of the maximizing profile and its
   leading gain with no explicit onset for that uniqueness.

## Verification record

The [replay output](critical_replay.txt) includes successful reruns
at orders 0, 2, 4, 6, 8 and 10 and the new checks below.
This round combines written proofs with computer-assisted estimates.
The finite even proof checks 5,076 closed parameter slabs. The new
odd upper bounds use 8,889 direct inequalities and 30 fourth-moment
inequalities at finite orders, plus a uniform large-order estimate.
The local critical-point certificates check existence, order,
positivity, rank and both curvatures. The two paths use 1,324
interpolation nodes and bounds covering all intervening points.

The exact rational tests use Python integers and fractions, with
SymPy for the algebra checks. The odd shooting checks use Arb
through python-flint 0.6.0. The older low-order and stable-strip
checks also use compiled interval routines with floating-point
assumptions documented in their respective proofs. The biased
shooter's self-test checks a numerical implementation only.

The following commands reproduce the new checks with assertions
enabled. Use an environment with SymPy, python-flint 0.6.0 and
Clang with C++20 support. The stable-strip driver checks the hashes
of the source routines it adapts. The older certificates have
separate reproduction commands in the linked low-order proofs.

~~~sh
python3 -B verify_diagram_strip.py
python3 -B verify_phase_lower.py
python3 -B verify_medium_phase.py
python3 -B verify_effective_even.py
python3 -B verify_basis_norms.py
python3 -B verify_legendre_sums.py
python3 -B verify_quartic.py
python3 -B verify_finite_even.py
python3 -B verify_effective_tail.py
python3 -B verify_odd_peaks.py
python3 -B verify_odd_paths.py
python3 -B verify_stable_corridor.py
python3 -B verify_ads_biased_wings.py
python3 -B ads_biased_shoot.py --self-test
~~~

No new Lean theorem or official benchmark verification is claimed.
The written geometric, spectral and continuation arguments remain
essential to these conclusions.
