# PC-3461 · Negative-Λ branch results

**12 December 2026, follow-up to the [earlier assessment](NEGATIVE_PROGRESS.md).**

The strongest new result is an exact upper endpoint at **orders 6, 8
and 10**. The previously interrupted two-axis computation also passed.
It gives complete signed counts in three cases at small positive angular
constant. The general connectivity question and the full transition
diagram remain open. These results use written analysis, symbolic
checks and interval certificates. No new Lean proof is claimed.

We normalize \(\Lambda=-1,\ c=1\), keep the axes ordered, and call
the normalized angular constant \(K\). The order \(n\) counts interior
zeros of \(G'''/G\), and the sign is its sign at the first axis.
A fiber fixes \(K\). A component allows \(K\) to vary. A detached
component has closure disjoint from Kerr.

## 1. Detached components

**There is still no counterexample and no proof of global signed
connectivity.** The following restrictions narrow the search.

* [Two simple axes](SIMPLE_RAYS.md) now treats all orders on the A–C
  and B–C boundary at \(K=0\). Each allowed ratio of the two nonzero
  initial jets gives exactly one profile of a given order in the
  corresponding chart, counting the divided resonance on A. All
  nearby positive profiles on the additional sheet attach to Kerr.
* [Small positive levels](SMALL_K_COUNTS.md) give one open non-affine
  interval per sign at order zero, and one open interval for the
  negative sign at order one. At order zero adjoining the two resonances
  gives one circle. Any detached component of these three signed
  types would have to be compact in the positive non-affine locus.
  The small-level cutoff is existential.
* [Two vanishing endpoint warp values](DETACHED_CONNECTIVITY.md)
  addresses the remaining C–C boundary. At every allowed order and
  sign there is a unique component with two unbounded ends in log
  slope ratio. It realizes every ratio. Any others are compact.
  At sufficiently high order the whole C–C locus of each sign is
  one smooth line, and every point lifts to the attached family.
  This statement concerns the auxiliary boundary problem.
* [Uniqueness near the boundary of shooting directions](RAY_BOUNDARY.md)
  holds in a common neighborhood of the A and B edges and all three
  vertices at every order. At growing order only the affine double-end
  direction can accumulate multiple hits on the boundary.
* [Detection at fixed angular levels](DETACHED_LEVELS.md) proves
  that every sufficiently high-order detached component would meet
  at least one of finitely many fixed regular fibers. The angular
  projections of corresponding closed surfaces at successive orders
  nest strictly. Even if such a projection shrinks to a point, it
  contains that limiting level. A rank test distinguishes detached
  circles from extra circles belonging to the attached surface.
  The test uses implicit analytic data whose topology is still unknown.

## 2. Angular transitions and branch counts

The [transition analysis](TRANSITION_DIAGRAM.md) gives finitely many
possible signed exponential scales for critical levels at high order
on any compact intermediate band. It gives counts between the scales
in terms of a fixed analytic level set and local rules for several
types of degeneracy. The possible limiting levels and their coefficients
have **not been evaluated**. Their list could be empty.

For an explicit result, set \(m_\dagger=(1+(121/4096)^2)/3\) and
\(K_\dagger=8m_\dagger^3(1-m_\dagger)^2(1-2m_\dagger)\).
At this level every order through 57 is excluded and both signs occur
at every order from 59 onward. Order 58 is undecided there.
The high-order disk theorem on \(K\ge K_\dagger\) has an unspecified
order cutoff. The number 59 does not supply that cutoff.

The [new lower length estimate](PHASE_LOWER.md) combined with the
[upper phase inequality](TRANSITION_DIAGRAM.md#9-an-explicit-interval-and-a-finite-order-exclusion)
gives 23 [explicit intervals of feasible orders](ORDER_WINDOWS.md).
Here \(K_j\) denotes the homogeneous resonance, and \(U_j\) is the
rational upper bound defined in that note.

For **each integer from 54 through 76**, the entire interval
\([U_n,K_{n+1})\) is nonempty and has exactly the non-affine orders
\(n+1,n+2,\ldots\), with both signs present. In particular
\(M_{54}<M_{55}<\cdots<M_{77}\).

These are existence lists. The number of connected branches within
each order can require additional analysis. The same estimates
give \(M_n<K_{n+2}\) for \(54\le n\le466\), where \(M_n\) denotes
the supremum on non-affine profiles.

### Separate results with a prescribed slope ratio

The [joint ratio theorem](RATIO_TRANSITIONS.md) treats
\(\lvert\log(k_R/k_L)\rvert\ge 2\pi(n+1)/\sqrt{15}+C\)
with one common existential \(C\). At \(n\ge2\) there are three
arcs, each with one fold. As \(K\) increases the ordered counts
are \(6,5,4,3,2,1,0\), including the three fold levels. A formula
using the inverse of \(w\mapsto we^w\) gives their joint asymptotics.

At sufficiently high order and small positive \(K\) the
[slope ratio on the full circle](DETACHED_CONNECTIVITY.md#8-positive-angular-constants-and-uniform-counts-in-the-middle-strip)
has at least ten critical points and a uniform upper bound on both
critical-point counts and multiplicity. These are extrema of the
ratio on a fiber. They do not by themselves identify critical values
of \(K\) on the whole surface.

## 3. Exact upper endpoints

The [new matrix certificates](ORDER_MAXIMA.md) give the following
values. Each supremum is approached on the non-affine locus and
attained only at the homogeneous Kerr profile after adjoining
resonances.

| Order | \(M_n=K_n\) | Interval box visits |
|---:|---:|---:|
| 6 | \(220655994048/5053913144281\) | 1,917,074 |
| 8 | \(72947961639/1665944009858\) | 2,190,678 |
| 10 | \(16610323918848/378890468381881\) | 4,325,428 |

Together with [order zero](ORDER_ZERO.md), [order two](ORDER_TWO.md)
and [order four](ORDER_HIGHER.md), this proves the exact formula
at all even orders through ten. For each of these even orders the
non-affine range is \((0,K_n)\). For odd \(j=1,3,5,7,9\) we have
\(K_j<M_j<K_{j+1}\). The exact odd maxima remain unknown.
The [asymptotic result](HIGH_ORDERS.md) still lacks an explicit
onset index. In particular this work gives no uniform proof for
all remaining even orders.

## Verification record

* [Two-axis replay](SIMPLE_RAYS.md#7-arithmetic-and-replay) passed
  all 1,063 tasks with 1,666,359,766 trial steps. The corrected
  symbolic tests passed. The earlier run had stopped after reporting
  800 tasks. None of the incorrect preliminary endpoint data were used.
* The [exterior certificate](EXTERIOR_COUNT.md) passed 111 initial
  intervals, with 157 low exclusions, 1,691 terminal exclusions and
  82 oriented boxes. The [face replay](TAIL_FACES.md) passed all
  six sectors, with 418 angular intervals and 150,273 accepted axis
  boxes. The connection and passage checks also passed.
* The [three saved coefficient sets](ORDER_MAXIMA.md#2-replay-and-coverage)
  passed a fresh replay of all 2,304 block and slab pairs. The
  total was 8,433,180 box visits. This includes the order-ten
  calculation from the exact integer coefficients.
* The [rational phase test](verify_diagram_strip.py) passed
  511 intervals in \(G\) and 4,283 boxes in reciprocal \(|p|\).
  The [smoothed weight](verify_phase_lower.py), [order intervals](verify_order_windows.py),
  [C–C algebra](verify_detached_connectivity.py) and
  [ray and ratio identities](verify_ray_boundary.py) passed as well.

The numerical checks certify specific inequalities under the arithmetic
assumptions in each proof. The compactness, analytic continuation,
global gluing and incidence arguments remain written mathematics.
In particular a successful certificate cannot supply the missing
intermediate topology or an official challenge verdict.
