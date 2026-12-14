# Exact angular maxima at orders six, eight and ten

Use the normalization \(\Lambda=-1,\ c=1\), the volume interval
\([-1,1]\) and the order convention of [the Jacobi argument](ORDER_HIGHER.md).
Let \(M_n\) be the supremum of the normalized angular constant \(K\)
on non-affine profiles of order \(n\). Let \(K_n\) be its value on
the homogeneous Kerr resonance of that order.

**Theorem, computer-assisted.** We have
\[
 \boxed{K_5<M_5<K_6=M_6<K_7<M_7<K_8=M_8<K_9<M_9<K_{10}=M_{10}<K_{11}}
\]
with
\[
 M_6=\frac{220655994048}{5053913144281},\quad
 M_8=\frac{72947961639}{1665944009858},\quad
 M_{10}=\frac{16610323918848}{378890468381881}.
\]
For \(n=6,8,10\), only the homogeneous resonance attains \(M_n\)
on the space with resonances adjoined. The set of angular constants
of genuine non-affine profiles of order \(n\) is exactly \((0,K_n)\).

## 1. The three certificates

Apply [the uniform polynomial construction](ORDER_HIGHER.md#1-the-reduction-for-arbitrary-even-degree).
The seed parameters are as follows, with \(K_n=m^3L^2J\).

| \(n\) | \(\mu=n(n+7)\) | \(b\) | \(m\) | \(L\) | \(J\) |
|---:|---:|---:|---:|---:|---:|
| 6 | 78 | \(5/131\) | \(42/131\) | \(178/131\) | \(94/131\) |
| 8 | 120 | \(5/194\) | \(63/194\) | \(131/97\) | \(68/97\) |
| 10 | 170 | \(5/269\) | \(88/269\) | \(362/269\) | \(186/269\) |

Assume \(K\ge K_n\) and a regular mode of order at most \(n\).
In the [phase coordinate and notation of the trial-space argument](ORDER_TWO.md#1-a-common-phase-coordinate),
use the following boxes. All decimal endpoints are exact rationals.
The first and last cuts are the bounds on \(H/b\).
Throughout, \(e>-1\) and \(v\le(51/10)b-2u\).

| \(n\) | Cuts in \(H/b\) | \(\lvert w\rvert\) bound | \(e\) upper bound | Integers per band |
|---:|---|---:|---:|---:|
| 6 | 0.48, 0.68, 1.06 | 11 | 2.12 | [356](verify_maxima_6.txt) |
| 8 | 0.51, 0.72, 1.06 | 13 | 2.08 | [548](verify_maxima_8.txt) |
| 10 | 0.52, 0.72, 1.06 | 15 | 2.06 | [780](verify_maxima_10.txt) |

For the lower bound on \(H\), write \(a\) for the first cut. At
each listed order, the length estimate gives
\[
 \left(\frac{157/50}{(22/10)(n+1)+45/16+61/20+8/5}\right)^2>ab .
\]
For the remaining bounds use [the phase theorem](ORDER_PHASE.md) and
[the exact inequalities for the box](ORDER_HIGHER.md#2-uniform-construction-of-the-boxes).
The driver checks the rational tests, including the root count for
the polynomial bounding \(G^2P\). In particular the values of \(1/m-1\)
are \(89/42<2.12\), \(131/63<2.08\) and \(181/88<2.06\), respectively.

Use degrees \(n,0,1,\ldots,n-1\) in that order. Each file gives two
bands in the [existing coefficient format](ORDER_HIGHER.md#3-interval-checks).
Each polynomial has five Chebyshev terms of the specified parity,
and the divisor is \(10^8\) at orders six and eight or \(2\cdot10^8\)
at order ten. On the first band, test the two endpoints
separately by affinity before eliminating \(v\). On the second band,
test the full closed range of \(z=H-b\). The matrices have size \(n+1\)
before lifting and \(n+3\) after lifting.

The earlier order-six attempt stalled in the second band. A numerical
search identified a negative direction in that candidate near \(X=0.617\),
\(H/b=0.68\), \(w=4.65\), \(u=-0.107\). The replacement increases
the coefficient of \(T_1(X)=X\) in \(\alpha\) on the degree-five
diagonal of this band by 30, giving \(673350549299/10^8\).
The endpoint adjustment of \(\beta\) uses the updated \(\alpha\).

For order eight, the search generated linear constraints from small
eigenvalues of sampled matrices, using their corresponding eigenvectors
as test directions. A quadratic objective kept the coefficients near
a reference vector. After refining the sample, the last adjustments
in the second band increased the \(T_1\) coefficient of \(\alpha\)
on the degree-eight and degree-six diagonals by 16 and 14 respectively.
For order ten, the same search started from rescaled order-eight
coefficients. Refinement targeted small eigenvalues near the second
band’s lower endpoint, including a direction near \(X=0.842\).
The order-ten first band uses the arithmetic mean of two candidate
vectors. The corrected matrix before elimination is affine in these
coefficients, including the weights and endpoint adjustments. The
initial interval run enclosed their arithmetic mean by averaging
the two sets of outward-rounded polynomial coefficients before any
positivity test. The replay driver uses the exact summed integers
and doubled denominator directly. This can change the number of
subdivisions slightly. A separate replay using the saved driver and exact
mean passed with the same 4,325,428 visits.
Neither the optimizer nor the samples are required for verification.
The proof checks all three final sets of integer data from scratch.

## 2. Replay and coverage

Run these commands from the PC-3461 folder using Python with SymPy
and a C++17 compiler with strict IEEE binary64 arithmetic.

~~~sh
python3 -B verify_order_length.py
python3 -B verify_order_phase.py
python3 -B verify_maxima_orders.py 6 --jobs 4
python3 -B verify_maxima_orders.py 8 --jobs 4
python3 -B verify_maxima_orders.py 10 --jobs 4
~~~

The [replay driver](verify_maxima_orders.py) adds the requested
settings to a temporary copy of [the exact driver](verify_order_higher.py).
It runs the exact algebra and bounds, checks the coefficient-file digest
and generates outward enclosures of the coefficients. It uses
[the interval checker](verify_order_higher.cpp) with the following
changes to traversal.

* For windows contained in \(w\ge1\) or \(w\le-1\) the priority
  weight of the \(X\)-width is 1152 instead of 105. Both children
  of each bisection still have to pass.
* The 256 initial \(X\) slabs per block are distributed by index
  modulo the worker count. Each worker checks both signs of \(w\)
  and both halves of the \(e\) range split at zero. The driver requires
  a successful exit from every worker and exactly one result for
  each of the 768 block and slab pairs at each order.

| Test | Order-six visits | Order-eight visits | Order-ten visits |
|---|---:|---:|---:|
| First band, left endpoint | 136,336 | 230,224 | 457,444 |
| First band, right endpoint | 75,372 | 103,276 | 143,584 |
| Second band, full interval | 1,705,366 | 1,857,178 | 3,724,400 |
| Total | 1,917,074 | 2,190,678 | 4,325,428 |

All tests passed. The phase verification also passed with 5,303
lower and 213 upper boxes. These certificates use exact algebra
and interval arithmetic outside Lean.

## 3. Rigidity and consequences

By [the Bernstein and lifted matrix tests](ORDER_TWO.md#5-finite-verification-and-rigidity),
the corrected integrand is nonnegative, and is strictly positive for
a nonzero trial vector except possibly when all lower-degree
coefficients vanish and \(w=z=e=0\). Take the polynomial with
simple roots precisely at the interior nodes. Its degree is at most \(n\).
The nodal square identity (4) in [the trial-space argument](ORDER_TWO.md)
gives \(\mathcal E\ge0\), whereas integrating the corrected form gives
\(-\mathcal E\ge0\). Equality forces degree \(n\) and, by continuity,
\(w=z=e=0\) throughout the interior. The volume transformation is
then the identity. The scalar equations give
\(G=m,\ Q=b(1-x^2),\ P=mL,\ K=K_n\).

The [local sheet](BIFURCATION.md) approaches this resonance,
so \(M_n=K_n\). The [fixed-level continuation and compactness arguments](COMPACTNESS.md)
give a non-affine profile at every strictly lower positive level and
exclude \(M_{n-1}=K_n\), since a limiting order-\((n-1)\) profile with
resonances adjoined would violate rigidity. The strict lower bound
on \(M_{n-1}\) follows from the [odd transverse sign](AFFINE_SIGN.md).

The [even Hessian theorem](EVEN_ORDERS.md) and compactness give
\(\delta_n>0\) such that the entire order-\(n\) space with resonances
adjoined over \(K\ge K_n-\delta_n\) is a disk. Its only critical
point is the homogeneous center. Every level in the disk strictly
below the maximum is a circle with two Kerr resonances. Removing
those points leaves two ordered non-affine arcs, one of each sign.
The [fixed slope ratio counts](ORDER_TWO.md#6-consequences-for-the-first-three-orders)
apply to orders six, eight and ten by the same convexity argument.

The strip widths remain existential. The argument does not determine
\(M_5\), \(M_7\) or \(M_9\) exactly, decide connectivity at lower levels or
give a uniform theorem for all even orders.
