# Order one · Global maximum and exact angular range

In the normalization \(\Lambda=-1,\ c=1\) with ordered axes on
\([-1,1]\), put \(b=5/26,\ m=7/26,\ K_1=8m^3(1-m)^2(1-2m)\)
and \(L_1=K_1(1-b^2/500)\).

**Theorem.** The angular range of non-affine profiles of order one is
\((0,M_1]\). Exactly one ordered profile attains \(M_1\). It is
reflection symmetric and has negative sign at the left axis. Its
angular constant equals the [shooting peak](ODD_PEAKS.md) \(C_1\)
and satisfies
\[
\begin{aligned}
 .038491635135752570366404956442226383931239
 &< M_1\\
 &<.038491635135752570366404956442226383931244 ,\\
 80.81&<4^9\log(M_1/K_1)<80.82 .
\end{aligned}
\]
The first interval has width \(5\cdot10^{-42}\).

## 1. Excluding every other upper component

There are three separate steps. Only the last uses the topology
of the attached disk.

1. Take an arbitrary regular profile of order one with \(K\ge L_1\),
   including the divided mode at an affine resonance. The
   [phase estimate](ONE_PHASE.md) applies since \(b^2/500<1/12500\).
   The [mean-constrained comparison](ONE_COMPARISON.md) gives
   \[
                    h=\frac1{2b}\int_{-1}^1(G/m-1)\,dx<.0196 .
   \]
   Indeed, under the opposite inequality one can subtract a
   nonnegative multiple of the mean excess from the integrated
   trial form. The correction has a strict margin even after the
   error from replacing \(K\) by \(K_1\). Splitting the resonant
   residual between the two log equations gives a positive matrix
   over the entire phase box, contradicting the nodal sign.
2. The [confinement estimate](ONE_CAPTURE.md) now applies to every
   such profile. It puts the profile in the chart of the homogeneous
   resonance with \(s^2+z^2<.06^2\). No hypothesis about which
   connected component contains the profile entered either step.
3. On this chart the [disk theorem](ONE_DISK.md) gives strict
   concavity, the unique peak, and the complete angular and
   [slope-ratio counts](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed).
   In particular the peak exceeds \(K_1\), so excluding all other
   profiles above the cutoff proves global maximality. Below
   \(K_1\), [continuation](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
   supplies both signs for every \(K>0\).

After deleting the affine resonances, the fibers are as follows.

| Angular level | Non-affine ordered profiles |
|---|---|
| \(0<K<L_1\) | Both signs occur. The proof above does not count all components. |
| \(L_1\le K<K_1\) | One open arc per sign |
| \(K=K_1\) | One negative open arc |
| \(K_1<K<M_1\) | One negative circle |
| \(K=M_1\) | One negative profile |
| \(K>M_1\) | Empty |

The circle above resonance belongs to the component reaching Kerr
as \(K\) varies. Any detached component at this order lies wholly
below \(L_1\). A [further comparison](ONE_WIDE.md) extends the
exact counts down to \(L'_1=K_1(1-3b^2/500)\), so the same
exclusion now holds down to \(L'_1\). See [the combined result](FINITE_PROGRESS.md) for
the order and sign selection rule at every angular level.

## 2. Enclosing the peak by rational arithmetic

Use the variables of [the Taylor calculation](ONE_DISK.md#5-exact-taylor-calculation-and-separation)
and put
\[
  g(\lambda)=\Phi(0,\lambda/3),\qquad \Phi=(K/K_1-1)/b^2 .
\]
The disk proof gives \(|g|<10^6\) on \(|\lambda|<r=.33\),
\(g''<-7/9\) on the real interval \([0,.18]\) and the maximizer
in its interior. The change of variable accounts for the factor
\(1/9\) in the curvature bound. The Taylor polynomial \(P_d\)
is computed on this line alone by exact spectral recursion.
For any rational \(0<y<.18\) write \(t=y/r\). Cauchy's estimate
and the differentiated geometric series give error bounds
\[
 E_0=\frac{10^6t^{d+1}}{1-t},\qquad
 E_1=\frac{10^6 t^d(d+1-dt)}{r(1-t)^2}.
\]
Evaluating at \(y\) gives a lower bound. Maximizing the tangent
quadratic with curvature \(-7/9\) gives the upper bound
\[
 P_d(y)-E_0\le \frac{M_1/K_1-1}{b^2}
 \le P_d(y)+E_0+\frac9{14}\bigl(|P'_d(y)|+E_1\bigr)^2 .
\]
Bisection of the polynomial derivative only selects a good test
point. The inequality holds independently of any root finder.
For convergence, \(P'_d\) converges uniformly to \(g'\) on this
interval. For large \(d\) the endpoint signs are opposite, so the
shrinking bisection interval contains a zero of \(P'_d\). Every
limit point of the chosen \(y\) must be the unique zero of \(g'\).

[The enclosure code](one_enclosure.py) intersects the bounds
with the earlier shooting bracket. This keeps low-degree evaluations
inside the range of the alternating log series. For \(x=M_1/K_1-1\)
it rounds the endpoints out to multiples of \(2^{-(40+5d)}\).
The sums for \(\log(1+x)\) with \(2d\) and \(2d-1\) terms bound
the value from below and above, respectively. Round out again on
the same grid. The [peak table generator](peak_table.py) uses
\(d=64\) and a rational exponential remainder to enclose \(M_1\)
with the strict endpoints above.

## 3. Checks and scope

Run with assertions enabled, SymPy, python-flint and a C++17 compiler
supporting strict IEEE binary64 operations.

~~~sh
python3 -B one_phase.py
python3 -B one_disk.py
python3 -B one_capture.py
python3 -B one_comparison.py --jobs 4
python3 -B one_matrix_audit.py
python3 -B odd_maximum.py 1 --degree 64
python3 -B peak_table.py --jobs 4
python3 -B verify_angular_orders.py
~~~

The [positivity replay](one_comparison_replay.txt) covers all 20
endpoint matrices with 4,096,624 box visits. In a separate
[algebra audit](one_matrix_audit.py), reconstruct the polynomial
part of all 60 independent entries starting with the original energy
integrand and weighted total derivatives. After multiplication by
\(1-X^2\) and restoration of the singular tail, equality is checked
as a rational polynomial in \(X\) at \(e=0,1\) and \(w=-2,-1,0,1,2\).
Degrees at most one in \(e\) and four in \(w\) make this an identity
test. The [audit](one_matrix_audit_replay.txt) shares the certificate
data and checks the algebra separately from the interval evaluation.
It does not verify the interval implementation or the analytic
inequalities in Lean. The [formal results](LEAN_PROJECTION.md#7-order-one-and-two-rational-certificates)
include two error certificates and the deduction from the integrated
signs. The global proof is computer-assisted.
