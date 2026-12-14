# The global maximum and upper transition diagram at order five

Use ordered axes, \(\Lambda=-1,\ c=1,\ b=5/104,\ m=33/104\).
Set \(K_5=8m^3(1-m)^2(1-2m)\) and \(L_5=K_5\exp(-10^{-5}b^2)\).
The [previously isolated disk](FIVE_PATH.md) is the **entire**
completed order-five space over \(K\ge L_5\).
The unique maximum is the negative, reflection-symmetric,
non-affine peak \(C_5=M_5\), with
\[
 \begin{aligned}
 0.043524365232789486613118935242406669538514
 &<M_5\\
 &<0.043524365232789486613118935242406717937701 .
 \end{aligned}
\]
The non-affine angular range is exactly \(0<K\le M_5\).

| Level | Non-affine profiles of order five |
|---|---|
| \(L_5\le K<K_5\) | One open arc per sign |
| \(K=K_5\) | One negative open arc |
| \(K_5<K<M_5\) | One negative circle |
| \(K=M_5\) | One negative profile |
| \(K>M_5\) | None |

The [prescribed slope-ratio counts](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed)
hold throughout this interval by [the ratio proof](FIVE_SEPARATION.md).
All profiles in the table are connected to Kerr in the sense of
closure as the angular value varies. Any detached component at
this order would have to be entirely below \(L_5\).

## Excluding the rest of the order space

Take any profile in the completed space over this interval. By
[the resonant comparison](FIVE_JACOBI.md#4-extending-the-cutoff-by-a-factor-of-ten-thousand-in-log-width),
\(\sigma<.039\) and \(\rho=\sqrt{s^2+Z^2}<.037\).
The [enlarged analytic chart](FIVE_ENLARGED.md) therefore captures it
and gives \(|\Gamma|<120R^2\) on the complex ball of radius
\(R=.045\), where \(\Gamma=\log(K/K_5)/b^2\).
This chart agrees with the earlier chart on their overlap.

Write \(P_j\) for the homogeneous Taylor polynomial of degree \(j\)
and \(A_j\) for the sum of absolute values of its coefficients in
the normalized parameters \(s,Z\). The [degree-31 recurrence](five_path.py)
and [annulus check](five_global.py) give
\[
 \begin{gathered}
 P_1+P_2\le.158|Z|-16.2 Z^2-4.4s^2
 \le .158^2/(4\cdot11.8)-4.4\rho^2,\\
 \sum_{j=3}^{31} A_j(.037)^j<.00006,\qquad
 120R^2+\sum_{j=1}^{31}A_j R^j<.3 .
 \end{gathered}
\]
Along each complex line through the origin, the remainder has a
zero of order at least 32. Schwarz's lemma on that line gives
\[
 \Gamma(s,Z)\le .158^2/(4\cdot11.8)-4.4\rho^2+.00006+
                  .3(\rho/R)^{32}
\]
on the real ball of radius .037. The right side is convex in
\(\rho^2\), and strictly below \(-10^{-5}\) at both .012 and
.037. Thus every candidate has \(\rho<.012\).
The [inner disk proof](FIVE_PATH.md) gives strict concavity,
the peak, the sign and all angular counts there. The continuation
in that proof gives existence at every lower positive angular level.

## Computing the maximum

On the symmetry axis take \(y=\sqrt{17} Z\).
Use [the axial recurrence](ODD_EXTEND.md#7-certified-odd-maxima-and-replay)
with inner radius .012 and the enlarged majorant \(120R^2\).
For a test point \(|y|<.012\sqrt{17}\),
let \(q=|y|/(\sqrt{17}R)\). The errors after degree \(d\) in the
value of \(\Gamma\) and its derivative in \(y\) are at most
\[
 120R^2\frac{q^{d+1}}{1-q},\qquad
 \frac{120R}{\sqrt{17}}\frac{q^d(d+1-dq)}{(1-q)^2}.
\]
The upper correction beyond the value at the test point is at
most \(17|\partial_y\Gamma|^2/16\), since \(-\Gamma_{ZZ}>8\)
throughout the inner disk. In particular the enclosure does not
depend on bisection finding an exact derivative zero.
Degree 30 gives the [tabulated interval](odd_maxima.csv) and
\(117.78<8^9\log(M_5/K_5)<117.79\). This agrees with the
independent [shooting enclosure](five_path_replay.txt).

Run the following using SymPy, python-flint and a C++17 compiler.
The [annulus replay](five_global_replay.txt) uses exact rational
bounds. The Jacobi matrix uses outward binary64 intervals. The
complete argument is computer-assisted and remains outside Lean.
See [the formal scope](LEAN_PROJECTION.md) for checked parts.

~~~sh
python3 -B five_jacobi.py --jobs 4
python3 -B five_bound.py
python3 -B five_enlarged.py
python3 -B five_path.py
python3 -B five_global.py
python3 -B five_separation.py
python3 -B five_ratio.py
python3 -B odd_maximum.py 5 --degree 30
python3 -B peak_table.py --jobs 4
python3 -B verify_angular_orders.py
~~~
