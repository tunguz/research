# Order three · The global maximum and upper transition diagram

The [order-three extension](THREE_WIDE.md) gives both counting tables down to \(K_3\exp(-11/696200)\). The [angular proof](research/detached/order_three/README.md) with the endpoint ratio free covers every positive level.

Take ordered axes on \([-1,1]\), \(\Lambda=-1,\ c=1\).
Write \(b=5/59,\ m=18/59,\ K_3=8m^3(1-m)^2(1-2m)\) and
\(L_3=K_3\exp(-10^{-4}b^2)\).

**Theorem.** The completed order-three space above and including
\(L_3\) consists of the [previously constructed disk](THREE_PATH.md).
The non-affine angular range at this order is exactly \((0,M_3]\).
The [shooting peak](ODD_PEAKS.md) \(C_3\) equals \(M_3\), is
reflection-symmetric and negative, and is the only maximizing profile.
We have the strict rational bounds
\[
 \begin{aligned}
 0.042765680381846740451889215917770514569895 &< M_3\\
 &< 0.042765680381846740451889215917774232009611 .
 \end{aligned}
\]

| Angular level | All non-affine profiles of order three |
|---|---|
| \(L_3\le K<K_3\) | One open arc per sign |
| \(K=K_3\) | One negative open arc |
| \(K_3<K<M_3\) | One negative circle with two reflection-fixed profiles |
| \(K=M_3\) | The negative peak |
| \(K>M_3\) | None |

The [prescribed slope-ratio counts](PHASE_COUNTS.md#counts-when-the-slope-ratio-is-also-prescribed)
also hold over \(K\ge L_3\). All profiles here lie in components
whose closures meet Kerr as \(K\) varies. The [later comparison](research/detached/order_three/next43.md)
excludes detached components below \(L_3\) as well.

## Why no other component can supply a higher peak

Take **any** regular order-three profile or affine resonance at
\(K\ge L_3\). No continuation from Kerr is assumed in choosing it.

1. In the volume coordinate let \(E=(G/m-1)/b\) and
   \(\sigma^2=\langle E\rangle+10^{-4}\) with mean \(dx/2\).
   The [shifted Jacobi comparison](THREE_VOLUME.md#1-shifted-starting-estimate)
   gives \(\sigma<.09\). The [earlier unshifted estimate](THREE_JACOBI.md)
   alone allowed competitors outside the disk.
2. The [volume-coordinate equations](THREE_VOLUME.md) retain the
   scalar solvability condition for the degree-six mode. Its positive
   quadratic terms restrict both the degree-one and degree-six
   coefficients. Combining the condition through cubic order with
   a second, independent entropy estimate gives \(\sigma\le.055\)
   and \(\|E\|_2\le.045\). The closed-box calculation has 302 leaves.
3. These two estimates are the inputs of [the larger chart](THREE_ENLARGED.md).
   Its real bounds put the profile at phase radius \(\rho<.049\).
   The degree-36 Taylor estimate excludes \(.022\le\rho\le.049\)
   over this full superlevel, so the original disk captures the profile.

In the inner chart \(\Gamma=\log(K/K_3)/b^2\) has
\(-D^2\Gamma>\operatorname{diag}(7,31)\).
The [disk proof](THREE_PATH.md#3-curvature-exclusion-and-topology)
places the certified critical point above \(K_3\), proves uniqueness
by strict concavity and identifies the signs and affine marks.
Steps 1–3 make these conclusions global at the indicated levels.
[Continuation below resonance](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant)
supplies all smaller positive angular values. That continuation alone
does not count the fibers below \(L_3\).

## Reproducible enclosure

By symmetry the maximizing tilt is \(s=0\).
Use \(Y=\sqrt{13}Z\) and \(g(Y)=\Gamma(0,Y/\sqrt{13})\).
The larger chart bounds \(|g|<120R^2\) on \(|Y|<\sqrt{13}R\)
with \(R=.056\). On the real inner interval \(g''<-7/13\).
For a degree-\(d\) Taylor polynomial \(P\), take a rational
\(a\le\sqrt{13}\) rounded down to ten places, an evaluation point
\(0<y<.022a\), and \(t=y/(aR)\). By Cauchy's inequalities we can use
\[
 E_0=120R^2\frac{t^{d+1}}{1-t},\qquad
 E_1=\frac{120R}{a}\frac{t^d(d+1-dt)}{(1-t)^2}.
\]
The tangent quadratic bound for \(g\), maximized over the real line,
now gives
\[
 P(y)-E_0\le \frac{\log(M_3/K_3)}{b^2}
 \le P(y)+E_0+\frac{13}{14}(|P'(y)|+E_1)^2 .
\]
Thus bisection on the polynomial derivative merely selects a good
point. Its accuracy need not be assumed. The [axial recurrence](odd_extend_jets.py)
at degree 36 and [outward conversion](peak_table.py) give the bounds
above and \(102.19<6^9\log(M_3/K_3)<102.20\).
The interval lies strictly inside the independent shooting bracket.

## Checks and scope

Use Python 3 with assertions, SymPy, python-flint and a C++17 compiler.
The table and calculator checks include the other odd orders.

~~~sh
python3 -B five_jacobi.py --order 3 --jobs 4
python3 -B three_shift.py
python3 -B three_operators.py
python3 -B three_volume.py
python3 -B three_enlarged.py
python3 -B three_path.py
python3 -B odd_maximum.py 3 --degree 36
python3 -B peak_table.py --jobs 4
python3 -B verify_angular_orders.py
~~~

The saved checks cover [the Jacobi matrices](three_jacobi_replay.txt),
[volume estimates](three_volume_replay.txt), [capture](three_enlarged_replay.txt),
[inner disk](three_path_replay.txt) and [maximum table](peak_table_replay.txt).
This is a computer-assisted proof. The [Lean development](LEAN_PROJECTION.md)
verifies conditional steps from analytic estimates to global maximality
and attachment. The estimates, construction of the analytic chart and
profile interpretation still require the written proof and external checks.
