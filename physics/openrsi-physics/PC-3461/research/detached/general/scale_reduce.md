# The varying-width cone with increasing angular constant

Use the notation and orientation of
[the incoming test](halfline_interval.md#1-an-incoming-cone-with-increasing-angular-constant).
At any finite cut of a nonconstant regular stable shot with
\[
 0<d\le .15,\quad M\le4.25,\quad p\le5.5,\quad
 |E|\le2.5,\quad R\le1.2,
\]
the [varying-width cone](../../../TAPERED_STRIP.md#1-a-cone-with-varying-widths)
applies to every variation with \(\delta K\ge0\), provided \(D_1>0\).
In particular the necessary state bound is
\[
 |Y-MF+.75z L_* E^2|\le 2.60zM .
\]
The following inequalities suffice for positive orientation.
\[
 |\delta X|\le(2.90-.35M)D_1,\qquad
 |Y\delta R|\le(9.90-4.30\sqrt M)D_1,\qquad
 \sqrt{\xi^2+\nu^2}\le(6.25-.45M)D_1.
\]
When testing with intervals one may substitute any upper bound on
\(M\) up to 4.25 in the three widths on the right.

**Proof.** Keep the reference chart fixed when varying \(K\).
The state estimates of TAPERED_STRIP apply to the underlying shot.
In particular \(M\) decreases, \(|E|\le2.5\) and \(R\le1.2\)
persist, and \(0<Y\le M(1+2.60z)\). The initial bound on \(p\)
may grow to 10.6 in that argument.
The variational face checks there use the state constraint and make
no assumption that the variation satisfies its fixed-\(K\)
linearization. The varying widths have the same time derivatives
along the reference shot as before.

For \(\delta K>0\), divide the added terms in the five derivatives
of \((\delta X,D_1,Y\delta R,\xi,\nu)\) by the positive factor
\(\Lambda/2\) of [the incoming test](halfline_interval.md).
They are
\[
 (0,W,Yzc,0,2\sqrt M d(-f/6+zcE/4)),\qquad
 W=1-z f E/2+.75 z^2 c E^2.
\]
Use \(|c|<.71\), \(0<f\le2.4\). Put
\(z_*=.15^2,\ E_*=2.5,\ r=2.062>\sqrt{4.25}\) and
\(W_0=1-1.2 z_* E_*-.75(.71)z_*^2 E_*^2\).
The [rational checks](scale_reduce.py) give
\[
 \begin{aligned}
 W&\ge W_0>.93,\\
 (9.90-4.30r)W_0-.71(4.25)(1+2.60z_*)z_*&>.88,\\
 (6.25-.45(4.25))W_0-2r(.15)(.4+.71z_* E_*/4)&>3.77.
 \end{aligned}
\]
Thus the additions improve the inward inequalities on both signs
of the first two faces and on the angular face, by the norm bound
for its extra vector. The normal growth inequality also improves.
On any finite interval while the cone holds the homogeneous terms
satisfy \(D_1'\ge-C D_1\) for some finite \(C\), by the original
normalized bounds. The nonnegative forcing preserves this lower
bound, so \(D_1\) cannot reach zero in finite time. The original
growth rate above .10 once \(M\le.5\) still applies. The positive
orientation follows from
[the growing normal argument](halfline_interval.md#2-positive-end-test-and-orientation).
For \(\delta K=0\) the original cone applies directly.

Replay the added margins with
`python3 -B research/detached/general/scale_reduce.py`.
The finite-cut checks on specific parameter boxes are separate.
The state and fixed-angular-constant cone checks also passed on replay
with the translation unit from `tapered_strip.cone()` and the
compiler flags in that driver with `-I.` at the repository root.

~~~text
PASS state domain
PASS d 0.150 with 370434 leaves 740804 cells
~~~
