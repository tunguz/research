# Independent order check in the regular volume coordinate

The [Arb checker](hessian_nodal.py) takes the initial log data
\((\log g_L,\log p_L,\log g_R,\log p_R,\log K)\) and the two inward
slopes \(a_L,a_R\) on the volume interval \([-1,1]\). From the
normalization \((\ell,h)\) of the [curvature test](structural_slope.md),
these slopes are \(2(1-h)/\ell,2h/\ell\). The caller supplies interval
enclosures and proves that a match exists in them.

At each axis write \(x\) for inward volume distance, \(a\) for the
respective slope, and \(e=W(0)\) where \(W=G'''/G\). Form
\[
 u=\frac{p-2g(1-g)}a,\quad D=\frac{K}{2gp},\quad
 e=-\frac{10}{3a^3}\big[D-2(1-g)(p-g)\big].
\]
Starting with \((G,G',Q,Q',w,Y)=(g,u,0,a,1,-3a/10)\), the regular
equations are
\[
 G''=eY,\quad Q''=6G-2,\quad Y'=Gw,\quad Qw'+3Q'w=-10Y.
\]
Here \(w=W/e\), so \(G''=eY\). The program reuses the regular
[power series and tail bounds](../../../ODD_PEAKS.md#3-validated-evolution-including-second-derivatives)
from [verify_odd_peaks.py](../../../verify_odd_peaks.py) on each
step with scalar balls. There is **no symmetry hypothesis** in
this initial-value calculation. Each degree-132 step is accepted
only after validating the majorant with all six errors below
\(10^{-52}\). A failed trial is repeated with the step halved.
The cut is \(-1+1/512\) in the original volume coordinate. The
short side avoids the loss of precision from the very small
left slope. Both marches include the cut.

On each step, subdivided interval evaluation checks positivity
of \(G\) and interior positivity of \(Q\), removing the simple
factor from \(Q\) at an axis. For \(Y\) it either excludes a zero
directly or verifies monotonicity from \(Y'=Gw\) with nonzero
endpoint signs. The checker requires one zero on the left and four
on the right. It excludes a zero at the cut and checks the
overlap of all six enclosed Cauchy data after reversing the right
coordinate. This last check is a consistency test. The separate
existence argument supplies the exact match.

In the common orientation, \((Q^3 W)'=-10Q^2 G''\).
Its primitive \(Q^3W\) vanishes at both axes and is strictly
monotone between successive zeros of \(G''\). At each of the five
zeros the sign of \(W\) is the sign of the crossing of \(G''\),
so those signs alternate. This gives precisely four interior zeros
of \(W\). The checker verifies negative \(e_L\) and positive \(e_R\)
in their own inward coordinates. Hence the order is four and the
left sign is negative.

Run the standalone order check with python-flint 0.6.0.

~~~sh
python3 -B research/detached/general/hessian_nodal.py
~~~

This run uses a box of radius \(10^{-28}\) on the five log inputs
and \(10^{-19}\) on both slopes around the indicated candidate.
Every exact match in that box has the asserted order. The full
existence check can pass its actual root enclosure directly to
`certify` with at least 320 bits of working precision.
