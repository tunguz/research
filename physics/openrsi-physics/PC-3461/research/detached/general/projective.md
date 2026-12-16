# Recovering the entire profile from one oscillation mode

Fix \(\Lambda=-1,c=1\), ordered axes and \(K>0\). Normalize the
volume interval to \([0,1]\), rescaling \(Q\) by the square of the
coordinate scale. Write \(R=Q_x,\ W=G_{xxx}/G\). Let
\[
 ds=dx/\sqrt Q,\quad \mathcal T=\int_0^1 dx/\sqrt Q,\quad
 Y=Q^2W,\qquad Z=Q^{7/4}W.
\]
The order \(n\) is the number of interior zeros of either mode.

**Rigidity.** For regular non-affine profiles either one of the following
functions, known only up to an arbitrary nonzero real multiplier, determines
\(Q,G,P,K\) and the slope ratio uniquely.

* The volume mode \(Y(x)\) on the unit interval.
* The proper-distance mode \(z(t)=Z(\mathcal T t)\) on the unit interval.
  Even the total length \(\mathcal T\) need not be supplied.

Both maps are also injective on infinitesimal variations through regular
profiles, with the scale of the mode factored out. These claims concern the
functions, **not** just their zero sets or orders. A solution of the
oscillator alone need not come from a physical profile.

## 1. Inversion in volume coordinate

By the [mode equation](../../../ADS_PENCIL.md) and \(Q_{xx}=6G-2\),
\[
 Y_{xx}+VY=0,\qquad
 V=\frac{16G-2}{Q}-2(R/Q)^2
  =\frac{10}{3a^4}+\frac{32}{3}\frac{a_{xx}}a,\qquad a=Q^{1/4}.
\]
The ratio \(-Y_{xx}/Y\) determines \(V\) throughout the open interval
by continuation over the simple zeros. Thus
\[
                   a_{xx}=\tfrac{3}{32}Va-\tfrac5{16}a^{-3}.
\]
For two profiles put \(f=a_2/a_1\). Direct subtraction gives
\[
 (a_1^2 f_x)_x
 =\tfrac{3}{32}(V_2-V_1)a_1^2f+
              \tfrac5{16a_1^2}(f-f^{-3}).
\]
The function \(f\) extends smoothly and positively over both axes,
so the flux vanishes at the ends. Multiply by \(f-1\) and integrate.
Both quadratic terms have the same sign after moving the integrated
derivative to the right. The resulting exact identity is
\[
 \frac3{32}\int_0^1(V_1-V_2)a_1^2 f(f-1)\,dx
  =\int_0^1\left(a_1^2 f_x^2+
        \frac5{16a_1^2}(f-1)(f-f^{-3})\right)dx .                 \tag{1}
\]
All terms are integrable since the common double pole cancels.
Hence identical potentials imply \(Q_1=Q_2\). In fact if
\(V_2\ge V_1\), use the positive part of \(f-1\) instead to deduce
\(Q_2\le Q_1\). At the linear level put \(f=1+\epsilon d+o(\epsilon)\).
For \(\delta V=0\) multiply the linearized equation by \(d\).
The integral of \(a^2 d_x^2+5d^2/(4a^2)\) vanishes. Thus the derivative
has trivial kernel as well.

In either case recover
\[
 G=(Q_{xx}+2)/6,\quad
 P=2G(1-G)+R G_x+QG_{xx}-QG_x^2/G.
\]
For instance \(J=K/(GP^2)=(Q U_x)_x-6G-P/G+4\) with
\(U=\log(G^2P)\) then determines \(K\).

## 2. Inversion in proper distance

The [proper-distance oscillator](../../../UNIFORM_SHOT.md) is a
function of just the Schwarzian derivative of the volume coordinate,
\[
 \mathcal P=\{x,s\}
    =\frac{x_{sss}}{x_s}-\frac32\left(\frac{x_{ss}}{x_s}\right)^2
    =\frac{Q_{xx}}2-\frac{3R^2}{8Q},\qquad
 Z_{ss}+\left(\tfrac{10}3+\tfrac{35}6\mathcal P\right)Z=0 .
\]
At the initial cap \(x=k_Ls^2/4+O(s^4)\) is analytic in \(s^2\).
By the Schwarzian chain rule
\(\mathcal P=-3/(2s^2)+O(s^2)\), with **no constant term**.
The regular mode has nonzero leading coefficient, since \(W(0)\ne0\)
on a non-affine profile. Comparing the next coefficient gives
\[
 z(t)=c_0 t^{7/2}
      \left(1-\tfrac5{24}\mathcal T^2 t^2+O(t^4)\right),\quad c_0\ne0.
\]
Consequently the shape fixes \(\mathcal T\) and, by the oscillator,
\(\mathcal P\). A second identity removes the remaining ambiguity.
Define
\[
 B=\mathcal P_{ss}+4\mathcal P^2
    =\tfrac14(Q_{xx}^2-2R Q_{xxx}+2Q Q_{xxxx}),\qquad
 B_s=\tfrac12 Q^{3/2} Q_{xxxxx}=3G Q^{-1/4} Z.                 \tag{2}
\]
In particular \(B\) has exactly \(n\) interior critical points,
all nondegenerate, and values \(1+3g_i^2-3p_i\) at the axes
by the cap equations. The signs of its successive changes are the
signs of the mode.

To prove uniqueness put \(T=x_2\circ x_1^{-1}\). Equal Schwarzians
give \(\{T,x\}=0\). The increasing maps with this property fixing
both ends are \(T(x)=a x/(1+(a-1)x)\), \(a>0\), by solving
\(b_x=b^2/2\) for \(b=T_{xx}/T_x\). As \(Q_2(T)=T_x^2 Q_1\),
\[
 G_2(T)=G_1+\tfrac12(b R_1+b^2 Q_1).
\]
On the other hand (2) and proportionality of the modes give
\(G_2(T)=c\sqrt{T_x}\,G_1\) for a constant \(c>0\), including
the nodes by continuity. If \(a>1\), then \(b<0\), so the ratio
at the left end is less than 1, at the right greater than 1.
This requires \(c\sqrt a<1<c/\sqrt a\), impossible. Interchanging
the profiles excludes \(a<1\).

For the differential, a proportional mode variation implies
\(\delta\mathcal T=\delta\mathcal P=0\). The infinitesimal
reparametrization \(j(x)=\delta x(s)\) satisfies \(j_{xxx}=0\) by
linearizing the same chain rule. Thus \(j=\alpha x(1-x)\).
At the two ends the logarithmic changes of the warp in the moving
coordinate are \(-\alpha k_L/g_L,\ \alpha k_R/g_R\) by the formula
for \(G_2(T)\) to first order. By (2) they also have the form
\(\beta+\alpha/2,\ \beta-\alpha/2\) with the same constant \(\beta\).
Subtracting forces \(\alpha=0\). The profile variation is zero.

## 3. Comparison rules at every order

Throughout this section the profiles are regular and non-affine.
In either coordinate let the potential on the unit interval be \(V\)
or \(\mathcal T^2(10/3+35\mathcal P(\mathcal T t)/6)\) respectively.

* For two distinct profiles of the same order the difference of their
  potentials takes **both signs**. If all the nodes coincide, this
  holds separately on each nodal interval.
* A nonzero infinitesimal variation through regular profiles also
  changes the potential in both directions. The interval-by-interval
  assertion holds if each interior node is stationary to first order.
* A mode even or odd about the midpoint, in either coordinate, forces
  the profile itself to be reflection invariant. Only the odd mode is
  possible in that case, hence the order is odd.

Indeed equal potentials give proportional regular solutions by the
zero Wronskian at the first axis. Use rigidity above. If the second
potential dominates and is distinct, it is strictly larger somewhere
in each open nodal interval by analyticity. If its mode has no zero
inside such an interval, orient both modes positively there. The
Wronskian \(y_1'y_2-y_1y_2'\) strictly increases between the ends
by integration, yet starts nonnegative and ends nonpositive. The
boundary terms at singular axes are zero by the regular expansions.
Thus the second mode would have at least \(n+1\) interior zeros.
For the linearization integrate \(\delta V\,y^2\) by the same
Wronskian with \(\delta y\), using the appropriate potential in
each coordinate. The boundary term vanishes on the full interval,
and also at stationary nodes. A vanishing potential variation gives
a proportional mode variation by the Wronskian argument. Finally
reflection negates the third derivative defining \(W\) and reverses
the mode. Rigidity identifies the two reflected profiles whenever
their shapes agree up to scale, and \(W\) is then odd.

See [projective.py](projective.py) for the local symbolic checks.
All global arguments are written proofs. The comparison result
does not order two profiles pointwise or settle connectivity.
