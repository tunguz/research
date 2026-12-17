# Certified slope-offset derivatives at zero angular constant

Use the limiting offsets \(B_i(t)\) from [the small-\(K\)
reduction](tilt_zero.md). The parameter is \(t=D_0/g\) on B
and \(t=D_0/(2P_0)\) on the two C branches. These are derivatives
of the limiting offset on the stable cap, including variation of
its initial radius. Changing a phase lift adds a constant.

**Interval result.** The table gives strict bounds on closed intervals.

| Branch | Parameter | Conclusion |
|---|---|---|
| B | \([1/1024,7/2]\) | \(B_{\rm B}'<0\) |
| B | \([7/2,15/4]\) | \(B_{\rm B}''>1/50\) |
| B | \([15/4,256]\) | \(B_{\rm B}'>0\) |
| C\(_+\) | \([1/1024,7/8]\) | \(B_+'<0\) |
| C\(_-\) | \([9/8,64]\) | \(B_-'>0\) |

Consequently on the indicated part of B there is exactly **one**
critical point. It is a nondegenerate minimum. Two extra sign
checks give the tighter bracket
\[
                  7337/2048<t_*<7339/2048 .
\]
Indeed the derivative is negative at the lower endpoint and
positive at the upper endpoint. By the
[limiting Hessian theorem](tilt_zero.md#3-the-limiting-hessian-and-the-one-dimensional-test)
this gives a saddle of the modified comparison at every sufficiently
large order, on the negative left sign. There
\(K/(1-h)\to(1+\sqrt2)/16\). No sequence of interior maxima with
\(K\to0\) can have a limiting parameter in the table. The [endpoint proof](ends.md) extends these conclusions to the full
open rows.

Run from the problem directory with Python and a C++17 compiler.

~~~sh
python3 -B research/detached/general/tilt_offset.py --jobs 4
~~~

This is a computer-assisted proof outside Lean. The
[driver](tilt_offset.py) partitions each range into closed dyadic
intervals and bisects any interval whose numerical bounds are
inconclusive. The [verifier](tilt_offset.cpp) checks each accepted
interval. The replay started with 4,346 intervals, made 256
bisections and certified 4,602 leaves. It uses the earlier
[uniqueness on every face ray](../../../TAIL_FACES.md#6-uniqueness-and-topology).
Thus it suffices to construct one family of stable shots throughout
each interval. No inference about the sign between discrete
samples is needed.

**Coverage outside this calculation.** The four vertex ends and
two sides of the singular parameter use separate estimates.

| Branch | Parameters covered in the endpoint proof |
|---|---|
| B | \(0<t<1/1024\) or \(t>256\) |
| C\(_+\) | \(0<t<1/1024\) or \(7/8<t<1\) |
| C\(_-\) | \(1<t<9/8\) or \(t>64\) |

For the four vertex ends see the [finite calculation](ends_passage.md)
and the [unbounded duration estimate](ends_vertex.md). For the singular
parameter see the [rescaled finite calculation](ends_bridge.md) and
the [angular integral estimate](ends_double.md). The endpoint
cutoffs are explicit for these limiting curves. The order threshold
in the application to finite profiles remains existential.

## 1. A family of boundary problems

For a real interval of midpoint \(t_0\) and **full** width \(r\),
take \(t=t_0+r\xi\) on the complex unit disk. The target interval
lies on \(|\xi|\le1/2\). The unknown radial jet \(m\) gives
\((g,P_0,D_0)=(m,0,mt)\) on B or \((0,m,2mt)\) on C.
The [cap routine](tilt_cap.md) gives at volume \(1/8\) a state
\(C(m,t)\) in the variables \(y=(p,w,x,y_{\rm osc})\) of the
[terminal estimates](tilt_tail.md#1-the-stable-graph-and-terminal-values)
and the scalar \(Q\). Denote the ensuing time by \(\sigma\), the
variable called \(t\) in those estimates, and \(u=R-1/2\).
The verifier checks the real positivity bounds in the cap routine.
In the subsequent polynomial flow positive \(L\) and \(G\) stay
positive since \(L'=LH,\ G'=G(p-H)/3\), the latter identity
following from the algebraic energy formula. The scale \(q\)
solves \(q'=Rq\).

On a mesh with \(l\) steps let \(f_i\) be the time step maps for
this polynomial flow, and \(P\) the terminal stable graph. Solve
\[
 y_0=C(m,t),\qquad y_{i+1}=f_i(y_i),\qquad
 (y_l)_p=P((y_l)_w,(y_l)_x\pm i(y_l)_{\rm osc}).
\]
Both oscillator arguments are included. A fixed point gives an
actual cap tending to the desired equilibrium. For real parameters
the equations, including the stable graph in real coordinates,
preserve reality. The mesh, radial bisection and five polynomial
Newton sweeps just generate approximate real-coefficient
polynomials \(\bar m,\bar y_i\) of degree nine in \(\xi\). They
carry no proof weight. All bounds are recomputed with
\(\texttt{testing=true}\) on the resulting mesh and centers.

## 2. A posteriori inverse estimate

Use Euclidean norms for the four complex state errors \(e_i\).
For trial radii \(r_m,r_i\) consider the fixed point iteration
obtained by solving
\[
 e_0^{\rm new}=c\,e_m^{\rm new}+d_c,\quad
 e_{i+1}^{\rm new}=L_i e_i^{\rm new}+d_i,\quad
 (e_l^{\rm new})_p=d_l ,
\]
where \(c,L_i\) are real midpoints of enclosures of the cap radial
derivative and step Jacobians. The right sides include the
residuals at the approximate polynomials and the nonlinear errors
at the **old** corrections. For example
\(d_i=f_i(\bar y_i+e_i)-\bar y_{i+1}-L_i e_i\).
Step bounds take the form
\(\|d_i\|\le\delta_i+J_i r_i\), with the residual norm and the
Frobenius bound on the derivative difference checked on the full
disk. Similarly use \(\delta_c+J_c r_m\) at the cap. The
verified derivative domains have radii at least the trial radii.
If \(b\) bounds the stable coordinates at the terminal cut then
\[
 |d_l|\le\|(\bar y_l)_p\|_\infty + 2.7b^2+12b r_l .
\]
This follows from the [graph bounds](tilt_tail.md), since the
map to either complex oscillator has norm \(\sqrt2<1.5\).

Here is the inverse used to control growth over the long interval.
Use real row normals \(n_l=(1,0,0,0)\),
\(n_i=n_{i+1}L_i/\alpha_i\) with positive binary scalars
\(\alpha_i\). The equations for the new errors give
\[
 \beta_l=d_l,\qquad
 \beta_i=n_i e_i^{\rm new}=(\beta_{i+1}-n_{i+1}d_i)/\alpha_i,
 \qquad e_m^{\rm new}=(\beta_0-n_0d_c)/(n_0c).
\]
The scalar denominator is checked away from zero. In particular
this real linear inverse is well defined, also for complex errors.

For the orthogonal part \(z_i\) of \(e_i^{\rm new}\), put
\(P_i=I-n_i^\top n_i/\|n_i\|^2,\ A_i=P_{i+1}L_i\). Then
\[
 z_{i+1}=A_i z_i+v_i\beta_i+P_{i+1}d_i,\qquad
 v_i=A_i n_i^\top/\|n_i\|^2.
\]
Start with \(\|z_0\|\le\|c\||e_m^{\rm new}|+\|d_c\|\).
For each \(i\), expand the last recursion back
\(\min(16,i+1)\) steps. For the term at \(j\le i\), the product
\(Y=A_i\cdots A_{j+1}\) gives costs
\(\|Yv_j\||\beta_j|+\|Y\|\|d_j\|\), since the projection has
norm one. The remaining homogeneous product multiplies the earlier
bound on \(z\). The matrix norm bound uses the largest absolute row
sum of \(Y^\top Y\) under a square root. This groups rotations
before taking norms. Finally use
\(\|e_i^{\rm new}\|\le\|z_i\|+|\beta_i|/\|n_i\|\).

The code seeks strict improvement of every radius simultaneously.
Any increases to trial radii while accumulating a forward pass
only enlarge its bounds. The accepted pass therefore applies to
the radii at its start. Dropping the nonnegative residual terms
gives the same bounds for differences of iterates of distance one
in the maximum norm weighted by these radii. This proves strict
contraction and invariance. Uniform analytic iteration gives
holomorphic errors on the disk. No passage to a formal infinite
mesh is involved.

## 3. Enclosing the finite mesh

The algebra in the verifier consists of real polynomials of degree
at most nine in \(\xi\), with a bound on the supremum of a
holomorphic error over the unit disk. Use the sum of the absolute
coefficients plus this bound for an upper norm. Multiplication
adds the sum of omitted products in degrees above nine, the
propagated errors and a rounding allowance. For an approximate
inverse \(v\) of \(w\), the uniform error is bounded by
\(\|1-wv\|/\inf|w|\). For a square root approximation \(v\)
use \(\|w-v^2\|/\inf\Re v\), checking \(\Re w>0,\Re v>0\)
and taking the principal root. These residual tests need no
assumption on how the coefficients were generated.

For Jacobian bounds the code instead works in degree-zero
complex balls enclosing the whole parameter disk plus the trial
tube. It adjoins first variations in four variables, discarding
products above first order. The sum norm weighted by \(2^{-10}\)
per derivative is submultiplicative. The cap uses just the
first column for the radial derivative. The four columns of a
step start at the identity matrix.

For both algebras use the polynomial system of
[the terminal estimates](tilt_tail.md#1-the-stable-graph-and-terminal-values)
with real oscillator components \(x,y_{\rm osc}\). In these
coordinates the linear part has row norm at most \(1.25\).
For each quadratic row a bilinear bound of \(5\) suffices in
component max norm. Indeed
\[
 |H|\le1.22D,\quad |u|\le1.63D,\quad
 |\mathcal Z|\le1.24D^2,\qquad D=\max_i\|y_i\|,
\]
where the maximum here is over state components. Substitution in
the equations for \(p,w\) and the oscillator forcing
\((xH,(x/4-u)H/\omega)\) gives the stated bound.

On a time step of length \(h_0\), expand in powers of normalized
time through \(N=21\). Let \(c_i\) bound the coefficient max norm
at degree \(i\), \(S=\sum c_i,\ T=\sum_{i+j\ge N}c_ic_j\) for
known coefficients. For a tail estimate \(e\), require
\[
 \frac{h_0}{N+1}
 \left(1.25c_N+5T+e(1.25+10S+5e)\right)<0.999e .
\]
The integral recurrence bounds every partial tail inductively,
since each new coefficient uses only lower ones. Absolute
convergence gives the time map and its derivatives. The integral
of \(u\) has tail at most \(1.7h_0(c_N+e)/(N+1)\).
See [the separate cap bounds](tilt_cap.md#series-and-errors)
for the singular first piece.

## 4. From a verified family to both offset derivatives

Form the polynomial integral \(A\) of \(u\) summed over the steps,
the polynomial \(Q\) at the first cut, and the final oscillator
polynomials \(X,Y\). Up to an additive constant the approximant is
\[
  A+\tfrac12\log Q-\frac{1}{2\omega}
         \frac{\log(X-iY)-\log(X+iY)}{2i},\qquad
         \omega=\sqrt{15}/4 .
\]
The [phase and scale identity](tilt_tail.md#2-from-the-two-complex-coordinates-to-the-offset)
fixes both the coefficient and the sign. The changes in \(A,Q\)
from solving the matching equations are bounded by their derivative
norms times the verified radii plus their polynomial errors.
For the log of \(Q\) divide this error by the positive real-part
lower bound along the joining segments.

For either oscillator use a common lower bound \(m_z\) on
\(|X\pm iY|\) by subtracting both nonconstant coefficient sums
from the larger absolute constant component. The total error
relative to the limiting rotated vector is at most
\(e_z=1.5 r_l+13 b^2\) in absolute value. Require \(2e_z<m_z\).
The terminal contribution to the uniform error is bounded by
\[
                 6.5b+0.517\,e_z/(m_z-e_z).
\]
The first term bounds the missing scale integral, the second
uses \(1/(2\omega)<0.517\) and the analytic log near one.
Thus the error in value on the full disk is bounded by a
computed \(E\). Evaluate the first and second derivatives of the
polynomial and logarithmic expression by interval arithmetic on
the half disk, using the quotient rule and
\((Y X'-X Y')/(X^2+Y^2)\) for the phase derivative. The errors
with respect to \(t\) are bounded by \(2E/r,8E/r^2\) by Cauchy's
inequalities. This includes all variation of the stable graph.

For the C intervals, including the [two extensions](ends.md),
the verifier also multiplies the resulting derivative interval
by \(s(s-1)/(s+1)\), with \(s\) the real parameter interval.
It requires the lower bound on this product to exceed \(1/21\).
This last test uses the degree-zero ball arithmetic and applies
whether \(s=t\) or \(s=1/t\).

## 5. Arithmetic and replay

The proof assumes binary64, round to nearest, gradual underflow,
ordinary correctly rounded basic operations and square root, with
no contraction or reassociation. Only the untrusted approximations
may discard the error radii. In the verified pass, coefficient
addition uses \(2^{-51}\) times the sum of absolute output
coefficients. Product rounding uses \(2^{-47}\) times the product
of input norm bounds. Each retained coefficient accumulates at
most ten products. The usual \(k\,2^{-53}/(1-k\,2^{-53})\)
bound with \(k\le20\) leaves slack in both estimates.
All other nonnegative sums and products in a bound are inflated
by a relative \(10^{-12}\) and an absolute \(10^{-290}\) in
\(\texttt{tup}\). The direct sums have fewer than 1000 operations
between guards. Subtractions forming lower bounds use inflated
subtrahends and the subsequent quotient includes another guard.
Norm square roots also include an additive guard before taking
the root. In the time tail comparison the factor \(0.999\)
absorbs scalar rounding. In the cap the two supersolution
inequalities are checked with inflated right sides. Input endpoints,
midpoints and widths for the reported cover are exact dyadics.
A rejected trial does not count toward coverage. Both children
of any split must pass, and any missing leaf fails the replay.

