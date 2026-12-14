# Certified non-affine examples and an interval for all orders

Run `python3 -B shot_examples.py` with python-flint 0.6. The
[verifier](shot_examples.py) uses 190-bit Arb balls with outward
rounding. The [replay](shot_examples_replay.txt) records a
single strict lower-end test used in [the all-order existence
proof](FIXED_AXIS.md#6-starting-at-order-zero) and ten separate
existence brackets from [the single shooting function](UNIFORM_SHOT.md).
The proof below explains what is certified by these computations.

For the ten brackets \(G_x(0)=0,\ p=2g(1-g)\) in the unit-slope
normalization. Write \(\lambda=G_{xx}(0)\). Either \(g\) or
\(\lambda\) is fixed exactly. The other variable ranges over the
rational center plus or minus the radius in the replay. In the
table its center is rounded for readability. \(K_n\) is the
[homogeneous resonance value](angular_orders.py).

| Order | \(g\) | \(\lambda\) | Fixed | \(K/K_n\), approximate |
|---:|---:|---:|:---:|---:|
| 0 | .12233397 | .2 | \(\lambda\) | .685280 |
| 0 | .31732586 | −.1 | \(\lambda\) | .577197 |
| 1 | .21217126 | .06 | \(\lambda\) | .930687 |
| 2 | .25901252 | .02 | \(\lambda\) | .979724 |
| 3 | .30189635 | .001 | \(\lambda\) | .999833 |
| 0 | .35 | −.11150955 | \(g\) | .286631 |
| 1 | .35 | −.03381580 | \(g\) | .849925 |
| 2 | .35 | −.01437966 | \(g\) | .934807 |
| 1 | .4 | −.03561756 | \(g\) | .602573 |
| 2 | .4 | −.01437763 | \(g\) | .753295 |

Each row contains at least one solution. The intervals in \(K/K_n\)
are disjoint within each order. Hence these are ten distinct local
geometries by order and angular constant. The original sign changes alone give existence. The
[subsequent derivative proof](ANGULAR_SECTIONS.md) verifies uniqueness
in every bracket and extends each example to a local analytic graph
over axis value and angular constant. The first-axis derivative
condition matters here, since general existence throughout these
angular ranges was already known. These calculations alone say
nothing about attachment to Kerr.

## Initial series

Use the variables of [the regular end](UNIFORM_SHOT.md#2-one-regular-equation-at-both-axes).
To keep the modes well scaled set \(\tilde d=R^2G_{xx}/\lambda\)
and \(\tilde e=R^3W/\lambda\). With \(C=6G-2,\ H=1-2Ct\),
\[
 \begin{aligned}
 HG_t&=a,& Ha_t&=Ca+\lambda\tilde d,\\
 H\tilde d_t&=2C\tilde d+G\tilde e,&
 H(t\tilde e_t+3\tilde e)&=-10\tilde d-3Ct\tilde e .
 \end{aligned}
\]
The initial values are \((g,a_0,1,-10/3)\),
\(a_0=p-2g(1-g)\). For the computations \(|g|<1/2,\ |a_0|<1/10\),
\(0<|\lambda|<1\). Use disk radius \(b=1/256\) and weighted
supremum sizes \((1,1,2,10)\). Integrate the first three rows
from zero and use the regular integral with weight \(z^2\) for
the last. Then \(|C|\le8,\ |H^{-1}|\le B=(1-16b)^{-1}\).
Bounds for the numerators and their Lipschitz constants are
\[
 M=(1,10,42,20+240b),\qquad L=(1,16,76,20+420b).
\]
For \(\ell=(b,b,b,1/3)\), the script checks that
\((1/2,1/10,1,0)_i+\ell_i B M_i\) lies below the corresponding
size and \(\ell_i(B L_i+12bB^2 M_i)\) below nine tenths of it.
This proves the holomorphic contraction used here.

The Taylor recurrence equates coefficients in these equations.
In particular the recurrence for \(t\tilde e_t+3\tilde e\)
uses the right hand side
\(-10\tilde d+3Ct\tilde e+2Ct^2\tilde e_t\).
At \(\delta=1/1024=b/4\), Cauchy's estimate gives the
degree-62 remainder at most the corresponding size times
\(4^{-63}(4/3)\). [Lean](LEAN_PROJECTION.md#13-endpoint-integral-equations) now verifies
the divided contraction and this normalized remainder estimate.
The divided mode has no zero in this first
segment by the regular ratio construction. One can also use
\(|\tilde e(t)+10/3|<10/3\) before the cut by summing the
coefficient bounds and checking the sign at the cut.

## Interval flow

From \(r=32\) use (6) of [the shooting proof](UNIFORM_SHOT.md)
with \(u=q^2G_{xx}/\lambda,\ v=-q^3W/\lambda,\ q=\sqrt Q\).
The only change in the polynomial vector field \(f\) is
\(A'=rA/2+\lambda u\). For each exact start and parameter in
the input balls, the degree-\(N=36\) Taylor polynomial \(Y\)
on scaled step \(0\le z\le1\) satisfies
\[
  \|Y'(z)-h f(Y(z))\|_\infty\le h D z^N
\]
for step size \(h\). The coefficients through degree \(N-1\)
cancel by construction. \(D\) bounds the largest row sum of
absolute coefficients of \(f(Y)\) from degree \(N\) on.
All coefficients are enclosed separately by ball arithmetic.
The script bounds the infinity norm \(L\) of the Jacobian of
\(f\) in the \(10^{-12}\) tube about \(Y\) using coefficient
sums. The error bound \(e^{hL}hD/(N+1)\) from Gronwall must
be strictly inside that tube. Hence a first exit is impossible.
Floating-point conversions only suggest step sizes. Every accepted
step passes the error inequality and \(0<G<1\) throughout.
[The one-step Lean argument](LEAN_PROJECTION.md#14-one-step-of-the-polynomial-flow)
proves the error estimate, existence, uniqueness and stability
under explicit coefficient and box assumptions.
[The recurrence and grid proofs](LEAN_PROJECTION.md#15-polynomial-coefficients-and-finite-grids)
derive the coefficient identities and show how steps with verified
bounds and inclusions give a unique solution on the whole grid.
The numerical balls, the checks for the actual grids and the
event tests remain external.

## The order-zero test

Here \(g=7/20\pm10^{-7}\) and \(|a_0|\le10^{-7}\) mean the
whole closed box, with \(\lambda=-1/8\). The angular interval
in [the fixed-axis proof](FIXED_AXIS.md#6-starting-at-order-zero)
is strictly admissible by direct interval evaluation. The script
checks \(v>0\) on every step up to a cut with
\[
  r<0,\qquad r^2>32,\qquad r^2>60G,\qquad 40u-5rv>0 .
\]
Indeed after 72 steps \(v>10,\ 40u-5rv>280\).
In [the nodal notation](NODAL_DOMAINS.md#1-finite-decisions-from-one-end),
\(w=3v/(10q^3)\), \(Y=-3u/(10q^2)\). These are precisely
the strict tests (4) and (5) there before any zero. Thus all
these shots end at a **singular** cap with zero mode zeros.
The singular shots supply the lower alternative in a connected
interval. They themselves are excluded from the geometric list.

## The ten regular brackets

For the ten examples proceed to the first \(r=-32\) crossing.
All earlier step endpoints are strictly above it and \(r'<0\)
at that level. On the crossing step the code requires \(r<-15\)
throughout. It encloses each crossing time by repeated intersection
of the candidate interval \(X\) with
\[
 m-\frac{r(m)+32}{h(6G(X)-2-r(X)^2/2)},\qquad m=\operatorname{mid}X .
\]
The mean value theorem retains every true crossing. At the cut,
check the inverse end guards and start with the proved bounds
\((2,10,80,4)\) on the right germ \((G,a,d,h_R)\). Seven interval
integral iterations enclose the whole segment. For example
\[
 h_R(t)+10/3=-t\int_0^1 z^3
  \left[\frac{(5h_R+20)C+Gh_R^2}{1-2Ct z}\right]_{tz} dz .
\]
The other three entries integrate backwards from their cut values.
This justifies the factor \(1/4\) and the final evaluation at
\(t=\delta\). The recovered jets satisfy the strict admissibility
tests. The residual \(v-u h_R(\delta)/32\) is continuous and has
opposite signs at the two bracket ends.

To count the order, every step has either \(u\) away from zero
or \(v\) of fixed strict sign. At a zero of \(u\), \(u'=-Gv\),
so in the latter case there can be at most one such zero. The
step endpoints and final cut have \(u\ne0\). At a match with
angle index \(I\), the lift starts in \((0,\pi/2)\), finishes
in \(((I-1/2)\pi,I\pi)\), and has derivative \(G>0\) at every
half-integer multiple of \(\pi\). Hence exactly \(I\) zeros of
\(u\) occur. The verifier counts \(n+1\) on all subintervals
covering the bracket, including 16 subintervals for order three.
The intermediate value theorem and the nonzero \(\lambda\) prove
the assertion for each row. These are external interval proofs.
