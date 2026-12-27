# Predecessor and small-amplitude enclosures

[Integer producer](shape_nodes.py) · [Interpolation](shape.py) ·
[Comparison](local.py) · [Field corrections](local.cpp)

Use both signs of a real launch parameter \(t\). The reference on each
of 129 slabs is the degree-four interpolant of seven fields at
\(t=ih,\ -2\le i\le2,\ h=2^{-27}\), with coefficients in units
\(2^{-164}\). The amplitude derivative at zero is the coefficient of
\(t\), without any rescaling. There are **two** applications.

* For \(|t|\le T_0=3.63\,10^{-6}\) the reference begins at
  \(P+tW_1^{\rm tr}+t^2Q_2\), with the first jump charged. The
  [reset](../reset/README.md) comparison uses this polynomial directly.
* For \(|t|\le A=3.63\,10^{-14}\) replace the constant and first
  coefficients of every field by the exact RT solution and its
  variation from \(V\), the true physical growing direction. The initial
  data are \(f+tV+t^2Q_2\). This gives a forcing bound that vanishes
  quadratically, even as \(t\to0\). It is used in the
  [early return proof](../window/README.md).

Here and below \(P\) denotes the raw degree-bounded initial RT wave.
The input density is always one. The exact RT and trial premises are
\(\|f-P\|_\infty<2\,10^{-39}\),
\(\|V-W_1^{\rm tr}\|_{q_w}<105(1.85\,10^{-17})\).
The additional propagation of a general launch perturbation has a
separate homogeneous column.

## From 645 point computations to a polynomial enclosure

Use [the seven integrated residuals](products.md), with speed one.
Let \(p_{fi}\) be the absolute coefficient mass of the term of order
\(i\) in field \(f\), calculated with a common denominator
\(24\cdot2^{164}\) in \(X=t/h\), then divided by \(h^i\) for powers
of \(t\). The eighth field is \(L\) evaluated at the axis. The
stencil rows in the source multiply \((1,X,\ldots,X^4)\) evaluated
at the five nodes to give \(24I\). Charge the jumps of both primary
fields by direct subtraction at each order, starting with the true
coefficients of the designated **polynomial** input.

Each residual has degree at most 32. All coefficients of order
\(j>4\) are bounded by the coefficients \(B_j\) of the unsigned products
from [the phase proof](products.md), setting the speed to one.
Indeed differentiation of a primary field is linear in the field,
and in the integrated moment equations no derivative of a product
remains. If \(r_{ji}\) is the coefficient of \(X^i\) in the remainder
of \(X^j\) modulo \(X^5-5X^3+4X\), then
\(r_{ji}=5r_{j-2,i}-4r_{j-4,i}\) from \(j=5\) on.
For \(0\le i\le4\) the interpolated residual coefficient differs
from the actual one by at most
\[
 \sum_{j=5}^{32}|r_{ji}|h^{j-i}B_j .
\]
Bound the interpolated coefficient by the five certified nodal
errors multiplied by the absolute stencil weights divided by
\(24h^i\). Add the displayed error, obtaining bounds \(b_i\), and
take \(b_j=B_j\) above order four. Store the three numbers
\[
 b_0,\quad b_1,\quad b_*=\sum_{i=2}^{32}T_0^{i-2}b_i
\]
for each residual and jump, rounded up on a \(10^{-70}\) lattice.
This bounds the continuum even well outside the five sample points.

[The range proof](range.md) covers the central field and its
floating-point pad. Enlarge by \(\sum_{i=1}^4 p_{fi}R^i\) for a
requested amplitude radius \(R\), with the corrections below when
applicable. All supersolutions use 1024 radial cells, 4096 original
label cells and a \(10^{-9}\) guard. The terminal vectors bound the
entire last slab, including every time inside its subdivision.

## Uncorrected comparison

With \(d=2\,10^{-25}\), \(8\,10^{-13}\le2\sqrt d\) implies
\[
 b_0+|t|b_1+t^2 b_*
 \le(t^2+d)(b_0/d+b_1/(8\,10^{-13})+b_*).
\]
Use this last coefficient times \(T_0^2+d\) for every rate and jump.
The [common scaling argument](sweep.md) applies at every smaller
amplitude. Divide the resulting forcing column by \(T_0^2+d\) with
upward rounding. Thus the physical reset uses that column times
\(t^2+d\). In [predecessor.json](predecessor.json) the constant and
linear slots are zero because the bound just proved includes them.
The homogeneous input is tested simultaneously with multiplier
\(10^{-11}\). The full path fits the guard and all closed boundary
strips. Eight time subdivisions suffice.

## Exact low coefficients

Let \(P_i\) now denote the vector of seven field coefficients on one
slab. Write \(e_0=B-P_0\), \(e_1=A_1-P_1\), where \(B\) is the exact
background and \(A_1\) its actual variation. Here the subscript on
\(A_1\) means variation, not a radial mean. The three passes for this
case use four time subdivisions.

1. Compare at zero using the full constant charges and the initial
   scalar error \(2\,10^{-39}\). With the achieved local maximum of
   log and scalar error, repeat the constraint estimates on that slab.
   This gives bounds on all seven \(e_0\) fields and the axis value.
   No jump is inserted in the exact solution.
2. Linearize at \(B\), testing the supplied \(P_1\). Inflate each
   first-order residual by the first-order coefficient of the
   difference between its unsigned product with mass series
   \(p+|e_0|\) and the one with \(p\). In this formula \(|e_0|\)
   enters just the constant coefficient. This difference, expanded
   as a sum of monomials with at least one new factor, majorizes the
   signed change. The primary derivative terms do not change.
   The original jumps of \(P_1\) are retained. Initialize the scalar
   discrepancy with the weighted trial error above.
3. For \(\widetilde P(t)=P(t)+e_0+t e_1\), the residuals and
   internal jumps vanish to first order inclusive. Use \(A^2 b_*\)
   plus the sum of the terms of orders 2 through 32 in the unsigned
   product difference for \(p+|e_0|+t|e_1|\) versus \(p\), evaluated
   at \(A\). Every such term is nonnegative. This bounds each charge
   at \(t\) with the common multiplier \(t^2/A^2\). The jump
   differences of order two and higher are unchanged. At launch
   the two exact low coefficients also cancel. Use the enlarged
   field ranges, including both corrections. Applying the common
   scaling argument and dividing the resulting bounds by \(A^2\)
   gives [small.json](small.json). The column for an additional
   weighted perturbation remains independent.

For steps 2 and 3, replacement of an integrated constraint means
replacing the fields **inside the primitive**. This is why there is
no differentiation of an unknown residual. The transport operators
act linearly before converting the density to a logarithm. Their
corrections have degree at most one, hence no contribution to the
high-order budget.

### Why the comparison in step 2 applies to the linear equations

Use as error variables \(((A_{1,L}-P_{1,L})/B_L,A_{1,M}-P_{1,M})\).
The transport derivative of \(1/B_L\) cancels the undifferentiated
linear density term. The equation for the quotient therefore has
the same Jacobian as the log-density equation at \(B\), with density
defect divided by \(B_L\). An additive jump in the density variation
is divided by the same continuous \(B_L\), bounded by the usual
log-jump charge. The enlarged raw boxes contain every true base
field. With these coefficients the constraint bounds in
[sweep.md](sweep.md) dominate their linearized versions. For clarity,
given state error \(r\), use
\[
 |\delta L|\le B_L r,\qquad
 |\delta K|\le e_K+B_Kr,\qquad
 |\delta W|\le(e_W+r+|B_W||\delta L|)/B_L.
\]
Here \(e_K,e_W\) denote the corresponding primitive defect allowances.
For \(N\) differentiate \(K^2N\) and \(A_1(KW)\). The two factors
in the quadratic difference reduce to \(2B_K\); the ranges retained
in the nonlinear bound contain both copies. For \(G\) the linearized
primitive has nonnegative Volterra kernel
\(a=2yB_KB_L B_N^2\). Dividing the solution formula by
\(B_G=\exp\int a\) bounds its error by the primitive defect plus
\(\int |\delta a|\). This also follows by the positive resolvent
on a bounded primitive defect. The bounds \(x/(1-x)\ge x\) and
\(1/(1-e_G)\ge1\) cover these terms. Apply the product rule to the
\(D\) primitive and the cubic \(F\), keeping the signed coefficient
\(6R G N^2-3D\) on \(\delta N\). It is contained in the interval
used for the nonlinear difference. All other terms are dominated
by the same nonnegative sums with the other factors fixed at \(B\).
The force at zero state error and the field bounds at the verified
state error are therefore valid with the same native routine.
This step uses the linear equation on the true base regardless of
the size of the proposed first-order fields.

The largest zero and first corrections of the two primary fields
are below \(2\,10^{-32}\) and \(8\,10^{-14}\), respectively.
The corrected forcing response in either state variable is below
\(4.8\,10^{-8}t^2\). The later physical comparison uses that error
on the pure input and a separate homogeneous comparison between exact
solutions for the remaining initial discrepancy.
