# Sharp angular constant at order two and separation from order one

Use \(\Lambda=-1,\ c=1\), ordered axes and the interval \([-1,1]\).
An order-\(n\) profile includes the affine resonances as in
[the compactness theorem](COMPACTNESS.md). Write \(M_n\) for the
supremum of the angular constant \(K\) at that order and \(K_n\)
for its value at the homogeneous resonance.

**Theorem.** The first three orders satisfy
\[
 \boxed{\displaystyle M_0=K_0<K_1<M_1<K_2=M_2
      =\frac{197641728}{4750104241}<K_3.}
\]
Only the homogeneous order-two resonance attains \(M_2\). Every
order-two non-affine profile has \(K<K_2\). For some \(\delta>0\)
the entire order-two space at \(K\ge K_2-\delta\) is a single closed
disk, with \(K\) critical only at its center. Below its maximum the
fibers in this disk are circles with two affine points and two open
non-affine arcs interchanged by reflection. Section 6 gives the exact
signed counts on this strip at prescribed slope ratio.

We prove a stronger spectral statement. With \(K\ge K_2\) and the
length bounds below, the quadratic form of the mode equation is
strictly negative on a three-dimensional trial space, unless the
profile is the specified homogeneous seed. Two nodes can then be
imposed on the test function at no cost in the sign. The proof is
computer-assisted. Its finite certificate consists of
[the exact polynomial data and algebra checks](verify_order_two.py)
and [a binary64 interval calculation](verify_order_two.cpp).
The replay command is in §5.

## 1. A common phase coordinate

Assume \(K\ge K_2\). Use the
[scalar equations](MATCHING.md#1-logarithmic-variables-and-necessary-bounds)
\[
 Q_{xx}=6G-2,\qquad (Q(\log G)_x)_x=2G-2+P/G,\qquad
 (Q(\log P)_x)_x=2G-P/G+K/(GP^2).
\]
The seed has
\[
 b=\frac5{41},\qquad m=\frac{12}{41},\qquad
 L=2(1-m)=\frac{58}{41},\qquad J=2(1-2m)=\frac{34}{41},
 \qquad G=m,\quad P=mL,\quad Q=b(1-x^2),\quad K_2=m^3L^2J.
\]
Let \(ds=dx/\sqrt Q\), \(s\in[0,\ell]\), \(H=(\pi/\ell)^2\).
We work throughout under the bounds
\[
 \frac25 b\le H\le\frac{21}{20}b. \tag{1}
\]
These hold for every profile of order at most two with \(K\ge K_2\).
Indeed [the two-sided phase estimate](ORDER_PHASE.md) gives them at
order two. Its upper bound uses only \(K\ge K_2\) and its length
bound (4) for the opposite inequality improves at smaller orders.

Set
\[
 X=-\cos(\sqrt H s),\qquad x=F(X),\qquad t=F',\qquad
 d=1-X^2,\qquad w=d\,t'/t,\qquad z=H-b .
\]
Primes in the rest of the proof denote differentiation in \(X\).
Then \(t\) is smooth and strictly positive up to both ends. For
example \(s\) at the left axis is \(\sqrt{1+x}\) times a smooth
positive factor by the simple zero of \(Q\). Thus \(1+X\) is
\(1+x\) times such a factor, and likewise at the right axis.
In particular \(w(\pm1)=0\). Define
\[
 u=\log(G/m),\qquad v=\log(P/(mL)),\qquad e=e^u-1,\qquad
 E_p=3m e+z=3G-1+H.
\]
The change of variable gives
\[
 Q=Hdt^2,\qquad Q_x=Ht(d'+2w),\qquad
 w'=\frac{E_p}H+\frac{Xw-w^2}d. \tag{2}
\]
We have the following uniform box and constraint
\[
 -1<e<29/12,\qquad |w|<7,\qquad v<16/25-2u. \tag{3}
\]
Indeed \(0<G<1\), and at an interior extremum of \(w\) we have
\(w^2\le Xw+C(1-X^2)\le C+w^2/(4C)\) with \(C=42\) by (1).
Finally \(G^2P<1/15\) by [the maximum bound](ORDER_LENGTH.md)
and \(1/(15m^3 L)<\exp(16/25)\) by the first six Taylor terms.

## 2. The trial space and its integrated matrix

For a smooth mode \(W\) write \(Y=Q^2 W\). In the volume coordinate
\[
 Y_{xx}+\mathcal V Y=0,\qquad
 \mathcal V=\frac{16G-2}{Q}-2\left(\frac{Q_x}Q\right)^2 .
\]
This follows directly from the [mode equation](COMPACTNESS.md).
Take
\[
 f=t\,d^2\sum_{i=2,0,1}a_i p_i,\qquad
 p_2=\tfrac54(9X^2-1),\qquad p_0=1,\qquad p_1=4X .
\]
If there are \(n\le2\) nodes, choose a polynomial of degree \(n\)
vanishing there. Completing the square on each nodal interval gives
\[
 \mathcal E=H\int_{-1}^1(f_x^2-\mathcal V f^2)\,dx
   =H\int_{-1}^1(f_x-Y_x f/Y)^2\,dx\ge0 . \tag{4}
\]
The boundary term \(f^2Y_x/Y\) vanishes at the ends and at each
node since \(Y\) vanishes quadratically at the axes and simply at
the interior nodes. The mode is no longer needed once (4) holds.

Write \(-\mathcal E\) as a matrix form in \((a_2,a_0,a_1)\)
integrated with measure \(t\,dX\). Denote by
\(\mathscr D T=(tT)'/t=T'+wT/d\) the total derivative for this
measure. For each pair of degrees set \(p=p_i p_j\),
\(\lambda_i=i(i+7)\), \(\kappa=(\lambda_i+\lambda_j)/2\).
Using \((d^4p_i')'=-\lambda_i d^3p_i\) we obtain the entries
\[
 \big[16G-2-H(4+\kappa)\big]d^3p
 -Hw\left(10d^2d'p+\tfrac12d^3p'\right)-9Hd^2p w^2 . \tag{5}
\]
In fact, differentiating the trial functions gives the entry
\((16G-2)d^3p-2Hd^2(d'+2w)^2p-
 H[(d^2p_i)'+dwp_i][(d^2p_j)'+dwp_j]\).
To this add \(H\mathscr D(2d^3d'p+d^4p'/2)\) to obtain (5).
All total derivatives used here have zero boundary terms.

For every pair **except** \((2,2)\) put
\[
 \Delta=b(18-\kappa)-z(4+\kappa),\quad
 D_p=\tfrac12\int_{-1}^1 d^3p\,dX,\quad
 I_p=D_p(X+1)-\int_{-1}^X d^3p\,dX .
\]
Add \(\mathscr D(\Delta I_p)\) to (5). This replaces
\(\Delta d^3 p\) in the first term by \(\Delta(D_p+w I_p/d)\).
The rest of that first term is \(16m d^3p e\).

For \((2,2)\) define
\[
 \begin{aligned}
 C&=\tfrac{25}8 d^3(99X^4+18X^2+11),&
 Z_0&=225 X^3d^3,\qquad N=m(16d^3p_2^2+3C).
 \end{aligned}
\]
Then \(C'+XC/d=10d^2d'p_2^2+d^3(p_2^2)'/2\) and
\((d Z_0)'=C-22d^3p_2^2\).
Using (2), add \(\mathscr D(H C w-z d Z_0)\) to (5).
This gives the top entry
\[
                      N e-z Z_0 w-9Hd^2p_2^2 w^2 . \tag{6}
\]

## 3. Logarithmic multipliers and elimination of \(v\)

Let \(A,B\) be the even polynomials given at the start of
[the certificate](verify_order_two.py), and put \(T_1=(dA')'\),
\(T_2=(dB')'\). They satisfy the exact identities
\[
 bT_1=(2m-L)A+(2m+L-J)B-N,\qquad
 bT_2=LA-(L+2J)B.
\]
Define
\[
 g=N-2m(A+B),\quad l=-L(A-B),\quad j=-JB,\qquad
 C_u=zT_1+HwA',\quad C_v=zT_2+HwB'.
\]
The verifier checks \(g,l,j>0\), in particular \(B<0\).

To each diagonal add a positive constant \(\eta_i\) times the
following expression, with \(\eta_2=1\)
\[
 -A(2G-2+P/G)-B(2G-P/G+K/(GP^2))
       +H[\mathscr D(dA')u+\mathscr D(dB')v].
\]
Its integral vanishes by the two log equations and integration by
parts. In those equations the differential operator in \(X\) is
\(H\mathscr D(d\,\partial_X)\). Replacing \(K/(GP^2)\) by its lower
bound \(J e^{-u-2v}\) decreases the expression or preserves it.
Using \(P/G=L e^{v-u}\) and the two polynomial identities, the
resulting addition to the \(i\)-th diagonal is
\[
 \eta_i(\Psi-N e),\qquad
 \Psi=g D(u)+l D(v-u)+j D(-u-2v)+C_u u+C_v v,\qquad
 D(s)=e^s-1-s .
\]
Thus \(Ne\) in (6) cancels.

For a scalar lower bound let
\[
 h=l-2j,\qquad \Gamma=(2/l+1/j)/18,\qquad
 q(e)=\frac{(1+e)(e-\log(1+e))}{e^2}.
\]
The second derivative of \(\Psi\) in \(v\) is at least
\(3 e^{-u}l^{2/3}j^{1/3}\ge1/[2\Gamma(1+e)]\), by minimizing
\(l e^{v-u}+4j e^{-u-2v}\) and using weighted arithmetic-geometric
mean on \(1/l,1/l,1/j\). Use the resulting supporting quadratic
at \(v=0\) and minimize for \(v\le16/25-2u\) from (3). This gives
\[
 \begin{aligned}
 \Psi&\ge -\Gamma C_v^2+
             [C_u+\Gamma(2hC_v-C_v^2)]e+\mathcal W e^2+\mathcal C,\\
 \mathcal W&=\frac{l+j-\Gamma h^2+(g-C_u-l-j)q(e)}{1+e},\\
 \mathcal C&=\frac{(2\Gamma[h e-C_v(1+e)]+2u-16/25)_+^2}
                        {4\Gamma(1+e)} . \tag{7}
 \end{aligned}
\]
Indeed the unconstrained minimizer is \(2\Gamma[h e-C_v(1+e)]\),
giving the displayed correction for the constraint. The function
\(q\) increases from \(q(-1)=0\) with \(q(0)=1/2\), by the formula
\(q(e)=\int_0^1 t(1+e)/(1+te)\,dt\).

## 4. The matrix certificate

For each symmetric entry add one further total derivative
\[
 \mathscr D\big(bH(\alpha w^2+\beta w^3)+H d r w+d c\big). \tag{8}
\]
The polynomials depend on the pair of indices and the parameter
band. Every boundary term is zero by \(d=w=0\) at both ends.
For direct reproduction (8) expands using (2) as
\[
 \begin{aligned}
 &bH\frac{w^2}d
       [d\alpha'+2X\alpha+(d\beta'+3X\beta-\alpha)w-2\beta w^2]\\
 &\quad +b(2\alpha w+3\beta w^2) E_p
   +H(dr'-Xr)w+rd E_p+dc'-2Xc+cw .
 \end{aligned}
\]
Call the matrix of (5) after the changes in §2, the diagonal
additions in §3 and (8) the corrected matrix. We use (7) as a
pointwise lower bound once these additions have been made.

The four rows of 74 integers in the Python file, divided by \(10^7\),
give the certificate for the four successive closed intervals of
\(H/b\) cut out by
\[
                  2/5,\quad 19/40,\quad 11/20,\quad 7/10,\quad 21/20.
\]
Each row lists the pairs \((2,2),(0,2),(0,0),(1,2),(1,0),(1,1)\)
in this order. A polynomial is encoded by four Chebyshev coefficients,
of degrees \(0,2,4,6\) for even parity and \(1,3,5,7\) for odd.

* For \((2,2)\) read \(\alpha,\beta,r,c\). For the other two
  diagonals read the scalar \(\eta_i\), then \(r,\alpha,\beta,c\).
  Off the diagonal read \(r,c\) and take \(\alpha=\beta=0\).
* Use odd \(\alpha\), even \(\beta\), parity \(i+j\) for \(r\),
  opposite parity for \(c\). Adjust the constant in \(\beta\) so
  that \(\beta(1)=-\alpha(1)/3\).
* Set \(R=-3/50\) for the first three bands and \(R=z\) in the
  last. Multiply \(r_{22}\) by \(R\), and multiply each \(c\)
  by one factor \(R\) for every occurrence of a degree-two index.

On each of the first three bands, the corrected matrix **before**
applying (7) is affine in \(H\) at fixed \(X,w,e,v\). Hence we
may check both endpoints using (7), covering all intermediate
parameters by convexity. On the last band the entire interval
\(z\in[-3/82,1/164]\) is checked. This gives seven blocks.
Reflection \((X,w)\mapsto(-X,-w)\) conjugates the matrix by
\(\operatorname{diag}(1,1,-1)\), so we take \(0\le X<1\).

**Pointwise claim.** Under (1) and (3) the corrected matrix is
positive definite except possibly at \(w=z=e=0\), where its form
is strictly positive if \((a_0,a_1)\ne(0,0)\) and nonnegative in
all cases.

For this calculation extract from each diagonal in (8) the term
\[
        bH\alpha(1)\frac{w^2}d(2-2Xw+2w^2/3). \tag{9}
\]
Here \(\alpha(1)>0\) and the parenthesis is at least \(1/2\).
The remaining numerator in the first line of (8) is divisible by
\(d\) by parity and the adjustment of \(\beta(1)\). Apart from
(9) and the additions \(\eta_i(\mathcal W e^2+\mathcal C)\), the
matrix using (7) is polynomial in \(w,z,e\). The coefficients in
\(X\) are polynomials except for \(\Gamma\) in (7). The Python
driver generates the exact polynomial terms including \(C_u e\).
The C++ check adds the terms containing \(\Gamma\) by interval
arithmetic. Section 5 proves the claim for this lower matrix.

## 5. Finite verification and rigidity

Run with Python 3 with SymPy and a C++17 compiler supporting
IEEE binary64 and strict floating point.

~~~sh
python3 -B verify_order_phase.py
python3 -B verify_order_two.py
~~~

The second command executes the symbolic identities, writes exact
binary64 enclosures into a temporary include file, compiles the
interval check and runs it. It checks both children of any split.
On replay the seven blocks take respectively 258946, 1031898,
318052, 692840, 767488, 442982 and 2664682 box visits, for a
total of 6176888. Here are details of the verification.

* Every rational coefficient is enclosed using the neighboring
  binary64 numbers, verified by exact rational comparisons and
  written in hexadecimal notation. Arithmetic runs with assertions
  enabled, round-to-nearest, no fast math and no contraction.
  Each rounded result \(a\) of a basic endpoint operation is widened
  outwards by \(2^{-48}|a|+2^{-900}\), covering normal relative
  error at most \(2^{-53}\), rounding in the widening itself and
  subnormal errors. For the \(X\)-polynomials the program uses
  synthetic division to translate to the interval midpoint, then
  interval Horner evaluation.
* The initial boxes use 128 slabs for \(X\in[0,1]\), the two
  halves of \([-7,7]\) for \(w\), and \([-1,0],[0,2.42]\) for
  \(e\). The last block encloses \(z\) by \([-0.03659,0.00610]\).
  On any subbox, bound \(\mathcal W,\mathcal C\) from below using
  (7), monotonicity of \(q\) and the logarithm, and interval
  arithmetic. The square correction may always be replaced by zero.
  If the lower endpoint of \(e\) is \(-1\), the check requires a
  positive lower bound on the numerator of \(\mathcal W\) before
  dividing by the upper bound for \(1+e\).
* To enclose \(\log(1+e)\), extract a power of two so the remaining
  argument \(a\) has \(|t|=|(a-1)/(a+1)|\le 11/32\). Sum
  \(2\sum_{i=0}^{20}t^{2i+1}/(2i+1)\) with remainder
  \(<2^{-63}\), using the same formula at \(t=1/3\) for \(\log2\).
  For \(|e|\le1/512\) compute \(q(e)/(1+e)\) instead by summing
  \(\sum_{i=0}^5(-e)^i/(i+2)\) with error \(<2^{-55}\).
* The main test uses Bernstein control matrices of degrees \(2,4,2\)
  in \(z,w,e\), respectively, omitting \(z\) on the first six
  blocks. For an interval \([a,b']\), the quadratic controls for
  \(1,t,t^2\) have rows \((1,a,a^2),(1,(a+b')/2,ab'),(1,b',b'^2)\).
  In degree four in \(w\), with power coefficients \(f_i\), use
  \(g_{0,0}=f_4\) and
  \[
    g_{r,i}=f_{4-r}+\frac{r-i}r a g_{r-1,i}
                    +\frac{i}r b' g_{r-1,i-1}
  \]
  omitting terms with zero prefactor. This is Horner evaluation
  with degree elevation at each step. In (9), lower the positive
  coefficient using the upper bound of \(d\), and use the worse
  endpoint of \(X\) according to the sign of \(w\). The lowering
  works separately at each \(z\)-control because the parenthesis
  stays positive. Replace \(\mathcal W,\mathcal C\) by their lower
  bounds before taking controls in \(e\). All controls are tested
  for positive definiteness by lowering diagonals and using a
  Schur complement. The matrix is a convex combination of its
  controls with nonnegative Bernstein weights.
* The last block allows a second test, needed around the equality
  case. Lift the form to the five variables
  \((w a_2,z a_2,e a_2,a_0,a_1)\). The driver checks in the last
  block that every polynomial monomial contains at least one
  factor \(w,z,e\) per occurrence of \(a_2\). This also holds in
  the \(\Gamma\) terms since \(C_v=zT_2+HwB'\). Take these factors
  in order \(w,z,e\), leaving remaining powers as interval
  coefficients. For a term in \(a_2^2\) giving two different
  variables the corresponding symmetric matrix entry takes half
  the coefficient. Use (9) on the first lifted diagonal and the
  lower bound of \(\mathcal W\) on the third, discarding the
  nonnegative \(\mathcal C a_2^2\). Retain the diagonal lower
  bounds for the other two degrees. Strict positive definiteness
  by interval Schur complements now implies the claim whenever
  the lifted vector is nonzero, with nonnegativity otherwise.

Thus the corrected matrix has the required pointwise sign.
Integration gives \(0\ge-\mathcal E\ge0\) for the polynomial
chosen in (4). Any nonzero \((a_0,a_1)\) gives strict positivity
and a contradiction, excluding orders zero and one for \(K\ge K_2\).
At order two \(a_2\ne0\), so continuity forces \(w=z=e=0\)
throughout. Then \(t\) is constant and the two interval endpoints
force \(F(X)=X\). We obtain \(G=m,\ Q=b(1-x^2)\), and the scalar
equations give \(P=mL,\ K=K_2\). This proves the rigidity statement.

## 6. Consequences for the first three orders

The [local non-affine sheet](BIFURCATION.md) approaches this value,
so \(M_2=K_2\) also as a supremum over non-affine profiles.
[Compactness above a positive cutoff](COMPACTNESS.md) improves the
order-one exclusion to \(M_1<K_2\), since a sequence reaching
\(K_2\) would have a limit at that order. The strict lower bound
\(M_1>K_1\) follows from the [odd transverse sign](AFFINE_SIGN.md).
Use the [order-zero bound](ORDER_ZERO.md) and strict increase of
the homogeneous levels for the other comparisons.

By compactness again, any small neighborhood of the order-two
seed contains the entire order-two space over \(K\ge K_2-\delta\)
for sufficiently small \(\delta>0\). Apply the
[negative definite Hessian](EVEN_ORDERS.md) and the Morse lemma
on the local sheet. This gives the disk, circles and unique
critical point asserted above. On each such circle below \(K_2\)
there are two affine resonances by the [affine curve
analysis](COMPACTNESS.md#5-global-paths-at-fixed-angular-constant).

Write \(\rho=\log(-Q_x(1)/Q_x(-1))\) and
\(\epsilon=(G_{xxx}/G)(-1)\), valid local coordinates by
[the transverse sign theorem](AFFINE_SIGN.md). Let \(\rho_a(K)>0\)
be the positive affine ratio on the circle. Decreasing \(\delta\)
if necessary, let \(\rho_{\max}(K)>\rho_a(K)\) be its maximum ratio.
The exact counts of oriented non-affine order-two profiles are

| Prescribed ratio | \(\epsilon<0\) | \(\epsilon>0\) |
|---|---:|---:|
| \(0\le\rho<\rho_a\) | 1 | 1 |
| \(\rho=\rho_a\) | 1 | 0 |
| \(\rho_a<\rho<\rho_{\max}\) | 2 | 0 |
| \(\rho=\rho_{\max}\) | 1 | 0 |
| \(\rho>\rho_{\max}\) | 0 | 0 |

For negative \(\rho\) reflect and exchange the signs.
Indeed \(K_2-K\) has positive definite Hessian throughout a small
convex neighborhood. The minimum on each nearby fixed-\(\rho\)
slice is smooth and strictly convex as a function of \(\rho\)
by the Schur complement. Its derivative at zero is zero.
For \(\rho>0\) this minimum lies at \(\epsilon<0\), because the
fixed-ratio derivative of \(K\) at the affine point is negative
by the transverse sign theorem. The minimum is strictly below
the value at \(\epsilon=0\), proving \(\rho_{\max}>\rho_a\).
Strict convexity on the slices gives the table. This argument
gives an existential strip width and leaves the possibility of
further components at lower levels open.
