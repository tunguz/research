# The unique connection from \(A_+\) to \(E_+\) at zero angular constant

We sharpen the finiteness result of
[TAIL_ZERO.md, §1](TAIL_ZERO.md#1-complete-limiting-trajectories).
There is **exactly one** trajectory \(A_+\to E_+\) up to time
translation. The intersection of the unstable surface of \(A_+\)
and the stable hypersurface of \(E_+\) is transverse. In particular
the zero of \(\Phi(z,0,0,0)\) in
[the outgoing test](TAIL_ZERO.md#the-outgoing-analytic-equation)
is simple.

This is a computer-assisted proof. The finite certificate is
[verify_tail_connection.py](verify_tail_connection.py), run by
`python3 -B verify_tail_connection.py` without optimization. It
uses just integers with outward rounding for enclosures and
exact rational arithmetic for a polynomial check. The proof
below specifies the inequalities verified by the certificate,
including its error and tail bounds. There is no inference
from numerical sampling.

## 1. The polynomial system and its two coordinate choices

Use \(t=\sqrt2 s\) and distinguish the new variables \(R,V,p\)
from those in TAIL_ZERO. In terms of the state there take
\[
     R=r/(2\sqrt2),\qquad V=f/\sqrt2,\qquad p=(2f+b)/\sqrt2 .
\]
Set \(J=0\). The energy gives \(L=4-6G+4Rp-2Z\) where
\(Z=p^2-3pV+3V^2\). With a dot denoting \(d/dt\), (2)–(3)
of that note become
\[
 \boxed{\begin{aligned}
  \dot G&=GV, & \dot V&=1-2G+R(2p-V)-Z,\\
  \dot R&=(3G-1)/2-R^2, & \dot p&=Rp-Z .
 \end{aligned}}                                                \tag{1}
\]
Conversely the formula for \(L\) gives \(\dot L=(p-3V)L\)
by differentiation in (1). Thus positive \(G,L\) propagate,
and (1) reconstructs the original state. We have
\[
 \frac{d}{dt}\log(G^3L)=p,\qquad
 A_+=(1,0,1,1),\quad E_+=(1/2,0,1/2,0)
\]
in the order \(G,V,R,p\). Any desired connection satisfies
on the entire line
\[
               G\le1,\qquad p\ge0,\qquad 8G^3L\le1 .           \tag{2}
\]
Indeed the log equation for \(G\) excludes an interior maximum
at or above one. The quantity \(p/q\) for \(q=\sqrt Q\)
is nonincreasing, with limit zero on the right since
\(\dot q=Rq\). This gives the other two bounds.

### Initial chart at \(A_+\)

Put \(Y=(G-1,V,R-1,p-1)\) and \(\nu=(\sqrt5-1)/2\).
Then \(\dot Y=MY+\mathcal B(Y,Y)\), where
\[
 M=\begin{pmatrix}0&1&0&0\\-2&2&2&0\\3/2&0&-2&0\\0&3&1&-1\end{pmatrix}.
\]
For arguments \((g,v,r,h),(G,V,R,P)\), set
\(T=3(h-v)V-hP\). Then
\[
      \mathcal B=(gV,\ r(2P-V)+T,\ -rR,\ rP+T).
\]
The max-norm bounds are \(\|M\|\le6,\ \|\mathcal B\|\le10\).
The eigenvalues are \(\nu,1,-1-\nu,-1\). Use the power series
\[
 Y(t)=\sum_{i+j\ge1} C_{ij}(a e^{\nu t})^i(b e^t)^j,\quad
 C_{10}=-\left(1,\nu,\frac{3}{2(\nu+2)},\frac32\right),
 \qquad C_{01}=\left(1,1,\frac12,\frac74\right).                 \tag{3}
\]
The coefficients for degree at least two are determined by
\[
  ((i\nu+j)I-M)C_{ij}
      =\sum_{k+\ell\ge1,\ (i-k)+(j-\ell)\ge1}
         \mathcal B(C_{k\ell},C_{i-k,j-\ell}),
\]
summing over nonnegative indices. The matrices are invertible
since \(2\nu>1\). Convergence on the closed polydisk of
radius \(5/32\) is verified in §3.

Every connection occurs on the edges
\[
  a=1/8,\quad 0<b\le1/8,\qquad\text{or}\qquad
  b=1/8,\quad 0<a\le1/8,                                     \tag{4}
\]
at \(t=0\) after time translation. Indeed (3) gives the entire
local unstable surface by its two independent eigendirections
and convergence to \(A_+\) in negative time. One can also obtain
this directly by the bounded backward contraction with the two
positive eigencoordinates at the cut as in
[the two-amplitude construction](ADS_COMPONENTS.md#two-analytic-amplitudes).
The two parameters in (3) map diffeomorphically to those
coordinates near zero. By the leading terms \(G-1=-a e^{\nu t}
+b e^t+O(e^{2\nu t})\) and \(L=2b e^t+O(e^{2\nu t})\),
one needs \(b>0,\ a>0\). In fact \(\dot L/L=1+O(e^{\nu t})\)
at that end, so the leading coefficient of positive \(L\)
is strictly positive. The case \(a=0\) would give \(G>1\).
Translating time multiplies the two amplitudes by the
corresponding exponential factors, proving (4) since the
series defines the solution up to these edges.

### Final chart at \(E_+\)

Set
\[
  u=G-\tfrac12-p/3,\quad v=V-p/3,\quad
  w=R-\tfrac12-(u-v)/2-p/3,\quad e=2u+v/4.
\]
In \(X=(e,v,w,p)\) coordinates (1) has the form
\[
   \dot X=
   \begin{pmatrix}
   -1/4&15/16&0&0\\-1&-1/4&0&0\\0&0&-1&0\\0&0&0&1/2
   \end{pmatrix}X+\mathcal N(X,X),
             \qquad \|\mathcal N\|_{\max}\le5 .                \tag{5}
\]
Here \(\mathcal N\) is symmetric bilinear. The certificate
checks this bound by recovering the entire affine Jacobian
of (5) in rational arithmetic. With \(g=G-1/2=u+p/3\),
\[
  8G^3L-1=-24g^2-64g^3-48g^4+
          (1+2g)^3(2p+4pw+2pu+2p^2/3-6v^2).                \tag{6}
\]
This follows by substitution of \(L\) in (1).

## 2. A small block and an expanding cone

Use
\[
  S=(e^2+15v^2/16+w^2)^{1/2},\qquad
  D_0=\max(S,|p|),\qquad \delta=1/100 .
\]
The closed block \(D_0\le\delta\) has strictly inward
derivative on \(S=\delta\) and strictly outward derivative
on each of \(p=\pm\delta\). Indeed \(|X|_\infty\le1.04 D_0\)
and (5) gives, with upper right derivatives where necessary,
\[
  \dot S\le-S/4+10D_0^2,\qquad
             |\dot p-p/2|\le6D_0^2 .                          \tag{7}
\]
An orbit staying in the block forever tends to \(E_+\).
For if \(d=\limsup_{t\to\infty}D_0(t)\), forward integration
of the first inequality gives \(\limsup S\le40d^2\).
Backward integration of the second using bounded \(p\)
gives \(\limsup|p|\le12d^2\). Thus \(d=0\).

A connection entering the block cannot leave it.
It cannot exit at \(p=-\delta\) by (2). At \(p=\delta\)
we have \(|v|\le0.0104,\ |u|\le0.0063,\ |g|<0.01\).
By (6) the negative terms are bounded below in sum
by \(-0.0025\) in the first group and
\(2p+4pw+2pu+2p^2/3-6v^2>0.018\) in the second
parenthesis. Thus \(8G^3L>1\), again impossible.
Moreover any interior initial point with \(p<0\)
must exit through \(p=-\delta\), since \(p/q\) decreases
and \(R\) stays strictly positive while inside. A point
with \(8G^3L>1,\ p>0\) must exit through \(p=\delta\).
In fact \(p\) cannot first become zero inside while
\(8G^3L>1\), by (6) at \(p=0\), and as long as it is
positive \(8G^3L\) increases. Staying forever would
contradict convergence to \(E_+\).

For differences of two solutions inside the block, write
\(\Delta S\) for the norm \(S\) of the **difference** of
their stable coordinates. The cone
\(\Delta p\ge\Delta S,\ \Delta p>0\) is strictly invariant
for increasing time and
\[
                   \frac{d}{dt}\Delta p\ge0.39\,\Delta p
                    \qquad\text{in the cone}.                 \tag{8}
\]
The same holds for variational fields. Indeed the max norm
of the nonlinear difference in the cone is at most
\(10(1.04)^2\delta\,\Delta p<0.11\Delta p\) by (5).
At equality \(\Delta S=\Delta p>0\) its contribution to
the derivative of \(\Delta S\) is less than
\(0.20\Delta p\), while the linear contribution is at
most \(-\Delta S/4\). The strict cone condition also
integrates along any parameter interval whose tangent
vectors satisfy it, by the triangle inequality for \(S\).

### What the finite certificate proves

In the first edge of (4) use the closed bracket
\[
       b=c+2^{-29}\zeta,\qquad -1\le\zeta\le1,\qquad
       c=2^{-128}\left\lfloor
              2^{128}\frac{945850283}{10^{11}}\right\rfloor .
\]
The certificate verifies the following statements.

* On the second edge and on the two closed parts of the first
  edge outside the interior of this bracket, (2) fails at
  some finite time. This uses respectively 7, 64 and 227
  covering subintervals. The checks include the edge endpoints
  with one zero amplitude.
* At time 18 the entire bracket is inside \(D_0<\delta\).
  The left endpoint has \(p<0\), the right endpoint has
  \(8G^3L>1,\ p>0\), and the derivative in \(\zeta\)
  is strictly inside the cone throughout the bracket.

By (7) the two exit sets are open in the bracket and have
opposite endpoints. Connectedness therefore supplies a point
which stays forever and converges to \(E_+\). Positivity of
\(G,L\) follows from the incoming chart and (1), and \(G<1\)
by the maximum argument in §1. This constructs a connection
in the required state space. Two such points are impossible by
(8) since both would stay in the bounded block. The derivative
of the edge orbit at this point grows by (8), so it is not
tangent to the stable hypersurface. Tangent vectors to that
hypersurface decay by the stable graph construction, as in
[the tail graph proof](TAIL_STABILIZATION.md#2-a-scalar-analytic-function-independent-of-n).
The edge is transverse to the flow on the unstable surface
since the positive \(a\) has been fixed. This proves both
uniqueness and transversality. Flowing to the transverse
\(L=s_0\) section preserves the latter, proving the simple
zero assertion.


## 3. Reproduction and justification of the certificate

Here are the error bounds used in
[the accompanying program](verify_tail_connection.py).
The underlying denominator is \(D=2^{128}\). Except when
an explicit extra factor is present, an integer \(m\)
represents \(m/D\). Integer division rounds down, and
`up(m,d)` rounds \(m/d\) up, defaulting to \(d=D\).
All intervals include their endpoints.

### Series and parameter intervals

The procedure `prepare` computes (3) through total degree
32 by ordinary interval arithmetic, enclosing \(\nu\) by
integer square root. For the inverse in the recurrence write
\(\ell=i\nu+j\) and denote the right side by \(F_1,\ldots,F_4\).
Then the first coordinate is
\[
     \frac{F_2+(\ell-2)F_1+2F_3/(\ell+2)}
          {\ell^2-2\ell+2-3/(\ell+2)} .
\]
The other coordinates follow directly. All interval divisors
are checked positive.

In the norm summing the coefficient max norms weighted by
\((5/32)^{i+j}\), let \(m_k\) bound the mass of the computed
terms of degree \(k\), \(m=\sum m_k\), and
\(B_*=\sum_{i+j>32}m_i m_j\) using only these terms.
The certificate checks for \(T=\lceil10^{-20}D\rceil/D\)
\[
    33\nu\ge20,\quad
    10(B_*+2mT+T^2)<14T,\qquad 20(m+T)<14.
\]
Since \(\|M\|\le6\), the coefficient inverses beyond
degree 32 have norm at most \(1/14\) by a geometric
series. Thus the recurrence projected to the unknown
tail contracts the ball of radius \(T\) into itself.
This proves the convergence and uniform tail estimate
used in §1. All subsequent evaluations are strictly
inside the radius, being on disks of parameter radius
at most \(5/32\) and real center at most \(1/8\), with
the **sum** of center and radius bounded by \(5/32\).
The absolute convergence bound suffices at equality.

Fixing the appropriate amplitude to \(1/8\) leaves a
polynomial \(\sum d_j y^j\) with interval coefficients.
The program checks
\(\sum_{j\ge2}\binom j2\|d_j\|_\infty (5/32)^{j-2}\le16\).
Use an interval \(y=c_0+\ell_0\zeta,\ -1\le\zeta\le1\)
on an edge. We require \(c_0\ge0,\ c_0+2\ell_0\le5/32\).
The procedure `initial` takes lower endpoints of the interval
evaluations for the central value and the coefficient of
\(\zeta\), with the base equilibrium added. On the complex
disk \(|\zeta|\le2\) the error is at most
\(3d_0^*+64\ell_0^2+T\), where \(d_0^*\) is the maximum
interval width in the two evaluations. This is the Taylor
remainder bound plus the series tail. Multiplication by
3 bounds the resulting component errors in \(X\), since
the transformation from the original variables to \(X\)
has matrix max norm 3.

### Taylor propagation

At a step of length \(h=1/8\) use normalized time
\(0\le\tau\le1\). We propagate an affine expression in
\(\zeta\) with a remainder bounded on \(|\zeta|\le2\).
In the variables \(G,V,R,p\) let the trial expression be
\(A(\tau)+\zeta B(\tau)\), with vector polynomials of degree
\(M_0=19\), starting from the previous affine data.
Write \(F\) for (1). In `polynomials` the coefficients
\(A_{k+1},B_{k+1}\) are respectively the degree \(k\)
coefficients of
\[
       \frac{hF(A)}{k+1},\qquad
       \frac{h\,DF(A)B}{k+1},
\]
rounded down to the grid. The convolution uses products in
units \(1/D^2\), with a single integer division for each
new component. In particular the derivative of \(-Z\)
is calculated as the convolution of
\[
            3[(B_p-2B_V)A_V+B_V A_p]-2B_p A_p,
\]
using subscripts here for vector entries. The step returns
the affine data \(A(1),B(1)\).

Write \(a_k,b_k\) for the max norms of the polynomial
coefficients. Before the quadratic term in \(\zeta B\)
is included, a bound on the normalized-time residual in
\(X\) is
\[
  \mathcal E=3\left[
  \frac{3M_0(M_0+1)}{2D}+
    h\left(2(a_{M_0}+2b_{M_0})+
      10\sum_{i+j\ge M_0}a_j(a_i+4b_i)\right)\right].          \tag{9}
\]
Indeed the first term accounts for the two rounded
derivatives through degree \(M_0-1\), including the
factor \(|\zeta|\le2\). The linear coefficient matrix
of the **unshifted** field (1) has norm at most 2.
The quadratic coefficient bound is 10, with both
variational cross terms. These bound every omitted
coefficient in degrees \(M_0,\ldots,2M_0\). The initial
factor 3 accounts again for the coordinate change.
The cumulative sum in the program evaluates this upper
bound with outward rounding.

For propagation of the remainder, denote by \(X_A\)
and \(X_B\) the transformed polynomials, the latter
using only the linear part of the coordinate change.
The procedure `transform` returns **12 times** the exact
transformed values. Write the true solution as
\[
                 X_A+\zeta X_B+E .
\]
The Jacobian \(J\) of (5) is affine. The program stores
the coefficients of \(2304J\). The check `check_jacobian`
computes the exact field multiplied by 12 using
\(G=1/2+e/2-v/8+p/3,\ V=v+p/3,\ R=1/2+e/4-9v/16+w+p/3\).
Centered unit differences are exact first derivatives
of a quadratic. Evaluation at zero and the four unit
vectors therefore verifies all affine coefficients of
\(2304J\), by multiplying the differences by
\(2304/(2\cdot12)\). Half the row sum of absolute
nonconstant coefficients of \(J\) bounds the symmetric
bilinear norm in (5).

In `enclose` take upper bounds \(d_i\) on the real
diagonals of \(hJ(X_A)\) and \(c_{ij}\) on absolute
off-diagonals, using \(X_A(0)\) and the sums of absolute
remaining coefficients in each component. Let \(B_*\)
now bound \(2\sup|X_B|_\infty\), again using sums of
absolute coefficients. Suppose provisionally
\(|E_i(\tau)|\le H_i\) on a time segment, with
\(|E_i(0)|\le r_i\). Then on that segment
\[
 \frac{d^+}{d\tau}|E_i|\ \le\ d_i |E_i|+F_i,\qquad
 F_i=\mathcal E+5h(\max H_i+B_*)^2+\sum_{j\ne i}c_{ij}H_j .
\]
This uses real \(X_A\) and applies to complex \(E,\zeta\).
The square includes the previously omitted quadratic
term in \(\zeta X_B\). Thus an upper bound at time 1 is
\[
        r_i e^{d_i}+ F_i (e^{d_i}-1)/d_i                       \tag{10}
\]
with the quotient continued at zero. The scalar bounding
solution is monotone, so the larger of the initial value
and (10) bounds the whole step. For \(|d_i|\le1\) the
upper polynomial bounds
\(1+d_i+3d_i^2/4,\ 1+d_i/2+d_i^2/4\) for these two factors
follow by the absolute exponential series beyond the
linear term. If a diagonal fails the size check the step
does not certify an enclosure.

The program accepts only when both the initial value and
the outward-rounded upper bound (10) are strictly less
than \(H_i\) for each \(i\). A first exit is then impossible,
and the endpoint bounds become the next \(r_i\). The
iterations looking for \(H_i\) affect efficiency only.
Failure to prove a bound causes subdivision or failure
of the certificate. The bound prevents finite-time
blowup on the complex parameter disk, so the analytic
ODE also gives holomorphic dependence on its interior.

### Branching, exclusions and the cone check

The procedure `exterior` bisects a closed interval into
two covering closed intervals whenever certification
is inconclusive. A branch is accepted only if the
finite-time test excludes **the whole interval**.
When a midpoint is rounded down, the half-width is taken
from the upper endpoint, so rounding can only enlarge
the tested interval. The tests of (2) use the affine
expression for \(|\zeta|\le1\) plus its certified errors.
In the third test let \(p_\pm\) bound \(p\), \(g_-\) bound
\(g\) from below and \(g_*,u_*,v_*,w_*\) bound the four
absolute values in (6). With \(p_->0,\ g_->-1/2\), put
\[
       T_0=2p_- -4p_+ w_* -2p_+ u_* -6v_*^2 .
\]
The test requires \(T_0>0\) and
\((1+2g_-)^3 T_0>g_*^2(24+64g_*+48g_*^2)\).
It implies \(8G^3L>1\) by (6). The bracket endpoints
at time 18 use the same tests with their own affine
values and the error on the entire disk.

Finally by Cauchy's inequality the component derivative
\(\partial_\zeta E_i\) at every real \(|\zeta|\le1\)
is bounded by the same certified component error on
\(|\zeta|\le2\). Use circles of radius approaching one
from below. Thus `middle` checks \(D_0<1/100\) on
the bracket and the strict derivative cone of §2
using just the endpoint affine coefficients and
errors. In both checks the larger ordinary Euclidean
norm may replace the weighted stable norm for an upper
bound. This completes the certificate proof.
