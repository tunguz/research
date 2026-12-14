# The angular gap that a detached component would require

Work on \([0,1]\) with \(\Lambda=-1,\ c=1\) and ordered axes.
Write \(k_L=Q'(0),\ k_R=-Q'(1),\ \kappa=\min(k_L,k_R)\).
Everything in the following test is determined by \(K\), the
two slopes and the order \(n\). Put
\[
 \begin{gathered}
 m=(2-k_L-k_R)/6,\qquad a=(k_L-k_R)/2,\qquad
 G_0=m+a(2x-1),\\
 K_0=8m(m^2-a^2)(1-2m)((1-m)^2-a^2),\qquad
 \delta=1-K/K_0 .
 \end{gathered}
\]
Here \(G_0,K_0\) are the affine comparison with the same slopes.
The [angular theorem](ADS_ANGULAR.md) gives \(0<\delta<1\) for
non-affine profiles.

**All-order attachment test.** There is an absolute constant
\(c>0\) such that for every non-affine solution
\[
              \boxed{\quad \delta<c(n+1)\kappa
                       \quad\Longrightarrow\quad
                       \text{attachment to Kerr}.\quad}           \tag{1}
\]
Attachment means that the component of the ordered non-affine
solution has a regular affine profile in its closure at positive
\(K\). In fact the angular projection is regular at such solutions,
with the possible exception of the unique maxima at sufficiently
high odd orders. The same conclusions hold if \(G\) is sufficiently
close in **uniform norm** to any affine function, independently of
order and \(K\), by §4.

**Size of the gap.** If there are detached profiles of arbitrarily
high order, every such profile at sufficiently high order satisfies
the matching upper and lower estimates
\[
 \boxed{\displaystyle
  \int_0^1(G-G_0)^2\,dx\ \asymp\ \delta\
  \asymp\ (n+1)\kappa\ \asymp\ (n+1)e^{-(n+1)d(K)} .}            \tag{2}
\]
The constants in \(\asymp\) are strictly positive and uniform.
Here \(d(K)=\pi\gamma/\omega\) uses the upper equilibrium as in
[the fixed-level tail theorem](FIXED_K_TAIL.md).
The same estimates hold for any high-order non-affine angular
critical point other than the unique maximum.
In particular separation by an **unscaled** positive angular gap
across all orders would already imply that at most finitely many
orders could have detached components. No such separation is proved
here. The constants in (1) and (2) are existential.

**Subsequent result.** The [high-order proof](FULL_PROJECTION.md)
now precludes the hypothesis of (2) for detached components.
Taking the minimum of the fixed-order bounds over the remaining
orders gives [uniform separation](FULL_PROJECTION.md#uniform-separation-at-all-orders)
by an unscaled angular gap and in mean absolute error.

The new ingredient is the factor \(n+1\) in (2). Each unit of
proper distance on the long segment contributes comparable squared
deviation in volume coordinates. The proof below also bounds the
angular gap above by the same scale. It uses the high-order
estimates already in the repository and is outside Lean.

## 1. Two comparisons for the angular gap

Denote the affine comparison by a subscript zero and use
\(L=P/G,\ J=K/(GP^2)\). The following global estimate holds:
\[
          \int_0^1(G-G_0)^2\,dx
                  \le \tfrac45\big((K_0/K)^{1/3}-1\big).         \tag{3}
\]
Indeed put \(\Delta=(K_0/K)^{1/3}-1\). At \(a=0\) the
[Hölder estimate](INTERIOR_ENDS.md#1-quantitative-stability-of-the-angular-inequality)
gives \(\int(G-m)^2/G\le m\Delta\), and \(G<1\).
Otherwise reflect for \(a>0\), put \(r_0=m+a<1/2\), and use
the transport coordinate \(z\in[m-a,r_0]\) and \(B\) in the
same proof. Put \(A=\sqrt{\Delta-B},\ C=\sqrt{3B/2}\).
That argument gives
\[
 \int\frac{(G-z)^2}{Gz}\le A^2,\quad
 \int|G-z|\le\sqrt{m r_0}\,A,\quad
 \|z-G_0\|_\infty\le a(A+C).
\]
Thus \(\int(G-z)^2\le r_0 A^2\). Use \(a\le1/4\) and
\(\sqrt{m r_0}\le\sqrt{1/8}\le17/48\) to bound the full square by
\[
 \tfrac12 A^2+\tfrac{17}{96}A(A+C)+\tfrac1{16}(A+C)^2
                    \le \tfrac45(A^2+2C^2/3)=\tfrac45\Delta.
\]
The difference of the last two quadratic forms is positive definite.

For the reverse estimate, restrict to a closed angular band inside
\(0<K<32/729\). There is a uniform constant such that
\[
                \delta\ \lesssim\
          \|G-G_0\|_2^2+\|P-P_0\|_2^2 .                          \tag{4}
\]
The actual \(G,P\) have common positive lower and finite upper
bounds there by the [axis and compact state estimates](FIXED_K_TAIL.md#1-the-middle-of-a-long-profile).
The same holds for their affine comparisons by \(K_0\ge K\), the
affine formula and \(P_0=G_0+(m^2-a^2)(1-2m)/G_0\). Derivatives
of these two affine comparison functions are uniformly bounded.

To see the quadratic cancellation, set
\[
 v=\int_0^x L,\qquad f=6G/L,\qquad q=J/L=K/P^3 .
\]
Compare \(f,q\) at the **same** \(v\) with the reference densities
\(f_0,q_0\), using \(v_0=\int_0^x L_0\) on that profile.
Their ranges of the independent variable coincide. In estimating
\(q-q_0\) directly from \(K/P^3\) a difference of angular constants
would occur. Avoid this by first using
\[
          \int J\,dx=\int J_0\,dx=2-4m,
   \qquad K=\frac{2-4m}{\int (GP^2)^{-1}\,dx}.
\]
It follows that \(|K-K_0|\lesssim\|G-G_0\|_2+\|P-P_0\|_2\).
Also \(\|v-v_0\|_\infty\lesssim\|L-L_0\|_2\), and both inverse
maps have bounded Lipschitz constants. Changing variables and
using the uniform bound on the reference derivatives gives
\[
 \|f-f_0\|_{L^2(dv)}+\|q-q_0\|_{L^2(dv)}
                   \lesssim\|G-G_0\|_2+\|P-P_0\|_2 .
\]

Now take the second primitives \(A_1,B_1\) of \(f-f_0,q-q_0\)
in \(v\), with zero value and derivative at zero. They vanish
quadratically at both ends by the
[six fixed integrals](ADS_ANGULAR.md#1-the-six-fixed-integrals)
in the untranslated \(v\) coordinate. These integrals also apply
when \(a=0\), by integrating the polynomial system with \(dv=Ldx\)
directly. The last, bilinear integral gives exactly
\[
       \int(q_0 A_1+f_0 B_1)\,dv=-\int(f-f_0)B_1\,dv .
\]
Expand
\(K^{1/6}=\int(f^3 q/216)^{1/6}\,dv\)
to first order around the reference densities. The Hessian is
bounded on the common compact positive rectangle. The linear term
divided by \(K_0^{1/6}\) equals
\[
  \int\left(\frac{f-f_0}{12G_0}
          +\frac{G_0P_0^2}{6K_0}(q-q_0)\right)dv
    =\int S_0(q_0 A_1+f_0 B_1)\,dv .
\]
This is integration by parts twice with the
[second moment weight](INTERIOR_SUPPORT.md#a-strictly-monotone-weight-at-order-zero).
In fact \(S_0=(2a)^2/(6K_0)\) is **constant** and uniformly
bounded. This also follows by applying
\(\partial_v=(2aG_0/P_0)\partial_{G_0}\) twice to the two
weights, with zero derivatives at \(a=0\). The last bilinear identity and
\(\|B_1\|_2\lesssim\|q-q_0\|_2\) in \(v\) give (4).
On this band (3) also gives \(\|G-G_0\|_2^2\lesssim\delta\) since
\(K/K_0\) stays bounded below.

## 2. The estimate on a long segment

Fix a compact angular band in the open range, and use the extreme
region of the [band theorem](TAIL_BANDS.md#1-uniform-analytic-data-at-a-positive-extreme).
Reflect to make \(k_L=\kappa<k_R\). In this region
\(\log(k_R/\kappa)=(n+1)d(K)+O(1)\). Write
\[
 w=\kappa^3|W(0)|,\qquad W=G'''/G,\qquad
 \gamma=\sqrt{3m_+-1},\quad \omega=\tfrac12\sqrt{25-35m_+},
\]
where \(m_+\in(1/3,1/2)\) is the upper homogeneous root at \(K\).
As above \(d(K)=\pi\gamma/\omega\). We prove the stronger estimate
throughout this region, including profiles approaching a resonance:
\[
          \|G-G_0\|_2^2\ \asymp\ \delta\
             \asymp\ (n+1)\kappa w^2 .                            \tag{5}
\]

Use proper distance \(s\) with \(x_s=q=\sqrt Q\) from the left,
reusing \(q\) independently of §1. Write
\(r=Q_x/q,\ v=(\log G)_s,\ \Gamma=(q^2 G_{xx}/G,q^3 W)\).
There is a long middle interval of length \(T\), with bounded pieces
at either end. Take its left cut as time \(\tau=0\).
By the [single long side estimates](FIXED_K_TAIL.md#one-long-side-or-two)
and the [uniform endpoint cuts](TAIL_STABILIZATION.md#1-limit-data-at-the-smaller-axis),
\[
 \begin{split}
 T&=(n+1)\pi/\omega+O(1),\\
 \int_0^T (|r-2\gamma|+|v|+|G-m_+|)\,d\tau&\le C,\qquad
 q(\tau)\asymp\kappa e^{\gamma\tau}.
 \end{split}                                                     \tag{6}
\]
In the integral estimate one uses the smooth inverse from the
coordinates \(r,(\log(G^2P))_s,\Gamma\) near the equilibrium.
The \(q\) comparison follows by integrating \(q_s=rq/2\) and
using the left cut in unit-slope normalization. At the right cut
\(q(T)\asymp k_R\) by the right germ. The two end pieces occupy
volume lengths \(O(\kappa), O(k_R)\). The middle length in volume
is comparable to \(\kappa e^{\gamma T}\asymp k_R\) by integrating
\(q\). Thus \(k_R\asymp1\) since the total is one, and
\(\kappa\asymp e^{-(n+1)d(K)}\).

The exact equation on the middle is
\[
 \Gamma_s=
 \begin{pmatrix}r-v&1\\-10G&-3r/2\end{pmatrix}\Gamma .
\]
The constant matrix at the limiting state has eigenvalues
\(-\gamma/2\pm i\omega\). Conjugate it to a scalar plus a rotation
generator by a change of basis with uniformly bounded condition
number. After removing the exponential and rotation, the remaining
coefficient has bounded \(L^1(ds)\) norm by (6). Gronwall in both
directions gives
\[
                      |\Gamma(\tau)|\asymp w e^{-\gamma\tau/2}.  \tag{7}
\]
Here \(|\Gamma(0)|\asymp w\) at the left cut follows by first
going a small fixed proper distance from the axis in unit-slope
normalization. The divided regular mode has value one at that axis
and stays bounded away from zero at this short distance uniformly
by the regular integral equation. The relation
\(10G_{xx}=-Q W_x-3Q_xW\) bounds the other entry. The transfer
from there to the cut has bounded coefficients on bounded time.
The same comparison holds from the other end with \(k_R^3|W(1)|\)
and \(|\Gamma(T)|\). In particular (7) is a vector estimate and
does not assume a lower bound on an oscillating scalar at its zeros.

For any affine function \(l(x)\) let \(u=G-l,\ b=u_s\). Then
\[
                    u_s=b,\qquad b_s=rb/2+G\Gamma_1 .
\]
On every full unit subinterval starting at \(\tau=t\),
\[
                   \int_t^{t+1} u^2\,d\tau\ \gtrsim\
                                             |\Gamma(t)|^2 .     \tag{8}
\]
Indeed the four-dimensional system for \((u,b,\Gamma)\) is
linear with a precompact family of continuous coefficients on
unit intervals, by the compact state and the smooth proper-distance
equations. Normalize its initial four-vector to unit norm. A
sequence with integrals going to zero would have a limiting solution
with \(u=0\), hence \(b=0,\Gamma_1=0\) since \(G>0\), then
\(\Gamma_2=0\) by the first row. This contradicts normalization.
This proves (8) even with the squared initial norm on its right.
By (6)–(7), after multiplying by the volume weight \(q\), every
such unit contributes at least a constant times \(\kappa w^2\).
Adding disjoint units and using (3) proves the lower bounds in (5).

## 3. Matching the upper bound

The same transport estimates give a pointwise bound all the way
to the axes:
\[
              |G_{xx}(x)|\ \lesssim\
                       w\sqrt{\kappa}\,(x+\kappa)^{-5/2}.         \tag{9}
\]
Indeed \(x+\kappa\asymp q\) in the middle by integrating (6)
up to that point and including the left end piece. Apply (7) to
\(q^2G_{xx}/G\). On the left end piece the unit-slope regular
mode bound used above gives \(O(w/\kappa^2)\) for \(G_{xx}\).
On the right end piece it gives \(O(|\Gamma(T)|/k_R^2)
=O(w\sqrt\kappa)\). These bounds apply throughout the fixed
pieces by bounded-time transfer after the short axis germs.

Take \(l\) to be the affine tangent to \(G\) at \(x=1\).
Integrating (9) back from one gives
\[
 |G-l|+(x+\kappa)|G_x-l_x|
                  \lesssim w\sqrt\kappa\,(x+\kappa)^{-1/2}.
\]
The \(L^1\) norm of \(G-l\) is \(O(w\sqrt\kappa)\).
Since \(G_0\) matches the two moments \(\int G,\int xG\), the
two coefficients of \(G_0-l\) are \(O(w\sqrt\kappa)\). Thus the
same pointwise bound holds with \(G_0\) replacing \(l\).
Integrating \(Q_{xx}-Q_{0,xx}=6(G-G_0)\) from the common left
data gives, with \(y=x+\kappa\),
\[
 |Q_x-Q_{0,x}|\lesssim w\sqrt\kappa\, y^{1/2},\qquad
 |Q-Q_0|\lesssim w\sqrt\kappa\, y^{3/2}.
\]
Both profiles have \(|Q_x|\lesssim y,\ Q\lesssim y^2\) since
their second derivatives are bounded. Also \(w\) is bounded by
the compact unit-slope germs, so \(|G_x|\lesssim 1/y\).
Use
\[
              P=2G(1-G)+Q_xG_x+QG_{xx}-QG_x^2/G
\]
and the same formula for the comparison. The displayed bounds
term by term give
\[
       |P-P_0|+|G-G_0|\lesssim w\sqrt{\kappa/y}.
\]
The integral of \(1/y\) over the unit interval is
\(\log(1+1/\kappa)=O(n+1)\). Squaring and integrating, then
applying (4), completes the upper bound in (5).

## 4. Separation in the uniform norm

There is a second, simpler all-order consequence. For some \(c_0>0\)
independent of order and \(K\), every non-affine solution satisfying
\[
                 \|G-G_0\|_\infty<c_0                              \tag{10}
\]
is attached. This requires neither endpoint derivatives of \(G\)
nor a choice of angular band. One may even replace \(\|G-G_0\|_\infty\)
by the distance in uniform norm to the space of **all** affine
functions after reducing the constant. The projection to \(G_0\)
is a bounded linear projection in that norm, so an affine approximation
of error \(e\) implies \(\|G-G_0\|_\infty\le5e\).

To prove this, for each fixed \(1\le p<\infty\), (8) works with
the power \(p\) in place of 2 by the same compactness argument.
On a unit segment starting at \(t\), the contribution to
\(\int |G-G_0|^p dx\) is at least a constant times
\[
                   \kappa w^p e^{\gamma(1-p/2)t}.
\]
Use a last full unit for \(p<2\), all units for \(p=2\), and
a first unit for \(p>2\). For the upper bound integrate the
pointwise estimate of §3. Together these give, throughout the
extreme on a compact band,
\[
 \|G-G_0\|_p\asymp w
  \begin{cases}
   \sqrt\kappa, &1\le p<2,\\
   \sqrt{(n+1)\kappa}, &p=2,\\
   \kappa^{1/p}, &2<p\le\infty .
  \end{cases}
\]
At infinity the lower bound follows directly from the first unit
in (8), and \(\kappa^{1/\infty}=1\). In particular the upper
bounds in every **finite** \(p\) tend to zero, but a positive
lower bound on \(w\) enforces uniform separation in supremum norm.

## 5. Consequences for connectivity

For all sufficiently large orders the
[uniform separation theorem](INTERIOR_SEPARATION.md#3-uniformity-for-unbounded-orders)
places every detached profile and every indicated critical point
on a common compact angular band in one of the two extreme regions,
with \(w\) uniformly bounded below after reflection as needed.
Equation (5) proves (2) and gives (1) in that range.
Section 4 gives (10) there.
For the remaining finitely many orders, the
[fixed-order separation](INTERIOR_SEPARATION.md) and (3) bound
\(\delta\) below at detached or nonregular profiles by a positive
constant depending on the order. The same fixed-order separation bounds the uniform
deviation below, since the interval has unit length. Here
\(\kappa<1\) by the slope formulas. Decrease \(c,c_0\) once over
that finite set. This proves (1) and the assertion about (10).

This argument uses the earlier small-angular-constant and high-order theorems,
including their interval arithmetic assumptions. The
[exact checks](verify_angular_gap.py) address the algebra of the
estimates. They do not evaluate the uniform constants, count
components or verify the analysis in Lean.
